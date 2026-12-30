"""Stream a local square-difference certificate into kernel-checked Lean files.

Usage: python3 stream.py ray205/cert 205 42
The companion ray205/proof is the local metadata written by span.py or ref.py.
The output modules, theorem names and part boundaries follow mksimd.py.

One sequential reader traverses the tree. Subtrees of at most 512 leaves
are represented by file offsets. A second reader decodes just one such
batch at a time, in file order, while writing the current Lean part. No
certificate-wide tree, leaf array or list of generated theorems is retained.
"""
from pathlib import Path
import pickle
import shutil
import struct
import sys
import tempfile

BATCH = 512
PIECE = 18000
PART = 20000
FULL = (1 << 300) - 1
OPEN = (1 << 601) - 1 - (1 << 300) - sum(
    (1 << (300+i*i)) + (1 << (300-i*i)) for i in range(1, 18))
AROUND = [OPEN >> (300-i) for i in range(300)]
SHAPES = ([(0,)] + [(0, i*i) for i in range(1, 18)] +
          [(0, i*i, l*l) for i in range(1, 18) for j in range(1, 18)
           for l in range(1, 18) if i*i + j*j == l*l])
UNPACK = [struct.Struct('<%dH' % z).unpack_from for z in range(256)]
popcount = getattr(int, 'bit_count', lambda x: bin(x).count('1'))


def slot(code):
    """Coverage in low 600 bits, five 300-bit planes, then anchor positions."""
    x, i = divmod(code, 32)
    if x >= 300 or i >= len(SHAPES):
        return 0  # Redundant slots outside the window can simply be omitted.
    mask = sum(1 << (x + j) for j in SHAPES[i])
    if x >= 212 and SHAPES[i][-1] > 212:
        # Lott.Packed.Simd.restricted discards this label to prevent row
        # overflow. Keep the coverage but force the scalar checker below.
        return mask
    planes = sum(1 << (600+300*j+x) for j in range(5) if (i+1) & (1 << j))
    return mask | planes | (1 << (2100+x))


SLOTS = [slot(code) for code in range(1 << 14)]


class Metadata(pickle.Unpickler):
    def find_class(self, module, name):
        raise pickle.UnpicklingError('expected plain proof metadata')


def scalar(data):
    """Emit the original verifier for small or non-SIMD blocks."""
    pos = 0

    def read():
        nonlocal pos
        if data[pos]:
            v = data[pos+1] | data[pos+2] << 8
            pos += 3
            return f'(.node {v} {read()} {read()})'
        z = data[pos+1]
        xs = UNPACK[z](data, pos+2)
        pos += 2+2*z
        w = sum(code << (14*i) for i, code in enumerate(xs))
        return f'(.leaf {hex(w)})'

    term = read()
    del read
    return f'.single ⟨{term}, by decide +kernel⟩'


def witness(reader, t):
    n, a, b, i, start, end = t
    data = reader.read(end-start)
    if len(data) != end-start:
        raise ValueError(f'certificate truncated at batch key{i}')
    planes = [[] for _ in range(5)]
    nodes = []
    pos = 0
    simple = n <= 32

    def visit(mask, k):
        nonlocal pos, simple
        if data[pos]:
            v = data[pos+1] | data[pos+2] << 8
            pos += 3
            nodes.append('b'+str(v))
            visit(mask & AROUND[v], k-1)
            visit(mask & ~(1 << v), k)
            return
        z = data[pos+1]
        xs = UNPACK[z](data, pos+2)
        pos += 2+2*z
        row = 0
        for code in xs:
            if code >= len(SLOTS):
                raise ValueError(f'not a 14-bit slot at byte {start+pos-2*z-2}')
            row |= SLOTS[code]
        if z > k or row & mask != mask:
            raise ValueError(f'invalid clique cover at byte {start+pos-2*z-2}')
        # Overlapping cliques can have the same start. OR-ing their labels
        # would change their shapes, so use the exact scalar encoding then.
        if simple or popcount(row >> 2100) != z:
            simple = True
            return
        nodes.append(str(len(planes[0])))
        row >>= 600
        for p in planes:
            p.append(str(row & FULL))
            row >>= 300

    visit(a, b)
    # Drop the recursive closure immediately, including its raw buffer.
    del visit
    if pos != len(data):
        raise ValueError(f'inconsistent batch at key{i}')
    if simple:
        return scalar(data)
    args = ' '.join('/'.join(reversed(p)) for p in planes)
    return '.batch (rows% "'+args+'" "'+' '.join(nodes)+'")'


def combine(t):
    n, a, b, i, v, left, right = t
    return (f'.combine (v := {v}) (inc := {hex(left[1])}) (exc := {hex(right[1])})\n'
            f'    (by decide) (by decide) (by decide +kernel) (by decide +kernel) '
            f'key{left[3]} key{right[3]}')


def decl(t, body, public):
    _, a, b, i = t[:4]
    scope = 'public' if public else 'private'
    return f'{scope} theorem key{i} : Simd.Certified {hex(a)} {b} :=\n  {body}\n\n'


class Writer:
    def __init__(self, directory, N, replay, joins):
        self.directory = directory
        self.N = N
        self.replay = replay
        self.joins = joins
        self.cursor = self.parts = self.size = 0
        self.out = None
        self.namespace = f'''open Lott.Packed
namespace Lott.SquareTable.Proof{N}

set_option maxHeartbeats 100000000
set_option maxRecDepth 9000

'''
        self.end = f'end Lott.SquareTable.Proof{N}\n'

    def emit(self, t, public=True):
        if t[0] <= BATCH:
            # Skip the branch headers represented by combine declarations.
            gap = t[4] - self.cursor
            if gap < 0 or gap % 3 or len(self.replay.read(gap)) != gap:
                raise ValueError(f'certificate batches out of order at key{t[3]}')
            body = witness(self.replay, t)
            self.cursor = t[5]
        else:
            self.emit(t[5], False)
            self.emit(t[6], False)
            body = combine(t)
        self.out.write(decl(t, body, public))

    def submit(self, t):
        if self.size + t[0] > PART:
            self.finish_part()
        if self.out is None:
            self.out = tempfile.NamedTemporaryFile(
                mode='w', encoding='utf-8', dir=self.directory, delete=False)
            self.out.write('''module
public import LottSimdRead

/-!
Square differences. A leaf records a cover of the remaining candidates
by forbidden-difference cliques. The kernel checks both branches of every
split. Only the upper bounds on the resulting subproblems are exported.
-/
'''+self.namespace)
        self.emit(t)
        self.size += t[0]

    def finish_part(self):
        if self.out is None:
            return
        self.out.write(self.end)
        self.out.close()
        self.parts += 1
        dst = self.directory / f'Part{self.parts:03d}.lean'
        Path(self.out.name).replace(dst)
        self.out = None
        print('completed', dst, self.size, flush=True)
        self.size = 0

    def finish(self):
        self.finish_part()
        with tempfile.NamedTemporaryFile(
                mode='w', encoding='utf-8', dir=self.directory, delete=False) as out:
            out.write('module\n')
            if not self.parts:
                out.write('public import LottSimdRead\n')
            for j in range(1, self.parts+1):
                out.write(f'public import Lott{self.N}.Part{j:03d}\n')
            out.write('\n'+self.namespace)
            self.joins.seek(0)
            shutil.copyfileobj(self.joins, out)
            out.write(self.end)
        Path(out.name).replace(self.directory / 'All.lean')


def scan(source, writer, cases):
    pos = idx = count = 0
    pending = []
    roots = []

    def read(a, b):
        nonlocal pos, idx, count
        idx += 1
        i, start = idx, pos
        head = source.read(2)
        if len(head) != 2:
            raise ValueError(f'truncated header at byte {pos}')
        if not head[0]:
            size = 2*head[1]
            if len(source.read(size)) != size:
                raise ValueError(f'truncated clique cover at byte {pos}')
            pos += size+2
            count += 1
            return (1, a, b, i, start, pos)
        high = source.read(1)
        if len(high) != 1 or head[0] != 1:
            raise ValueError(f'invalid branch header at byte {pos}')
        v = head[1] | high[0] << 8
        if b < 1 or v >= writer.N or not (a & (1 << v)):
            raise ValueError(f'invalid split v={v} at byte {pos}')
        pos += 3
        left = read(a & AROUND[v], b-1)
        if left[0] <= PIECE:
            pending.append(left)
        right = read(a & ~(1 << v), b)
        n = left[0] + right[0]
        if n <= PIECE:
            pending.pop()
            if n <= BATCH:
                return (n, a, b, i, start, pos)
            return (n, a, b, i, v, left, right)
        # This subtree and every ancestor exceed PIECE. All earlier left
        # siblings in the active path must now be independent pieces. Emit
        # in preorder, even if a small left subtree preceded a huge right.
        for part in pending:
            writer.submit(part)
        pending.clear()
        if right[0] <= PIECE:
            writer.submit(right)
        t = (n, a, b, i, v, left, right)
        writer.joins.write(decl(t, combine(t), True))
        return t[:4]

    for a, fixed, k in cases:
        if not 0 <= a < (1 << writer.N) or k < 0:
            raise ValueError('invalid candidate mask or remaining bound')
        t = read(a, k)
        roots.append(t[3])
        if t[0] <= PIECE:
            writer.submit(t)
    if source.read(1):
        raise ValueError(f'extra data after byte {pos}')
    if writer.cursor != pos or pending:
        raise ValueError('missing proof subtree')
    del read
    return roots, idx, count


def packed(F):
    return hex(sum(x << (5+14*i) for i, x in enumerate(F)))


def reducer(out, N, K, D, tree, cases, using, roots):
    hyps = ' '.join(f'(h{j} : forbidDiffMax posSquareSet {D[j]} ≤ {j})' for j in sorted(using))
    ids = ' '.join('h'+str(j) for j in sorted(using))
    ref = {}
    done = {}
    num = 0

    def prove(t):
        nonlocal num
        num += 1
        label = 'step'+str(num)
        ty, a = t[:2]
        if ty == 'main':
            i = t[2]
            b, F, k = cases[i]
            ref[i] = label+' '+ids
            body = f'closed (w := {packed(F)}) key{roots[i]}.valid (by decide) (by decide +kernel)'
        elif ty == 'sym':
            _, _, prev, v = t
            body = f'mirror (v := {v}) ({done[prev]}) (by decide +kernel)'
        elif ty == 'rev':
            _, _, i, v = t
            body = f'mirror (v := {v}) ({ref[i]}) (by decide +kernel)'
        elif ty == 'cut':
            z, l, F = t[2]
            body = f'cut (u := {l}) (w := {packed(F)}) h{z} (by decide) (by decide +kernel)'
        elif ty == 'split':
            x, l, r = t[2:]
            lkey, rkey = prove(l), prove(r)
            body = (f'branch (v := {x}) (l := {hex(l[1])}) (r := {hex(r[1])})\n'
                    f'    (by decide) (by decide +kernel) (by decide +kernel) ({lkey}) ({rkey})')
        else:
            raise ValueError(f'unknown proof case {ty}')
        out.write(f'private theorem {label} {hyps} : Bound {hex(a)} {K} :=\n  {body}\n\n')
        done[a] = label+' '+ids
        return label+' '+ids

    out.write(f"""module
public import LottMirror
public import LottSimdSound
public import Lott{N}.All

/-! Reduction of the {N} endpoint to shorter intervals, using both branches of each split. -/

open Lott.Packed Papers.arxiv_2508_03650
namespace Lott.SquareTable.Proof{N}
set_option maxHeartbeats 3000000
set_option maxRecDepth 2500
set_option exponentiation.threshold 320
set_option linter.unusedVariables false
""")
    key = prove(tree)
    del prove
    out.write(f"""public theorem reduce{N} {hyps} : forbidDiffMax posSquareSet {N} ≤ {K} :=
  normalized (a := {hex(tree[1])}) (by decide) (by decide +kernel) ({key})

end Lott.SquareTable.Proof{N}

#print axioms Lott.SquareTable.Proof{N}.reduce{N}
""")
    return num


def generate(path, N, K):
    global PIECE, PART
    if N == 282:
        PIECE, PART = 48000, 54000
    with path.with_name('proof').open('rb') as f:
        meta = Metadata(f).load()
    if meta[:2] != (N, K) or not 1 <= N <= 300:
        raise ValueError(f'expected proof for N={N} K={K}, found {meta[:2]}')
    cases, using = meta[4:]
    d = Path(f'Lott{N}')
    d.mkdir(exist_ok=True)
    with path.open('rb', buffering=1 << 20) as source, \
            path.open('rb', buffering=1 << 20) as replay, \
            tempfile.TemporaryFile(mode='w+', encoding='utf-8', dir=d) as joins:
        writer = Writer(d, N, replay, joins)
        try:
            roots, idx, count = scan(source, writer, cases)
            writer.finish()
        finally:
            if writer.out is not None:
                writer.out.close()
                Path(writer.out.name).unlink(missing_ok=True)
    with tempfile.NamedTemporaryFile(
            mode='w', encoding='utf-8', dir=d, delete=False) as out:
        num = reducer(out, *meta, roots)
    Path(out.name).replace(d / 'Reduce.lean')
    print('generated', N, writer.parts, idx, count, num, sorted(using), flush=True)


if __name__ == '__main__':
    if len(sys.argv) != 4:
        sys.exit('usage: python3 stream.py PATH/TO/cert N K')
    generate(Path(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
