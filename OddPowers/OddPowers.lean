import OddPowers.Vinogradov
import OddPowers.Modern
import OddPowers.Even
import OddPowers.Witness

/-! # The Furstenberg–Sárközy theorem for sums of an even number of odd powers

Proof guide for arXiv:2609.16595v1.

* Main and Mixed contain Theorems 1.1 and 1.2. The forms with suffix
  `_classical` include a proof of the classical Weyl exponent for every
  degree in the paper. Cubic and quintic numerical consequences are in
  Main. VMVT proves the sharp Vinogradov mean value
  estimate for all positive degrees and all moments. Modern proves the
  saving 1/(k(k−1)) and the specialization above degree five.
* Weyl uses (2.22) for admissibility, in particular q/X^k as the last
  term. WeylLimit proves the restriction on σ by the prime power test.
* The choices cⱼ = 0 and finite truncation are made in FiniteWeight.
  They are compatible with the remark at the end of §3. The positivity
  argument in Sector allows us to prove the needed major arc estimate
  from scratch in Difference, Progression, Tail, Residues and Approximation.
  This gives a substitute for the use of Vaughan's general Theorem 4.1.
  The domain of the major arcs changes as specified in ArcScale.
* The Fourier argument is in Orthogonality, LowerBound, Near and Transfer.
  Witness records the finite normalized coefficients. Greedy proves the
  lower bound following Theorem 1.1.
* Even records a separate deduction of (1.9) by repeating two powers.

The external Weyl differencing proof and its provenance are in Upstream/Weyl.
-/
