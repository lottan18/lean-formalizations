# Background inputs

The proofs are from Google DeepMind's [PaperLib](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86), with [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0). The manifest pins both projects. The two audit files are local.

* AuditWeil specializes the polynomial Weil theorem to the prime-field statement used in §7 of the group-intersective project.
* AuditMeans checks the Siegel mean, the finite measure of the standard Siegel set and the existence of a Borel fundamental domain in that set. The simplex project proves the required lattice means independently in Lean 4.33.1.

Run `lake build` here with Lean 4.36.0. The log files record the local checks of these inputs. The main statements are audited in their respective projects.
