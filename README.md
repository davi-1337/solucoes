# Mathematical research notes

- [A positive-density spectral set](spectral-set/paper.pdf) · [Lean proof](spectral-set/Solution.lean)
- [Even-distance weights in the coprime graph](even-distance/note.md)
- [An effective maximal spectral set](maximal-spectral-set/note.md)

- [Prescribed densities, continuum multiplicity and oscillation](spectral-densities/note.md) · [PDF](spectral-densities/note.pdf)

The notes identify their historical sources and distinguish mathematical proofs from historical priority claims.

## Formal verification

From `spectral-set`, run `lake exe cache get` and `lake build`. The [proof index](spectral-set/AllProofs.lean) checks the axiom dependencies of the public theorems, including the equality cases and exact asymptotic in item 458 and the spectrality and inclusion-maximality of the greedy construction. The auxiliary Python computation at cutoff 210 is separate.
