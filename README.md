# HomEuler — Lean 4 companion to *The Euler Bracket and Proj*

HomEuler formalizes the Euler coefficient bracket, regular Hom–Lie twists, and the recovery of graded multiplication. The project pins Lean and mathlib to `v4.19.0`.

A fresh checkout built successfully on Windows. The eight declarations audited by [`HomEuler/Audit.lean` (HomEuler/Audit.lean) depend only on `propext`, `Classical.choice`, and `Quot.sound`, or a subset of these. 
See [`AUDIT.txt`](AUDIT.txt) for the build result and full audit output.

## Modules

| Module | Scope |
|---|---|
| HomEuler.Euler | A linear Euler operator, its coefficient bracket, cyclic Jacobi, and the homogeneous product formula |
| HomEuler.Twist | Twisting and untwisting by an invertible additive bracket automorphism, including the cyclic identities |
| HomEuler.Reconstruction | Multiplication recovery via a lifted regular multiplier, including extension from homogeneous sums |
| HomEuler.Equations | Normalized iterated brackets on weighted words and the finite weighted sum test for evaluated relations |
| HomEuler.Audit | Axiom reports for the principal declarations |

The grading adapter, the intrinsic Euler-line theorem, the Veronese
embedding theorem, the presentation-kernel theorem for polynomials,
and the identification of the bracket quotient functor with Proj
are mathematical statements in the paper. The package does not yet
contain Lean declarations proving those results. The Gross–Ruan
presentations and scroll comparisons are downstream applications.

## Build and audit

From this directory, with Elan and Git available:

    lake update
    lake exe cache get
    lake build
    lake env lean HomEuler/Audit.lean

Lean needs network access to fetch the pinned dependencies on the first
build. The package provides proof scripts and no compiled Lean artifacts.
