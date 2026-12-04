# The Euler bracket and Proj

Lean 4 source accompanying the paper. This release pins Lean and mathlib to v4.19.0. The build and axiom audit were verified on Windows. A macOS build has yet to be verified. All eight declarations checked by HomEuler/Audit.lean depend only on axioms from the set propext, Classical.choice, and Quot.sound. See AUDIT.txt for the build result and full audit output.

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
