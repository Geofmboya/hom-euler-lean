import Mathlib

/-! The coefficient calculation for Euler multiples. The underlying algebra
and derivation are separate from the input that records the grading. -/

namespace HomEuler

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

structure EulerData (k A : Type*) [Field k] [CommRing A] [Algebra k A] where
  op : A →ₗ[k] A
  leibniz (x y : A) : op (x * y) = x * op y + y * op x

namespace EulerData

variable (D : EulerData k A)

def bracket (x y : A) : A := x * D.op y - y * D.op x

def HasWeight (n : ℕ) (x : A) : Prop := D.op x = (n : k) • x

theorem bracket_skew (x y : A) : D.bracket x y = -D.bracket y x := by
  unfold bracket
  ring

theorem bracket_jacobi (x y z : A) :
    D.bracket x (D.bracket y z) + D.bracket y (D.bracket z x) +
      D.bracket z (D.bracket x y) = 0 := by
  simp only [bracket, map_sub, D.leibniz]
  ring

theorem weight_mul {m n : ℕ} {x y : A}
    (hx : D.HasWeight m x) (hy : D.HasWeight n y) :
    D.HasWeight (m + n) (x * y) := by
  change D.op (x * y) = ((m + n : ℕ) : k) • (x * y)
  change D.op x = (m : k) • x at hx
  change D.op y = (n : k) • y at hy
  rw [D.leibniz, hx, hy, Nat.cast_add]
  simp only [Algebra.smul_def, map_add]
  ring

theorem bracket_homogeneous {m n : ℕ} {x y : A}
    (hx : D.HasWeight m x) (hy : D.HasWeight n y) :
    D.bracket x y = ((n : k) - (m : k)) • (x * y) := by
  change D.op x = (m : k) • x at hx
  change D.op y = (n : k) • y at hy
  unfold bracket
  rw [hx, hy]
  simp only [Algebra.smul_def, map_sub]
  ring

end EulerData
end HomEuler
