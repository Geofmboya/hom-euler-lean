import HomEuler.Euler

/-! Twisting and untwisting at the level of the cyclic Jacobi identity. -/
namespace HomEuler

variable {V : Type*} [AddCommGroup V]

def twist (a : V ≃+ V) (b : V → V → V) (x y : V) : V := a (b x y)

def untwist (a : V ≃+ V) (b : V → V → V) (x y : V) : V := a.symm (b x y)

theorem untwist_twist (a : V ≃+ V) (b : V → V → V) (x y : V) :
    untwist a (twist a b) x y = b x y := by
  simp [untwist, twist]

theorem twist_untwist (a : V ≃+ V) (b : V → V → V) (x y : V) :
    twist a (untwist a b) x y = b x y := by
  simp [untwist, twist]

theorem twist_skew (a : V ≃+ V) (b : V → V → V)
    (hb : ∀ x y, b x y = -b y x) (x y : V) :
    twist a b x y = -twist a b y x := by
  unfold twist
  rw [hb x y, map_neg]

theorem twist_multiplicative (a : V ≃+ V) (b : V → V → V)
    (ha : ∀ x y, a (b x y) = b (a x) (a y)) (x y : V) :
    a (twist a b x y) = twist a b (a x) (a y) := by
  exact congrArg (fun v => a v) (ha x y)

theorem twist_jacobi (a : V ≃+ V) (b : V → V → V)
    (ha : ∀ x y, a (b x y) = b (a x) (a y))
    (x y z : V) :
    twist a b (a x) (twist a b y z) + twist a b (a y) (twist a b z x) +
        twist a b (a z) (twist a b x y) =
      a (a (b x (b y z) + b y (b z x) + b z (b x y))) := by
  have term (u v w : V) :
      twist a b (a u) (twist a b v w) = a (a (b u (b v w))) :=
    congrArg (fun v => a v) (ha u (b v w)).symm
  rw [term x y z, term y z x, term z x y]
  simp only [map_add]

theorem twist_homJacobi (a : V ≃+ V) (b : V → V → V)
    (ha : ∀ x y, a (b x y) = b (a x) (a y))
    (hj : ∀ x y z, b x (b y z) + b y (b z x) + b z (b x y) = 0)
    (x y z : V) :
    twist a b (a x) (twist a b y z) + twist a b (a y) (twist a b z x) +
        twist a b (a z) (twist a b x y) = 0 := by
  rw [twist_jacobi a b ha, hj x y z, map_zero, map_zero]

theorem untwist_multiplicative (a : V ≃+ V) (b : V → V → V)
    (ha : ∀ x y, a (b x y) = b (a x) (a y)) (x y : V) :
    a (untwist a b x y) = untwist a b (a x) (a y) := by
  simp only [untwist, AddEquiv.apply_symm_apply]
  rw [← ha x y, AddEquiv.symm_apply_apply]

theorem untwist_jacobi (a : V ≃+ V) (b : V → V → V)
    (ha : ∀ x y, a (b x y) = b (a x) (a y))
    (hj : ∀ x y z, b (a x) (b y z) + b (a y) (b z x) + b (a z) (b x y) = 0)
    (x y z : V) :
    untwist a b x (untwist a b y z) + untwist a b y (untwist a b z x) +
        untwist a b z (untwist a b x y) = 0 := by
  have h := twist_jacobi a (untwist a b) (untwist_multiplicative a b ha) x y z
  simp only [twist_untwist] at h
  apply a.injective
  apply a.injective
  rw [← h, hj x y z, map_zero, map_zero]

end HomEuler
