import HomEuler.Euler

/-! Iterated, normalized brackets on words. Linear combinations of words
can then be compared by cancellation in the coefficient algebra. -/

open scoped BigOperators

namespace HomEuler
namespace EulerData

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]

def wordProduct : List (ℕ × A) → A
  | [] => 1
  | (_, x) :: xs => x * wordProduct xs

def anchoredWord (D : EulerData k A) (n : ℕ) (u : A) :
    List (ℕ × A) → A
  | [] => u
  | (d, x) :: xs =>
      anchoredWord D (n + d) (((n : k) - (d : k))⁻¹ • D.bracket x u) xs

theorem anchoredWord_eq (D : EulerData k A) (xs : List (ℕ × A))
    {n : ℕ} {u : A} (hu : D.HasWeight n u)
    (hx : ∀ p ∈ xs, D.HasWeight p.1 p.2 ∧ p.1 < n) :
    anchoredWord D n u xs = u * wordProduct xs := by
  induction xs generalizing n u with
  | nil => simp [anchoredWord, wordProduct]
  | cons p ps ih =>
    rcases p with ⟨d, x⟩
    have hxhead := hx (d, x) (by simp)
    have hn : n ≠ d := Ne.symm (ne_of_lt hxhead.2)
    have hcast : (n : k) ≠ (d : k) := by exact_mod_cast hn
    have hc : (n : k) - (d : k) ≠ 0 := sub_ne_zero.mpr hcast
    have hstep : ((n : k) - (d : k))⁻¹ • D.bracket x u = x * u := by
      rw [D.bracket_homogeneous hxhead.1 hu, smul_smul, inv_mul_cancel₀ hc, one_smul]
    change anchoredWord D (n + d)
      (((n : k) - (d : k))⁻¹ • D.bracket x u) ps =
        u * (x * wordProduct ps)
    rw [hstep]
    have hw : D.HasWeight (n + d) (x * u) := by
      simpa only [Nat.add_comm d n] using D.weight_mul hxhead.1 hu
    have ht : ∀ p ∈ ps, D.HasWeight p.1 p.2 ∧ p.1 < n + d := by
      intro p hp
      have h := hx p (by simp [hp])
      exact ⟨h.1, by omega⟩
    rw [ih hw ht]
    ring

theorem anchored_zero_iff {u f : A}
    (hinj : Function.Injective (fun a : A => a * u)) : f * u = 0 ↔ f = 0 := by
  constructor
  · intro h
    apply hinj
    simpa using h
  · intro h
    simp [h]

theorem anchoredSum_eq {ι : Type*} (D : EulerData k A) (s : Finset ι)
    (c : ι → k) (words : ι → List (ℕ × A)) {n : ℕ} {u : A}
    (hu : D.HasWeight n u)
    (hwords : ∀ i ∈ s, ∀ p ∈ words i, D.HasWeight p.1 p.2 ∧ p.1 < n) :
    (∑ i in s, c i • anchoredWord D n u (words i)) =
      (∑ i in s, c i • wordProduct (words i)) * u := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [anchoredWord_eq D (words i) hu (hwords i hi)]
  simp only [Algebra.smul_def]
  ring

theorem anchoredSum_zero_iff {ι : Type*} (D : EulerData k A) (s : Finset ι)
    (c : ι → k) (words : ι → List (ℕ × A)) {n : ℕ} {u : A}
    (hu : D.HasWeight n u)
    (hwords : ∀ i ∈ s, ∀ p ∈ words i, D.HasWeight p.1 p.2 ∧ p.1 < n)
    (hinj : Function.Injective (fun a : A => a * u)) :
    (∑ i in s, c i • anchoredWord D n u (words i)) = 0 ↔
      (∑ i in s, c i • wordProduct (words i)) = 0 := by
  rw [anchoredSum_eq D s c words hu hwords]
  exact anchored_zero_iff hinj

end EulerData
end HomEuler
