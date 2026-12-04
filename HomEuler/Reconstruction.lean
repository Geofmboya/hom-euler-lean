import HomEuler.Euler

/-! Recovery of multiplication for homogeneous elements. The cancellation
hypothesis is stated explicitly so that polynomial shifts over nonreduced
bases can use this theorem as well. -/

namespace HomEuler
namespace EulerData

variable {k A B : Type*} [Field k] [CharZero k]
  [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

variable (D : EulerData k A) (D' : EulerData k B) (F : A →ₗ[k] B)

theorem map_mul_of_ne_weight {m n : ℕ} {x y : A}
    (hbr : ∀ x y, F (D.bracket x y) = D'.bracket (F x) (F y))
    (hx : D.HasWeight m x) (hy : D.HasWeight n y)
    (hx' : D'.HasWeight m (F x)) (hy' : D'.HasWeight n (F y))
    (hmn : m ≠ n) : F (x * y) = F x * F y := by
  have hnm : n ≠ m := Ne.symm hmn
  have hcast : (n : k) ≠ (m : k) := by exact_mod_cast hnm
  have hc : (n : k) - (m : k) ≠ 0 := sub_ne_zero.mpr hcast
  have h := hbr x y
  rw [D.bracket_homogeneous hx hy, D'.bracket_homogeneous hx' hy', map_smul] at h
  have hh := congrArg (fun v : B => ((n : k) - (m : k))⁻¹ • v) h
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hh

theorem map_mul_of_equal_weight {m : ℕ} {x y u : A}
    (hbr : ∀ x y, F (D.bracket x y) = D'.bracket (F x) (F y))
    (hweight : ∀ {n : ℕ} {x : A}, D.HasWeight n x → D'.HasWeight n (F x))
    (hm : 0 < m)
    (hx : D.HasWeight m x) (hy : D.HasWeight m y)
    (hu : D.HasWeight (3 * m) u)
    (hcancel : Function.Injective (fun z : B => z * F u)) :
    F (x * y) = F x * F y := by
  have mul_ne {i j : ℕ} {v w : A}
      (hv : D.HasWeight i v) (hw : D.HasWeight j w) (hij : i ≠ j) :
      F (v * w) = F v * F w :=
    D.map_mul_of_ne_weight D' F hbr hv hw (hweight hv) (hweight hw) hij
  apply hcancel
  calc
    F (x * y) * F u = F ((x * y) * u) := (mul_ne (D.weight_mul hx hy) hu (by omega)).symm
    _ = F (x * (y * u)) := by rw [mul_assoc]
    _ = F x * F (y * u) := mul_ne hx (D.weight_mul hy hu) (by omega)
    _ = (F x * F y) * F u := by rw [mul_ne hy hu (by omega), mul_assoc]

theorem map_mul_of_positive_weights {m n : ℕ} {x y : A}
    (hbr : ∀ x y, F (D.bracket x y) = D'.bracket (F x) (F y))
    (hweight : ∀ {j : ℕ} {z : A}, D.HasWeight j z → D'.HasWeight j (F z))
    (anchors : ∀ (j : ℕ) (v : A), 0 < j → D.HasWeight j v → v ≠ 0 →
      ∃ u : A, D.HasWeight (3 * j) u ∧ Function.Injective (fun z : B => z * F u))
    (hm : 0 < m) (hx : D.HasWeight m x) (hy : D.HasWeight n y) :
    F (x * y) = F x * F y := by
  by_cases h : m = n
  · subst n
    by_cases hz : x = 0
    · simp [hz]
    · obtain ⟨u, hu, hcancel⟩ := anchors m x hm hx hz
      exact D.map_mul_of_equal_weight D' F hbr hweight hm hx hy hu hcancel
  · exact D.map_mul_of_ne_weight D' F hbr hx hy (hweight hx) (hweight hy) h

theorem map_mul_scalar_left (hunit : F 1 = 1) (c : k) (x : A) :
    F (algebraMap k A c * x) = F (algebraMap k A c) * F x := by
  have hscalar : F (algebraMap k A c) = algebraMap k B c := by
    calc
      F (algebraMap k A c) = F (c • (1 : A)) := by simp [Algebra.smul_def]
      _ = algebraMap k B c := by rw [map_smul, hunit, Algebra.smul_def, mul_one]
  calc
    F (algebraMap k A c * x) = F (c • x) := by rw [Algebra.smul_def]
    _ = c • F x := by rw [map_smul]
    _ = F (algebraMap k A c) * F x := by rw [hscalar, Algebra.smul_def]

theorem weight_from_mark (hunit : F 1 = 1)
    (hone : D.op 1 = 0) (hone' : D'.op 1 = 0)
    (hbr : ∀ x y, F (D.bracket x y) = D'.bracket (F x) (F y))
    {n : ℕ} {x : A} (hx : D.HasWeight n x) :
    D'.HasWeight n (F x) := by
  have h := hbr 1 x
  simp only [bracket, hone, hunit, hone', one_mul, mul_zero, sub_zero] at h
  change D.op x = (n : k) • x at hx
  change D'.op (F x) = (n : k) • F x
  rw [← h, hx, map_smul]

private theorem map_mul_list_sum_left (xs : List A) (y : A)
    (h : ∀ x ∈ xs, F (x * y) = F x * F y) :
    F (xs.sum * y) = F xs.sum * F y := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, add_mul, map_add]
    rw [h x (by simp), ih (fun a ha => h a (by simp [ha]))]

theorem map_mul_of_homogeneous_sums
    (hbr : ∀ x y, F (D.bracket x y) = D'.bracket (F x) (F y))
    (hweight : ∀ {j : ℕ} {z : A}, D.HasWeight j z → D'.HasWeight j (F z))
    (anchors : ∀ (j : ℕ) (v : A), 0 < j → D.HasWeight j v → v ≠ 0 →
      ∃ u : A, D.HasWeight (3 * j) u ∧ Function.Injective (fun z : B => z * F u))
    (hzero : ∀ x : A, D.HasWeight 0 x → ∀ y : A, F (x * y) = F x * F y)
    (hsum : ∀ x : A, ∃ xs : List A, xs.sum = x ∧
      ∀ y ∈ xs, ∃ j : ℕ, D.HasWeight j y)
    (x y : A) : F (x * y) = F x * F y := by
  obtain ⟨xs, hx, hxs⟩ := hsum x
  obtain ⟨ys, hy, hys⟩ := hsum y
  rw [← hx, ← hy]
  apply map_mul_list_sum_left F
  intro a ha
  rw [mul_comm a ys.sum, mul_comm (F a) (F ys.sum)]
  apply map_mul_list_sum_left F
  intro b hb
  obtain ⟨m, hm⟩ := hys b hb
  obtain ⟨n, hn⟩ := hxs a ha
  cases m with
  | zero => exact hzero b hm a
  | succ m =>
    exact D.map_mul_of_positive_weights D' F hbr hweight anchors (Nat.succ_pos m) hm hn

end EulerData
end HomEuler
