import FewFaces.CircuitForms

/-!
# Counting with one relation

Use ordered pairs of different labels. Each label occurs `2*d` times in
the list of endpoints. Charging twice the sum of the endpoint weights
therefore permits at most `4*d` ordered pairs to cost the total weight
or more. Equality makes every pair cost either zero or the total weight.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace FewFaces.Circuit

variable {d : ℕ} {a : Fin (d+1) → ℝ}

def pairs (d : ℕ) : Finset (Fin (d+1) × Fin (d+1)) := univ.offDiag

def good (a : Fin (d+1) → ℝ) : Finset (Fin (d+1) × Fin (d+1)) :=
  (pairs d).filter fun p => 2 * (a p.1 + a p.2) < ∑ i, a i

theorem pairs_card (d : ℕ) : (pairs d).card = (d+1)*d := by
  rw [pairs, offDiag_card, card_univ, Fintype.card_fin, Nat.mul_succ, Nat.add_sub_cancel]

theorem charge (a : Fin (d+1) → ℝ) :
    ∑ p ∈ pairs d, 2 * (a p.1 + a p.2) = 4 * (d : ℝ) * ∑ i, a i := by
  let s := (univ : Finset (Fin (d+1)))
  let f := fun p : Fin (d+1) × Fin (d+1) => 2 * (a p.1 + a p.2)
  have e := sum_union (disjoint_diag_offDiag s) (f := f)
  rw [diag_union_offDiag, sum_product, sum_diag] at e
  have er : (∑ i, ∑ j, (2 * a i + 2 * a j)) =
      (↑d + 1 : ℝ) * (2 * ∑ i, a i) + (↑d + 1) * (2 * ∑ i, a i) := by
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← mul_sum]
  change ∑ p ∈ s.offDiag, f p = _
  rw [eq_sub_of_add_eq' e.symm]
  dsimp only [s, f]
  simp_rw [mul_add]
  rw [er, sum_add_distrib, ← mul_sum]
  ring

theorem all_equal (hd : 3 ≤ d) (ha : ∀ i, 0 ≤ a i) (hS : 0 < ∑ i, a i)
    (hlt : ∀ i, 2 * a i < ∑ j, a j)
    (he : ∀ i j, i ≠ j → 2 * (a i + a j) = 0 ∨ 2 * (a i + a j) = ∑ k, a k) :
    d = 3 ∧ ∃ t, 0 < t ∧ ∀ i, a i = t := by
  have hp : ∃ i, 0 < a i := by
    by_contra! hn
    exact hS.not_ge (sum_nonpos fun i _ => hn i)
  obtain ⟨i, hi⟩ := hp
  have hall (j) : 0 < a j := by
    by_cases hij : i = j
    · rwa [← hij]
    rcases he i j hij with e | e <;> linarith [ha j,hlt i]
  have eq (j k) (hjk : j ≠ k) : 2 * (a j + a k) = ∑ z, a z :=
    (he j k hjk).resolve_left (by linarith [hall j,hall k])
  let j : Fin (d+1) := ⟨1,by omega⟩
  let k : Fin (d+1) := ⟨2,by omega⟩
  have h0j : 0 ≠ j := by simp [j, Fin.ext_iff]
  have h0k : 0 ≠ k := by simp [k, Fin.ext_iff]
  have hjk : j ≠ k := by simp [j, k, Fin.ext_iff]
  have e0 : 4 * a 0 = ∑ i, a i := by linarith [eq 0 j h0j, eq 0 k h0k, eq j k hjk]
  have heq (l) : a l = a 0 := by
    by_cases hl : 0 = l
    · rw [hl]
    linarith [eq 0 l hl]
  refine ⟨?_, a 0, hall 0, heq⟩
  have es : ∑ i, a i = (↑d + 1 : ℝ) * a 0 := by
    calc
      _ = ∑ _i : Fin (d+1), a 0 := sum_congr rfl (fun i _ => heq i)
      _ = _ := by simp
  have ed : (d : ℝ) + 1 = 4 := mul_right_cancel₀ (hall 0).ne' (es.symm.trans e0.symm)
  exact_mod_cast (show (d : ℝ) = 3 by linarith)

theorem few_missing (hd : 3 ≤ d) (ha : ∀ i, 0 ≤ a i) (hS : 0 < ∑ i, a i)
    (hlt : ∀ i, 2 * a i < ∑ j, a j) :
    4*d*(d-1) < 2*((pairs d).card + (good a).card) ∨
      (d = 3 ∧ ∃ t, 0 < t ∧ ∀ i, a i = t) := by
  let S := ∑ i, a i
  let cost := fun p : Fin (d+1) × Fin (d+1) => 2 * (a p.1 + a p.2)
  let bad := (pairs d).filter fun p => ¬ cost p < S
  have part : (good a).card + bad.card = (pairs d).card :=
    card_filter_add_card_filter_not (s := pairs d) (fun p => cost p < S)
  by_cases hbad : bad.card < 4*d
  · left
    rw [pairs_card] at part ⊢
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have hp : 4*d ≤ 4*d*d := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.sub_lt_iff_lt_add hp]
    nlinarith
  right
  have hsum : (∑ p ∈ pairs d, if ¬ cost p < S then S else 0) = ∑ p ∈ pairs d, cost p := by
    apply le_antisymm
    · apply sum_le_sum
      intro p _
      split
      · next hp => exact le_of_not_gt hp
      · exact mul_nonneg (by norm_num) (add_nonneg (ha _) (ha _))
    · rw [← sum_filter, sum_const, nsmul_eq_mul]
      change (∑ p ∈ pairs d, 2 * (a p.1 + a p.2)) ≤ (bad.card:ℝ) * S
      rw [charge]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast not_lt.mp hbad) hS.le
  have hle (p) (_ : p ∈ pairs d) :
      (if ¬ cost p < S then S else 0) ≤ cost p := by
    split
    · next hp => exact le_of_not_gt hp
    · exact mul_nonneg (by norm_num) (add_nonneg (ha _) (ha _))
  apply all_equal hd ha hS hlt
  intro i j hij
  have hpair := (sum_eq_sum_iff_of_le hle).mp hsum (i,j)
    (mem_offDiag.mpr ⟨mem_univ i, mem_univ j, hij⟩)
  split at hpair
  · exact .inr hpair.symm
  · exact .inl hpair.symm

end FewFaces.Circuit
