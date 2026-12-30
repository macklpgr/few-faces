import FewFaces.CircuitForms

/-!
# Recovering the cube

Four signed representatives summing to zero give the four even sign
patterns on the three vectors `(v₀ + vᵢ)/2`. Their negatives give the
other patterns. The spanning condition forces a basis.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace FewFaces.Circuit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Finset E}

private theorem signs (b : Fin 3 → E) (v : Fin 4 → E)
    (h0 : b 0 + b 1 + b 2 = v 0)
    (h1 : b 0 - b 1 - b 2 = v 1)
    (h2 : -b 0 + b 1 - b 2 = v 2)
    (h3 : -b 0 - b 1 + b 2 = v 3)
    (x : E) :
    (∃ i, x = v i ∨ x = -v i) ↔
    ∃ c : Fin 3 → ℝ, (∀ i, c i = 1 ∨ c i = -1) ∧ x = ∑ i, c i • b i := by
  constructor
  · rintro ⟨i,hx⟩
    fin_cases i <;> rcases hx with rfl|rfl
    · refine ⟨![1,1,1], by intro j; fin_cases j <;> simp, ?_⟩
      simp [Fin.sum_univ_three, ← h0]
    · refine ⟨![-1,-1,-1], by intro j; fin_cases j <;> simp, ?_⟩
      simp [Fin.sum_univ_three, ← h0]
      abel
    · refine ⟨![1,-1,-1], by intro j; fin_cases j <;> simp, ?_⟩
      simp [Fin.sum_univ_three, ← h1]
      abel
    · refine ⟨![-1,1,1], by intro j; fin_cases j <;> simp, ?_⟩
      simp [Fin.sum_univ_three, ← h1]
      abel
    · refine ⟨![-1,1,-1], by intro j; fin_cases j <;> simp, ?_⟩
      simp [Fin.sum_univ_three, ← h2]
      abel
    · refine ⟨![1,-1,1], by intro j; fin_cases j <;> simp, ?_⟩
      simp [Fin.sum_univ_three, ← h2]
      abel
    · refine ⟨![-1,-1,1], by intro j; fin_cases j <;> simp, ?_⟩
      simp [Fin.sum_univ_three, ← h3]
      abel
    · refine ⟨![1,1,-1], by intro j; fin_cases j <;> simp, ?_⟩
      simp [Fin.sum_univ_three, ← h3]
      abel
  · rintro ⟨c,hc,rfl⟩
    rw [Fin.sum_univ_three]
    rcases hc 0 with h|h <;> rcases hc 1 with k|k <;> rcases hc 2 with l|l <;>
      rw [h,k,l] <;> simp only [one_smul, neg_smul]
    · exact ⟨0,.inl h0⟩
    · exact ⟨3,.inr (by rw [← h3]; abel)⟩
    · exact ⟨2,.inr (by rw [← h2]; abel)⟩
    · exact ⟨1,.inl (by rw [← h1]; abel)⟩
    · exact ⟨1,.inr (by rw [← h1]; abel)⟩
    · exact ⟨2,.inl (by rw [← h2]; abel)⟩
    · exact ⟨3,.inl (by rw [← h3]; abel)⟩
    · exact ⟨0,.inr (by rw [← h0]; abel)⟩

theorem cube {v : Fin (3+1) → E} (h : Labels V v)
    (hdim : finrank ℝ E = 3) (hrel : ∑ i, v i = 0) :
    ∃ b : Basis (Fin 3) ℝ E, ∀ x, x ∈ V ↔ ∃ c : Fin 3 → ℝ,
      (∀ i, c i = 1 ∨ c i = -1) ∧ x = ∑ i, c i • b i := by
  let b := fun i : Fin 3 => (1/2:ℝ) • (v 0 + v i.succ)
  have he : v 0 + v 1 + v 2 + v 3 = 0 := (Fin.sum_univ_four v).symm.trans hrel
  have h3 : v 3 = -(v 0 + v 1 + v 2) := eq_neg_of_add_eq_zero_left
    ((add_comm _ _).trans he)
  have b0 : b 0 = (1/2:ℝ) • (v 0 + v 1) := rfl
  have b1 : b 1 = (1/2:ℝ) • (v 0 + v 2) := rfl
  have b2 : b 2 = (1/2:ℝ) • (v 0 + v 3) := rfl
  have pats := signs b v
    (by rw [b0,b1,b2,h3]; module) (by rw [b0,b1,b2,h3]; module)
    (by rw [b0,b1,b2,h3]; module) (by rw [b0,b1,b2,h3]; module)
  have span : ⊤ ≤ Submodule.span ℝ (Set.range b) := by
    rw [← h.full, Submodule.span_le]
    rintro x ⟨i,rfl⟩
    obtain ⟨c,-,hc⟩ := (pats (v i)).mp ⟨i,.inl rfl⟩
    rw [hc]
    exact Submodule.sum_mem _ (fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))
  have hc : Fintype.card (Fin 3) = finrank ℝ E := by rw [hdim,Fintype.card_fin]
  let B := basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_of_top_le_span_of_card_eq_finrank span hc) hc
  refine ⟨B, fun x => ?_⟩
  have hB : ⇑B = b := by simp [B, basisOfLinearIndependentOfCardEqFinrank]
  rw [hB, h.verts]
  exact pats x

end FewFaces.Circuit
