import FewFaces.Basic

/-!
# Antipodal labels

Choose the earlier member of each pair in a well-order. Since negating
a vector preserves its linear span, the representatives still span.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace FewFaces

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Finset E}

theorem labels [FiniteDimensional ℝ E] (hfull : Submodule.span ℝ (V : Set E) = ⊤)
    (hs : ∀ z ∈ V, -z ∈ V) (hn : ∀ z ∈ V, z ≠ 0) :
    ∃ p : ℕ, V.card = 2*p ∧ finrank ℝ E ≤ p ∧ ∃ v : Fin p → E,
      Submodule.span ℝ (Set.range v) = ⊤ ∧ Function.Injective v ∧
      (∀ i j, v i ≠ -v j) ∧ (∀ x, x ∈ V ↔ ∃ i, x = v i ∨ x = -v i) := by
  let S := V.filter (fun x => WellOrderingRel x (-x))
  have hop (x) (hx : x ∈ S) (y) (hy : y ∈ S) : x ≠ -y := by
    rintro rfl
    have hxy := (mem_filter.mp hx).2
    rw [neg_neg] at hxy
    exact asymm hxy (mem_filter.mp hy).2
  have hsplit : V = S ∪ S.image Neg.neg := by
    ext x
    rw [mem_union, mem_image]
    constructor
    · intro hx
      rcases trichotomous_of WellOrderingRel x (-x) with h|h|h
      · exact .inl (mem_filter.mpr ⟨hx,h⟩)
      · exfalso
        apply smul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (hn x hx)
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp h
      · exact .inr ⟨-x,mem_filter.mpr ⟨hs x hx,by rwa [neg_neg]⟩,neg_neg x⟩
    · rintro (hx|⟨y,hy,rfl⟩)
      · exact (mem_filter.mp hx).1
      · exact hs y (mem_filter.mp hy).1
  have hd : Disjoint S (S.image Neg.neg) := by
    apply disjoint_left.mpr
    intro x hx h
    obtain ⟨y,hy,he⟩ := mem_image.mp h
    exact hop x hx y hy he.symm
  have hc : V.card = 2*S.card := by
    rw [hsplit,card_union_of_disjoint hd,card_image_of_injective S neg_injective,two_mul]
  let v := fun i : Fin S.card => (S.equivFin.symm i).val
  have hv (i) : v i ∈ S := (S.equivFin.symm i).property
  have hr (x) (hx : x ∈ S) : x = v (S.equivFin ⟨x,hx⟩) := by simp [v]
  have hf (x) : x ∈ V ↔ ∃ i, x = v i ∨ x = -v i := by
    rw [hsplit,mem_union,mem_image]
    constructor
    · rintro (hx|⟨y,hy,rfl⟩)
      · exact ⟨_,.inl (hr x hx)⟩
      · exact ⟨_,.inr (congrArg Neg.neg (hr y hy))⟩
    · rintro ⟨i,rfl|rfl⟩
      · exact .inl (hv i)
      · exact .inr ⟨v i,hv i,rfl⟩
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    apply top_unique
    rw [← hfull,Submodule.span_le]
    intro x hx
    obtain ⟨i,rfl|rfl⟩ := (hf x).mp hx
    · exact Submodule.subset_span ⟨i,rfl⟩
    · exact Submodule.neg_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  refine ⟨S.card,hc,?_,v,hspan,?_,fun i j => hop _ (hv i) _ (hv j),hf⟩
  · have he := (Fintype.linearCombination ℝ v).finrank_range_le
    rwa [Fintype.range_linearCombination,hspan,finrank_top,finrank_pi,Fintype.card_fin] at he
  · exact fun _ _ e => S.equivFin.symm.injective (Subtype.ext e)

theorem labels_basis [FiniteDimensional ℝ E] {p : ℕ} (v : Fin p → E)
    (hfull : Submodule.span ℝ (Set.range v) = ⊤) (hdim : finrank ℝ E = p) :
    ∃ b : Basis (Fin p) ℝ E, ∀ i, b i = v i := by
  have he : Fintype.card (Fin p) = finrank ℝ E := by rw [hdim,Fintype.card_fin]
  have hi := linearIndependent_of_top_le_span_of_card_eq_finrank hfull.ge he
  exact ⟨Basis.mk hi hfull.ge, fun i => congrFun (Basis.coe_mk hi hfull.ge) i⟩

end FewFaces
