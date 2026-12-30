import FewFaces.Degree

/-! Counting by neighbors in a centrally symmetric vertex set. -/

noncomputable section
open Finset
open scoped Classical
namespace FewFaces

variable {E : Type} [AddCommGroup E] [Module ℝ E] {V : Finset E}

theorem degree_sum : (darts V).card = ∑ z ∈ V, (nbrs V z).card := by
  simp only [darts,nbrs,card_filter,sum_product]

/-- One neighboring representative from each other antipodal pair suffices
to cover the vertices by the closed neighborhood and its reflection. -/
theorem simple_size (hs : ∀ z ∈ V, -z ∈ V) (_hn : ∀ z ∈ V, z ≠ 0)
    (ha : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → x ≠ -y → Adj V x y ∨ Adj V x (-y))
    {x : E} (hx : x ∈ V) : V.card ≤ 2*((nbrs V x).card+1) := by
  let S := insert x (nbrs V x)
  have hsub : V ⊆ S ∪ S.image Neg.neg := by
    intro y hy
    by_cases hxy : x = y
    · exact mem_union_left _ (mem_insert.mpr (.inl hxy.symm))
    by_cases ho : x = -y
    · exact mem_union_right _ (mem_image.mpr ⟨-y,mem_insert.mpr (.inl ho.symm),neg_neg y⟩)
    rcases ha x hx y hy hxy ho with h | h
    · exact mem_union_left _ (mem_insert.mpr (.inr (mem_nbrs.mpr ⟨hy,h⟩)))
    · exact mem_union_right _ (mem_image.mpr ⟨-y,mem_insert.mpr
        (.inr (mem_nbrs.mpr ⟨hs y hy,h⟩)),neg_neg y⟩)
  rw [two_mul]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_insert_le _ _) (card_image_le.trans (card_insert_le _ _))))

/-- If every non-antipodal pair is an edge, at most two vertices lie outside
the open neighborhood. -/
theorem complete_size (_hs : ∀ z ∈ V, -z ∈ V) (_hn : ∀ z ∈ V, z ≠ 0)
    (ha : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → x ≠ -y → Adj V x y)
    {x : E} (hx : x ∈ V) : V.card ≤ (nbrs V x).card+2 := by
  have hsub : V ⊆ insert x (insert (-x) (nbrs V x)) := by
    intro y hy
    by_cases hxy : x = y
    · exact mem_insert.mpr (.inl hxy.symm)
    refine mem_insert.mpr (.inr (mem_insert.mpr ?_))
    by_cases ho : x = -y
    · exact .inl (neg_eq_iff_eq_neg.mpr ho).symm
    exact .inr (mem_nbrs.mpr ⟨hy,ha x hx y hy hxy ho⟩)
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans
    (Nat.succ_le_succ (card_insert_le _ _)))

end FewFaces
