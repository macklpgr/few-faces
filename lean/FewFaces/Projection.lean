import FewFaces.Lift
import FewFaces.Incident

/-!
# Projecting along a missing edge

All directed edges of the image can be lifted injectively. To keep the
lifts disjoint from the edges incident to the four removed vertices, we
discard only image edges whose segments contain a collapsed point. Each
of the two collapsed points costs at most two orientations.
-/

noncomputable section
open Finset
open scoped Classical
namespace FewFaces

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {V : Finset E} {W : Finset F}

/-- If a segment between vertices reaches an exposed edge away from its
starting point, its other endpoint is one of the two vertices of the edge. -/
private theorem forced_endpoint {a b c d t : F} (ha : a ∈ W) (hb : b ∈ W)
    (hcd : (c,d) ∈ darts W) (hab : t ∈ segment ℝ a b)
    (ht : t ∈ segment ℝ c d) (hne : t ≠ a) : b = c ∨ b = d := by
  obtain ⟨_,_,f,he,hf⟩ := mem_darts.mp hcd
  have hu : f a ≤ f c := by
    by_cases hac : a = c
    · exact hac ▸ le_rfl
    by_cases had : a = d
    · rw [had, he]
    exact (hf a ha hac had).le
  have hm : f t = f c := by
    obtain ⟨u,v,_,_,huv,h⟩ := ht
    rw [← h,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← he,
        ← add_mul,huv,one_mul]
  obtain ⟨s,r,hs,hr,hsr,h⟩ := hab
  have hr' : 0 < r := hr.lt_of_ne fun h0 => by
    have hr0 := h0.symm
    have hs1 : s = 1 := by linarith
    apply hne
    simpa only [hr0,hs1,zero_smul,one_smul,add_zero] using h.symm
  rw [← h,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hm
  by_contra! hn
  have hlt := mul_lt_mul_of_pos_left (hf b hb hn.1 hn.2) hr'
  have heq : s * f c + r * f c = f c := by rw [← add_mul,hsr,one_mul]
  linarith [mul_le_mul_of_nonneg_left hu hs]

/-- A point outside the vertex set belongs to at most one unoriented edge. -/
private theorem blocked_darts {t : F} (ht : t ∉ W) :
    ((darts W).filter (fun p => t ∈ segment ℝ p.1 p.2)).card ≤ 2 := by
  let A := (darts W).filter (fun p => t ∈ segment ℝ p.1 p.2)
  change A.card ≤ 2
  rcases A.eq_empty_or_nonempty with h | ⟨⟨c,d⟩,h⟩
  · simp [h]
  obtain ⟨hcd,hseg⟩ := mem_filter.mp h
  have hsub : A ⊆ ({(c,d),(d,c)} : Finset (F × F)) := by
    rintro ⟨a,b⟩ hab
    obtain ⟨hd,he⟩ := mem_filter.mp hab
    obtain ⟨⟨ha,hb⟩,hne,_⟩ := mem_darts.mp hd
    change t ∈ segment ℝ a b at he
    have h₁ := forced_endpoint ha hb hcd he hseg (fun eq => ht (eq.symm ▸ ha))
    rw [segment_symm] at he
    have h₂ := forced_endpoint hb ha hcd he hseg (fun eq => ht (eq.symm ▸ hb))
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
    · exact (hne (h₂.trans h₁.symm)).elim
    · exact mem_insert_of_mem (mem_singleton.mpr (Prod.ext h₂ h₁))
    · exact mem_insert.mpr (.inl (Prod.ext h₂ h₁))
    · exact (hne (h₂.trans h₁.symm)).elim
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans
    (Nat.succ_le_succ (card_singleton _).le))

/-- On the remaining image darts, choose lifts away from the removed
vertices. The projected start and a second projected point determine the
orientation and the edge, so the choice is injective. -/
private theorem lift_away (hp : ∀ x ∈ V, Peak V x) (q : E →ₗ[ℝ] F)
    (hin : ∀ x ∈ V, q x ∈ convexHull ℝ (W : Set F))
    (hout : ∀ z ∈ W, ∃ x ∈ V, q x = z) {t : F} {S : Finset E}
    (hS : ∀ z ∈ S, q z = t ∨ q z = -t) :
    ((darts W).filter fun p => ¬ (t ∈ segment ℝ p.1 p.2 ∨ -t ∈ segment ℝ p.1 p.2)).card ≤
    ((darts V).filter fun p => ¬ (p.1 ∈ S ∨ p.2 ∈ S)).card := by
  let A := (darts W).filter fun p => ¬ (t ∈ segment ℝ p.1 p.2 ∨ -t ∈ segment ℝ p.1 p.2)
  let B := (darts V).filter fun p => ¬ (p.1 ∈ S ∨ p.2 ∈ S)
  change A.card ≤ B.card
  have lift (p : ↥A) : ∃ e : ↥B, q e.val.1 = p.val.1 ∧
      q e.val.2 ∈ segment ℝ p.val.1 p.val.2 ∧ q e.val.1 ≠ q e.val.2 := by
    obtain ⟨hd,hfree⟩ := mem_filter.mp p.property
    obtain ⟨x,y,hxy,hx,hy,hne⟩ := lift_dart hp q hin hout (show (p.val.1,p.val.2) ∈ darts W from hd)
    have avoid (z : E) (hz : q z ∈ segment ℝ p.val.1 p.val.2) : z ∉ S := by
      intro h
      apply hfree
      rcases hS z h with he | he
      · exact .inl (he ▸ hz)
      · exact .inr (he ▸ hz)
    have hs : (x,y) ∈ B := mem_filter.mpr ⟨hxy,
      not_or.mpr ⟨avoid x (by rw [hx]; exact left_mem_segment _ _ _),avoid y hy⟩⟩
    exact ⟨⟨(x,y),hs⟩,hx,hy,hne⟩
  choose f hf using lift
  apply card_le_card_of_injective (f := f)
  intro p r eq
  obtain ⟨hx,hy,hne⟩ := hf p
  obtain ⟨hu,hv,_⟩ := hf r
  rw [← eq] at hu hv
  have he := hx.symm.trans hu
  have hp' : (p.val.1,p.val.2) ∈ darts W := (mem_filter.mp p.property).1
  have hr' : (r.val.1,r.val.2) ∈ darts W := (mem_filter.mp r.property).1
  obtain ⟨⟨ha,hb⟩,hab⟩ := mem_darts.mp hp'
  have hne' : q (f p).val.2 ≠ p.val.1 := by rw [← hx]; exact hne.symm
  have he' := forced_endpoint ha hb hr' hy hv hne'
  exact Subtype.ext (Prod.ext he (he'.resolve_left fun h => hab.1 (he.trans h.symm)))

/-- A projection along a nonedge loses the two antipodal stars counted by
degree, up to at most four blocked image darts and four double counts when
the other choice of sign is an edge. -/
theorem projection_count (hp : ∀ x ∈ V, Peak V x) (hs : ∀ z ∈ V, -z ∈ V)
    (hn : ∀ z ∈ V, z ≠ 0) (hna : ∀ z ∈ V, ¬ Adj V z (-z)) (q : E →ₗ[ℝ] F)
    (hin : ∀ x ∈ V, q x ∈ convexHull ℝ (W : Set F))
    (hout : ∀ z ∈ W, ∃ x ∈ V, q x = z) (hpW : ∀ z ∈ W, Peak W z)
    {x y : E} (hx : x ∈ V) (hy : y ∈ V) (hne : x ≠ y) (ho : x ≠ -y)
    (hker : q.ker = Submodule.span ℝ {x-y}) (hmiss : ¬ Adj V x y) :
    (darts W).card + 4*((nbrs V x).card + (nbrs V y).card) ≤
      (darts V).card + 4 + (if Adj V x (-y) then 4 else 0) := by
  let S : Finset E := {x,-x,y,-y}
  have he : q x = q y := by
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hker]
    exact Submodule.mem_span_singleton_self _
  have hS : ∀ z ∈ S, q z = q x ∨ q z = -(q x) := by
    intro z hz
    simp only [S,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> simp [he]
  have hnot : (x,y) ∉ darts V := fun h => hmiss (mem_darts.mp h).2
  have h₁ := nonedge_hidden hp q hin hpW hx hy hne hker hnot
  have h₂ : -(q x) ∉ W := by
    have hin' : ∀ z ∈ V, (-q) z ∈ convexHull ℝ (W : Set F) := by
      intro z hz
      simpa using hin (-z) (hs z hz)
    have hker' : (-q).ker = Submodule.span ℝ {x-y} := by
      rw [← hker]
      ext z
      simp
    exact nonedge_hidden hp (-q) hin' hpW hx hy hne hker' hnot
  let bad (p : F × F) := q x ∈ segment ℝ p.1 p.2 ∨ -(q x) ∈ segment ℝ p.1 p.2
  have hbad : ((darts W).filter bad).card ≤ 4 := by
    unfold bad
    rw [filter_or]
    exact (card_union_le _ _).trans (Nat.add_le_add (blocked_darts h₁) (blocked_darts h₂))
  have hW := card_filter_add_card_filter_not (s := darts W) bad
  have hV := card_filter_add_card_filter_not (s := darts V) (fun p => p.1 ∈ S ∨ p.2 ∈ S)
  have hl := lift_away hp q hin hout hS
  have hi := incident_bound hs hn hna hx hy hne ho hmiss
  unfold bad at hbad hW
  unfold S at hV hl
  omega

end FewFaces
