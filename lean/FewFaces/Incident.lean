import FewFaces.Basic

/-! Counting the directed edges lost on removing two antipodal pairs where
one of the four possible edges between the pairs is missing. -/

noncomputable section
open Finset
open scoped Classical
namespace FewFaces

variable {E : Type} [AddCommGroup E] [Module ℝ E] {V : Finset E} {x y : E}

private theorem reverse_adj (h : Adj V x y) : Adj V y x := by
  obtain ⟨hne,f,he,hf⟩ := h
  exact ⟨hne.symm,f,he.symm,fun z hz hzy hzx => he ▸ hf z hz hzx hzy⟩

private theorem reflect_adj (hs : ∀ z ∈ V, -z ∈ V) (h : Adj V x y) : Adj V (-x) (-y) := by
  obtain ⟨hne,f,he,hf⟩ := h
  refine ⟨neg_injective.ne hne,-f,by simp [he],?_⟩
  intro z hz hzx hzy
  have := hf (-z) (hs z hz)
    (fun e => hzx (neg_eq_iff_eq_neg.mp e)) (fun e => hzy (neg_eq_iff_eq_neg.mp e))
  simpa using this

private theorem reflect_degree (hs : ∀ z ∈ V, -z ∈ V) (x : E) :
    (nbrs V (-x)).card = (nbrs V x).card := by
  symm
  apply card_bij (fun z _ => -z)
  · intro z hz
    obtain ⟨hV,ha⟩ := mem_nbrs.mp hz
    exact mem_nbrs.mpr ⟨hs z hV, reflect_adj hs ha⟩
  · exact fun _ _ _ _ h => neg_injective h
  · intro z hz
    obtain ⟨hV,ha⟩ := mem_nbrs.mp hz
    exact ⟨-z,mem_nbrs.mpr ⟨hs z hV,by simpa using reflect_adj hs ha⟩,neg_neg z⟩

private theorem count_out {S : Finset E} (hS : S ⊆ V) :
    ((darts V).filter (fun p => p.1 ∈ S)).card = ∑ z ∈ S, (nbrs V z).card := by
  have he : (darts V).filter (fun p => p.1 ∈ S) =
      (S ×ˢ V).filter (fun p => Adj V p.1 p.2) := by
    ext ⟨u,v⟩
    simp only [mem_filter, mem_darts, mem_product]
    exact ⟨fun ⟨⟨⟨_,hv⟩,ha⟩,hu⟩ => ⟨⟨hu,hv⟩,ha⟩,
      fun ⟨⟨hu,hv⟩,ha⟩ => ⟨⟨⟨hS hu,hv⟩,ha⟩,hu⟩⟩
  rw [he]
  simp only [card_filter,sum_product,nbrs]

private theorem count_in (S : Finset E) :
    ((darts V).filter (fun p => p.2 ∈ S)).card =
    ((darts V).filter (fun p => p.1 ∈ S)).card := by
  apply card_bij (fun p _ => p.swap)
  · rintro ⟨u,v⟩ h
    obtain ⟨hd,hv⟩ := mem_filter.mp h
    obtain ⟨⟨hu,hv'⟩,ha⟩ := mem_darts.mp hd
    exact mem_filter.mpr ⟨mem_darts.mpr ⟨⟨hv',hu⟩,reverse_adj ha⟩,hv⟩
  · exact fun _ _ _ _ h => Prod.swap_injective h
  · rintro ⟨u,v⟩ h
    obtain ⟨hd,hu⟩ := mem_filter.mp h
    obtain ⟨⟨hu',hv⟩,ha⟩ := mem_darts.mp hd
    exact ⟨(v,u),mem_filter.mpr ⟨mem_darts.mpr ⟨⟨hv,hu'⟩,reverse_adj ha⟩,hu⟩,rfl⟩

private theorem inside (hs : ∀ z ∈ V, -z ∈ V) (hna : ∀ z ∈ V, ¬ Adj V z (-z))
    (hx : x ∈ V) (hy : y ∈ V) (hmiss : ¬ Adj V x y)
    {u v : E} (hu : u ∈ ({x,-x,y,-y} : Finset E)) (hv : v ∈ ({x,-x,y,-y} : Finset E))
    (ha : Adj V u v) :
    Adj V x (-y) ∧ (u,v) ∈ ({(x,-y),(-x,y),(y,-x),(-y,x)} : Finset (E × E)) := by
  have hn : ¬ Adj V (-x) (-y) := fun h => hmiss (by simpa using reflect_adj hs h)
  have hneg : Adj V (-x) y → Adj V x (-y) := fun h => by simpa using reflect_adj hs h
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl
  · exact (ha.1 rfl).elim
  · exact (hna _ hx ha).elim
  · exact (hmiss ha).elim
  · exact ⟨ha,by simp⟩
  · exact (hna _ hx (reverse_adj ha)).elim
  · exact (ha.1 rfl).elim
  · exact ⟨hneg ha,by simp⟩
  · exact (hn ha).elim
  · exact (hmiss (reverse_adj ha)).elim
  · exact ⟨hneg (reverse_adj ha),by simp⟩
  · exact (ha.1 rfl).elim
  · exact (hna _ hy ha).elim
  · exact ⟨reverse_adj ha,by simp⟩
  · exact (hn (reverse_adj ha)).elim
  · exact (hna _ hy (reverse_adj ha)).elim
  · exact (ha.1 rfl).elim

/-- Count both orientations by their start and end. If the pairs have any
edges between them, at most four directed edges are counted twice. -/
theorem incident_bound (hs : ∀ z ∈ V, -z ∈ V) (hn : ∀ z ∈ V, z ≠ 0)
    (hna : ∀ z ∈ V, ¬ Adj V z (-z)) (hx : x ∈ V) (hy : y ∈ V)
    (hne : x ≠ y) (ho : x ≠ -y) (hmiss : ¬ Adj V x y) :
    4*((nbrs V x).card + (nbrs V y).card) ≤
      ((darts V).filter (fun p => p.1 ∈ ({x,-x,y,-y} : Finset E) ∨
        p.2 ∈ ({x,-x,y,-y} : Finset E))).card + (if Adj V x (-y) then 4 else 0) := by
  let S : Finset E := {x,-x,y,-y}
  let A := (darts V).filter fun p => p.1 ∈ S
  let B := (darts V).filter fun p => p.2 ∈ S
  have hS : S ⊆ V := by
    intro z hz
    simp only [S,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact hx
    · exact hs _ hx
    · exact hy
    · exact hs _ hy
  have hA : A.card = 2*((nbrs V x).card + (nbrs V y).card) := by
    have antipodes (z : E) (hz : z ∈ V) : z ≠ -z := by
      intro he
      apply smul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (hn z hz)
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp he
    have hxx := antipodes x hx
    have hyy := antipodes y hy
    have hxy : -x ≠ y := fun e => ho (neg_eq_iff_eq_neg.mp e)
    have hxy' : -x ≠ -y := neg_injective.ne hne
    change ((darts V).filter (fun p => p.1 ∈ S)).card = _
    rw [count_out hS]
    unfold S
    rw [sum_insert (by simp [hxx,hne,ho]),sum_insert (by simp [hxy,hxy']),
      sum_insert (by simp [hyy]),sum_singleton,reflect_degree hs x,reflect_degree hs y]
    omega
  have hB : B.card = A.card := count_in S
  have hI : (A ∩ B).card ≤ if Adj V x (-y) then 4 else 0 := by
    let C : Finset (E × E) := {(x,-y),(-x,y),(y,-x),(-y,x)}
    have hsub : ∀ p ∈ A ∩ B, Adj V x (-y) ∧ p ∈ C := by
      rintro ⟨u,v⟩ h
      obtain ⟨ha,hb⟩ := mem_inter.mp h
      obtain ⟨hd,hu⟩ := mem_filter.mp ha
      exact inside hs hna hx hy hmiss hu (mem_filter.mp hb).2 (mem_darts.mp hd).2
    split
    · have hC : C.card ≤ 4 := by
        unfold C
        exact (card_insert_le _ _).trans (Nat.succ_le_succ
          ((card_insert_le _ _).trans (Nat.succ_le_succ
          ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))))
      exact (card_le_card fun p hp => (hsub p hp).2).trans hC
    · next h =>
        have he : A ∩ B = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => h (hsub p hp).1
        simp [he]
  rw [filter_or]
  change 4*((nbrs V x).card + (nbrs V y).card) ≤ (A ∪ B).card + _
  have := card_union_add_card_inter A B
  omega

end FewFaces
