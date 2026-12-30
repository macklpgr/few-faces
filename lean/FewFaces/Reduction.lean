import FewFaces.Geometry
import FewFaces.Valence
import Mathlib.Analysis.Normed.Group.Quotient

/-! Passing to the vertices before and after taking a quotient. -/
noncomputable section
open scoped Classical
open Module Set
namespace FewFaces

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Finset E} {P : Set E}

omit [FiniteDimensional ℝ E] in
theorem extreme_neg (hs : ∀ z ∈ P, -z ∈ P) :
    ∀ z ∈ P.extremePoints ℝ, -z ∈ P.extremePoints ℝ := by
  let f : E ≃ₗ[ℝ] E := LinearEquiv.neg ℝ
  have e : f '' P = P := by
    exact Subset.antisymm (by rintro _ ⟨x,hx,rfl⟩; exact hs x hx)
      (fun x hx => ⟨-x,hs _ hx,neg_neg _⟩)
  have h := image_extremePoints (𝕜 := ℝ) f P
  rw [e] at h
  exact fun x hx => h ▸ (show -x ∈ f '' P.extremePoints ℝ from ⟨x,hx,rfl⟩)

omit [FiniteDimensional ℝ E] in
theorem span_vertices {U V : Finset E}
    (he : convexHull ℝ (U : Set E) = convexHull ℝ (V : Set E))
    (hf : Submodule.span ℝ (V : Set E) = ⊤) : Submodule.span ℝ (U : Set E) = ⊤ := by
  apply top_unique
  rw [← hf,Submodule.span_le]
  have h := convexHull_min (Submodule.subset_span (R := ℝ) (s := (U : Set E)))
      (Submodule.span ℝ (U : Set E)).convex
  rw [he] at h
  exact (subset_convexHull ℝ _).trans h

theorem full_span (h : finrank ℝ (affineSpan ℝ (V : Set E)).direction = finrank ℝ E) :
    Submodule.span ℝ (V : Set E) = ⊤ := by
  rw [direction_affineSpan,vectorSpan_def] at h
  apply top_unique
  rw [← Submodule.eq_top_of_finrank_eq h,Submodule.span_le]
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_vsub.mp hz
  exact Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)

omit [FiniteDimensional ℝ E] in
theorem no_origin (hf : Submodule.span ℝ (V : Set E) = ⊤)
    (hs : ∀ z ∈ V, -z ∈ V) (hp : ∀ z ∈ V, Peak V z) (hd : 2 ≤ finrank ℝ E) :
    ∀ z ∈ V, z ≠ 0 := by
  rintro z hz rfl
  obtain ⟨f,h⟩ := hp 0 hz
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < finrank ℝ E)
      (degree_le hf hs hp hz))
  obtain ⟨hv,hn,_⟩ := mem_nbrs.mp hy
  have h1 := h y hv hn.symm
  have h2 := h (-y) (hs y hv) (neg_ne_zero.mpr hn.symm)
  rw [map_neg] at h2
  rw [map_zero] at h1 h2
  linarith

omit [FiniteDimensional ℝ E] in
theorem no_antipodes (hf : Submodule.span ℝ (V : Set E) = ⊤)
    (hs : ∀ z ∈ V, -z ∈ V) (hp : ∀ z ∈ V, Peak V z) (hd : 2 ≤ finrank ℝ E) :
    ∀ z ∈ V, ¬ Adj V z (-z) := by
  rintro z hz ⟨_,f,e,h⟩
  rw [map_neg] at e
  have sub : nbrs V z ⊆ ({-z} : Finset E) := by
    intro y hy
    obtain ⟨hv,hn,_⟩ := mem_nbrs.mp hy
    apply Finset.mem_singleton.mpr
    by_contra hne
    have h1 := h y hv hn.symm hne
    have h2 := h (-y) (hs y hv) (fun k => hne (neg_eq_iff_eq_neg.mp k)) (fun k => hn (neg_injective k).symm)
    rw [map_neg] at h2
    linarith
  have hle := (degree_le hf hs hp hz).trans (Finset.card_le_card sub)
  rw [Finset.card_singleton] at hle
  omega

theorem quotient_vertices (hf : Submodule.span ℝ (V : Set E) = ⊤)
    (hs : ∀ z ∈ V, -z ∈ V) (N : Submodule ℝ E) :
    ∃ W : Finset (E ⧸ N), Submodule.span ℝ (W : Set (E ⧸ N)) = ⊤ ∧
      (∀ z ∈ W, -z ∈ W) ∧ (∀ z ∈ W, Peak W z) ∧
      (∀ x ∈ V, N.mkQ x ∈ convexHull ℝ (W : Set (E ⧸ N))) ∧
      (∀ z ∈ W, ∃ x ∈ V, N.mkQ x = z) := by
  let _ : IsClosed (N : Set E) := N.isClosed_of_finiteDimensional
  let U := V.image N.mkQ
  obtain ⟨W,hw,he,hp⟩ := hull_vertices U
  have fu : Submodule.span ℝ (U : Set (E ⧸ N)) = ⊤ := by
    unfold U
    rw [Finset.coe_image,Submodule.span_image,hf,Submodule.map_top,
      LinearMap.range_eq_top.mpr N.mkQ_surjective]
  refine ⟨W,span_vertices he fu,?_,hp,?_,?_⟩
  · have su : (fun z => -z) '' (U : Set (E ⧸ N)) = U := by
      have neg (z) (hz : z ∈ U) : -z ∈ U := by
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_image.mpr ⟨-x,hs x hx,map_neg _ _⟩
      exact Subset.antisymm (by rintro _ ⟨z,hz,rfl⟩; exact neg z hz)
        (fun z hz => ⟨-z,neg z hz,neg_neg _⟩)
    have hs' : ∀ z ∈ convexHull ℝ (U : Set (E ⧸ N)), -z ∈ convexHull ℝ (U : Set (E ⧸ N)) := by
      have e := (LinearEquiv.neg ℝ (M := E ⧸ N)).toLinearMap.image_convexHull (U : Set (E ⧸ N))
      change (fun z => -z) '' _ = convexHull ℝ ((fun z => -z) '' _) at e
      rw [su] at e
      exact fun z hz => e.subset ⟨z,hz,rfl⟩
    intro z hz
    exact hw.symm.subset (extreme_neg hs' z (hw.subset hz))
  · intro x hx
    rw [he]
    exact subset_convexHull ℝ _ (Finset.mem_image_of_mem N.mkQ hx)
  · intro z hz
    exact Finset.mem_image.mp (show z ∈ U from extremePoints_convexHull_subset (hw.subset hz))

end FewFaces
