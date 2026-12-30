import FewFaces.Hull
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Between

/-! Vertices and actual one-dimensional faces of finite convex hulls. -/
noncomputable section
open scoped Classical
open Module Set
namespace FewFaces

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Finset E} {P S : Set E} {x y : E}

/-- One-dimensional nonempty convex extreme subsets. -/
def IsEdge (P S : Set E) : Prop :=
  S.Nonempty ∧ Convex ℝ S ∧ IsExtreme ℝ P S ∧ finrank ℝ (affineSpan ℝ S).direction = 1

def edges (P : Set E) : ℕ := Nat.card {S : Set E // IsEdge P S}

omit [FiniteDimensional ℝ E] in
theorem recover (he : IsExtreme ℝ (convexHull ℝ (V : Set E)) S) (hc : Convex ℝ S) :
    convexHull ℝ ((V : Set E) ∩ S) = S := by
  have r : range (fun t : V => (t : E)) = (V : Set E) := Subtype.range_coe
  have h := Hull.recover (fun t : V => (t : E)) (S := S) (by rwa [r]) hc
  rwa [image_preimage_eq_range_inter, r] at h

theorem exposing (he : IsExtreme ℝ (convexHull ℝ (V : Set E)) S) (hc : Convex ℝ S)
    (hx : x ∈ S) : ∃ f : E →ₗ[ℝ] ℝ, (∀ z ∈ S, f z = f x) ∧ ∀ z ∈ V, z ∉ S → f z < f x := by
  have r : range (fun t : V => (t : E)) = (V : Set E) := Subtype.range_coe
  have h := Hull.isExposed_of_extreme (fun t : V => (t : E)) (S := S) (by rwa [r]) hc
  rw [r] at h
  obtain ⟨f,hf⟩ := h ⟨x,hx⟩
  have hm := hx
  rw [hf] at hm
  refine ⟨f.toLinearMap, ?_, ?_⟩
  · intro z hz
    rw [hf] at hz
    exact le_antisymm (hm.2 _ hz.1) (hz.2 _ hm.1)
  · intro z hz hn
    apply lt_of_not_ge
    intro hzx
    apply hn
    rw [hf]
    exact ⟨subset_convexHull ℝ _ hz,fun t ht => (hm.2 t ht).trans hzx⟩

theorem cut (hx : x ∈ V) (f : E →ₗ[ℝ] ℝ) (hf : ∀ z ∈ V, f z ≤ f x) :
    IsExtreme ℝ (convexHull ℝ (V : Set E)) (convexHull ℝ ((V : Set E) ∩ {z | f z = f x})) := by
  let Q := convexHull ℝ (V : Set E)
  let S := {z ∈ Q | f z = f x}
  have up : Q ⊆ {z | f z ≤ f x} := convexHull_min (fun z hz => hf z hz)
    (convex_halfSpace_le f.isLinear _)
  have ex : IsExposed ℝ Q S := by
    intro _
    refine ⟨f.toContinuousLinearMap, ?_⟩
    ext z
    exact ⟨fun h => ⟨h.1,fun t ht => (show f t ≤ f x from up ht).trans_eq h.2.symm⟩,
      fun h => ⟨h.1, le_antisymm (up h.1) (h.2 x (subset_convexHull ℝ _ hx))⟩⟩
  have he := ex.isExtreme
  have eq : (V : Set E) ∩ {z | f z = f x} = (V : Set E) ∩ S := by
    ext z
    exact ⟨fun h => ⟨h.1,subset_convexHull ℝ _ h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rwa [eq,recover he (ex.convex (convex_convexHull _ _))]

theorem vertices_of_peaks (hp : ∀ z ∈ V, Peak V z) :
    (convexHull ℝ (V : Set E)).extremePoints ℝ = (V : Set E) := by
  apply extremePoints_convexHull_subset.antisymm
  intro x hx
  obtain ⟨f,h⟩ := hp x hx
  have eq : (V : Set E) ∩ {z | f z = f x} = {x} := by
    ext z
    exact ⟨fun hz => by_contra fun hn => (h z hz.1 hn).ne hz.2, by rintro rfl; exact ⟨hx,rfl⟩⟩
  have e := cut hx f (fun z hz => (eq_or_ne z x).elim (by rintro rfl; exact le_rfl)
    (fun hn => (h z hz hn).le))
  rw [eq,convexHull_singleton,isExtreme_singleton] at e
  exact e

theorem hull_vertices (V : Finset E) :
    ∃ W : Finset E, (W : Set E) = (convexHull ℝ (V : Set E)).extremePoints ℝ ∧
      convexHull ℝ (W : Set E) = convexHull ℝ (V : Set E) ∧ ∀ x ∈ W, Peak W x := by
  have hf := V.finite_toSet.subset (extremePoints_convexHull_subset (𝕜 := ℝ))
  let W := hf.toFinset
  have eq : (W : Set E) = _ := hf.coe_toFinset
  have h : convexHull ℝ (W : Set E) = convexHull ℝ (V : Set E) := by
    rw [eq, ← (hf.isCompact_convexHull ℝ).isClosed.closure_eq,
      closure_convexHull_extremePoints (V.finite_toSet.isCompact_convexHull ℝ) (convex_convexHull _ _)]
  refine ⟨W,eq,h,?_⟩
  intro x hx
  have he : IsExtreme ℝ (convexHull ℝ (W : Set E)) {x} := by
    rw [isExtreme_singleton,h,← eq]
    exact hx
  obtain ⟨f,_,hf⟩ := exposing he (convex_singleton _) (mem_singleton x)
  exact ⟨f,hf⟩

theorem adj_edge (hx : x ∈ V) (hy : y ∈ V) (ha : Adj V x y) :
    IsEdge (convexHull ℝ (V : Set E)) (segment ℝ x y) ∧
      (V : Set E) ∩ segment ℝ x y = {x,y} := by
  obtain ⟨hne,f,hxy,hf⟩ := ha
  have le (z) (hz : z ∈ V) : f z ≤ f x := by
    by_cases h : z = x
    · simp [h]
    by_cases k : z = y
    · simp [k,hxy]
    exact (hf z hz h k).le
  have eq : (V : Set E) ∩ {z | f z = f x} = {x,y} := by
    ext z
    constructor
    · intro h
      by_cases hzx : z = x
      · exact Or.inl hzx
      exact Or.inr (by_contra fun hzy => (hf z h.1 hzx hzy).ne h.2)
    · rintro (rfl|h)
      · exact ⟨hx,rfl⟩
      · rw [mem_singleton_iff] at h
        subst z
        exact ⟨hy,hxy.symm⟩
  have he := cut hx f le
  rw [eq,convexHull_pair] at he
  refine ⟨⟨⟨x,left_mem_segment ℝ x y⟩,convex_segment _ _,he,?_⟩, ?_⟩
  · rw [← convexHull_pair, affineSpan_convexHull, direction_affineSpan, vectorSpan_pair,
      vsub_eq_sub,finrank_span_singleton (sub_ne_zero.mpr hne)]
  · apply Set.Subset.antisymm
    · intro z hz
      rw [← eq]
      refine ⟨hz.1, ?_⟩
      obtain ⟨a,b,_,_,hab,rfl⟩ := hz.2
      change f _ = _
      rw [map_add,map_smul,map_smul,hxy,← add_smul,hab,one_smul]
    · exact insert_subset ⟨hx,left_mem_segment _ _ _⟩ (singleton_subset_iff.mpr
        ⟨hy,right_mem_segment _ _ _⟩)

theorem edge_endpoints (hp : ∀ z ∈ V, Peak V z)
    (he : IsEdge (convexHull ℝ (V : Set E)) S) :
    ∃ x y, (x,y) ∈ darts V ∧ segment ℝ x y = S := by
  obtain ⟨hs,hc,he,hd⟩ := he
  have hrec := recover he hc
  have ht : ((V : Set E) ∩ S).Nontrivial := by
    by_contra h
    have ss := not_not.mp (not_subsingleton_iff.not.mpr h)
    rcases ((V : Set E) ∩ S).eq_empty_or_nonempty with hem | ⟨x,hx⟩
    · rw [hem,convexHull_empty] at hrec
      exact hs.ne_empty hrec.symm
    rw [ss.eq_singleton_of_mem hx,convexHull_singleton] at hrec
    rw [← hrec,direction_affineSpan,vectorSpan_singleton,finrank_bot] at hd
    contradiction
  obtain ⟨x,hx,y,hy,hne⟩ := ht
  have e : (V : Set E) ∩ S = {x,y} := by
      apply Set.Subset.antisymm _ (insert_subset hx (singleton_subset_iff.mpr hy))
      intro z hz
      by_contra hn
      simp only [mem_insert_iff,mem_singleton_iff,not_or] at hn
      have col : Collinear ℝ ({x,y,z} : Set E) :=
        Collinear.subset (insert_subset hx.2 (insert_subset hy.2 (singleton_subset_iff.mpr hz.2)))
          (collinear_iff_finrank_le_one.mpr (by rw [direction_affineSpan] at hd; exact hd.le))
      have ex (t : E) (ht : t ∈ V) := (mem_extremePoints_iff_forall_segment.mp
        (show t ∈ (convexHull ℝ (V : Set E)).extremePoints ℝ by rw [vertices_of_peaks hp]; exact ht)).2
      rcases col.wbtw_or_wbtw_or_wbtw with h|h|h
      · exact (ex y hy.1 _ (he.subset hx.2) _ (he.subset hz.2) h.mem_segment).elim hne hn.2
      · exact (ex z hz.1 _ (he.subset hy.2) _ (he.subset hx.2) h.mem_segment).elim (Ne.symm hn.2) (Ne.symm hn.1)
      · exact (ex x hx.1 _ (he.subset hz.2) _ (he.subset hy.2) h.mem_segment).elim hn.1 hne.symm
  obtain ⟨f,hf,hl⟩ := exposing he hc hx.2
  refine ⟨x,y,mem_darts.mpr ⟨⟨hx.1,hy.1⟩,hne,f,(hf _ hy.2).symm,?_⟩,?_⟩
  · intro z hz hzx hzy
    apply hl z hz
    intro hzS
    have ht : z ∈ (V : Set E) ∩ S := ⟨hz,hzS⟩
    rw [e] at ht
    exact ht.elim hzx hzy
  · rwa [e,convexHull_pair] at hrec

omit [FiniteDimensional ℝ E] in
theorem reverse_dart (h : (x,y) ∈ darts V) : (y,x) ∈ darts V := by
  obtain ⟨⟨hx,hy⟩,hne,f,e,hl⟩ := mem_darts.mp h
  exact mem_darts.mpr ⟨⟨hy,hx⟩,hne.symm,f,e.symm,fun z hz hy hx => (hl z hz hx hy).trans_eq e⟩

/-- Forgetting orientation identifies exactly two darts per actual edge. -/
theorem darts_eq (hp : ∀ z ∈ V, Peak V z) :
    (darts V).card = 2 * edges (convexHull ℝ (V : Set E)) := by
  let g : E × E → Set E := fun p => segment ℝ p.1 p.2
  let T := (darts V).image g
  have ht : (T : Set (Set E)) = {S | IsEdge (convexHull ℝ (V : Set E)) S} := by
    ext S
    change S ∈ (darts V).image g ↔ _
    rw [Finset.mem_image]
    constructor
    · rintro ⟨⟨x,y⟩,h,rfl⟩
      obtain ⟨⟨hx,hy⟩,ha⟩ := mem_darts.mp h
      exact (adj_edge hx hy ha).1
    · intro he
      obtain ⟨x,y,h,e⟩ := edge_endpoints hp he
      exact ⟨(x,y),h,e⟩
  have hn : edges (convexHull ℝ (V : Set E)) = T.card := by
    change Nat.card ↥{S | IsEdge (convexHull ℝ (V : Set E)) S} = T.card
    rw [← ht,Nat.card_eq_fintype_card]
    exact Fintype.card_coe T
  rw [hn, mul_comm, Finset.card_eq_sum_card_fiberwise
    (show MapsTo g ↑(darts V) ↑T from fun _ h => Finset.mem_image_of_mem g h)]
  apply Finset.sum_const_nat
  intro S hs
  obtain ⟨⟨x,y⟩,h,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨⟨hx,hy⟩,ha⟩ := mem_darts.mp h
  apply Finset.card_eq_two.mpr
  refine ⟨(x,y),(y,x),fun he => ha.1 (congrArg Prod.fst he),?_⟩
  ext ⟨u,v⟩
  simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,g]
  constructor
  · rintro ⟨hd,e⟩
    obtain ⟨⟨hu,hv⟩,hb⟩ := mem_darts.mp hd
    apply (Set.pair_eq_pair_iff (x := u) (y := v) (z := x) (w := y)).mp
    rw [← (adj_edge hu hv hb).2,← (adj_edge hx hy ha).2,e]
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨h,rfl⟩
    · exact ⟨reverse_dart h,segment_symm _ _ _⟩

end FewFaces
