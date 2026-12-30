import FewFaces.Basic

/-! At a vertex, a linear objective that can increase somewhere can increase along
an actual edge. This implies that the edge directions span the whole space. -/

noncomputable section
open Finset Module
open scoped Classical
namespace FewFaces

variable {E : Type} [AddCommGroup E] [Module ℝ E] {V : Finset E} {x : E}

/-- Move the exposing functional of `x` towards an improving objective until
another vertex first ties with `x`. All other vertices of the exposed face improve. -/
private theorem first_tie (hx : x ∈ V) {p f : E →ₗ[ℝ] ℝ}
    (hp : ∀ y ∈ V, y ≠ x → p y < p x)
    (hf : ∃ z ∈ V, f x < f z) :
    ∃ g : E →ₗ[ℝ] ℝ, (∀ z ∈ V, g z ≤ g x) ∧
      (∃ y ∈ V, y ≠ x ∧ g y = g x) ∧
      ∀ z ∈ V, z ≠ x → g z = g x → f x < f z := by
  let r (z : E) := (f z - f x) / (p x - p z)
  obtain ⟨y, hy, hmax⟩ := V.exists_max_image r ⟨x,hx⟩
  obtain ⟨w, hw, hwf⟩ := hf
  have hr : 0 < r y :=
    lt_of_lt_of_le (div_pos (sub_pos.mpr hwf)
      (sub_pos.mpr (hp w hw (ne_of_apply_ne f hwf.ne')))) (hmax w hw)
  have hne : y ≠ x := by
    rintro rfl
    simp [r] at hr
  refine ⟨f + r y • p, ?_, ⟨y,hy,hne,?_⟩, ?_⟩
  · intro z hz
    by_cases hz' : z = x
    · exact hz' ▸ le_rfl
    have h := (div_le_iff₀ (sub_pos.mpr (hp z hz hz'))).mp (hmax z hz)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith
  · have h : r y * (p x - p y) = f y - f x :=
      div_mul_cancel₀ _ (sub_pos.mpr (hp y hy hne)).ne'
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith
  · intro z hz hz' h
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
    linarith [mul_pos hr (sub_pos.mpr (hp z hz hz'))]

/-- Break a tie inside a supporting face, preserving the strict inequalities
outside that face by adding a sufficiently large multiple of its support. -/
private theorem refine_tie (hx : x ∈ V) {y : E} (hne : y ≠ x)
    {g k : E →ₗ[ℝ] ℝ} (hg : ∀ z ∈ V, g z ≤ g x) (hgy : g y = g x)
    (hky : k y = k x)
    (hk : ∀ z ∈ V, z ≠ x → z ≠ y → g z = g x → k z < k x) :
    Adj V x y := by
  let q (z : E) := (k z - k x) / (g x - g z)
  obtain ⟨w, _, hmax⟩ := V.exists_max_image q ⟨x,hx⟩
  refine ⟨hne.symm, k + (q w + 1) • g, ?_, ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, hgy, hky]
  · intro z hz hz' hzy
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rcases (hg z hz).eq_or_lt with he | hl
    · rw [he]
      exact add_lt_add_left (hk z hz hz' hzy he) _
    · have h := (div_le_iff₀ (sub_pos.mpr hl)).mp (hmax z hz)
      linarith

/-- An improving step exists along an edge whenever a point of the polytope
has higher objective value. Here the witness to improvement is a vertex. -/
theorem exists_better_nbr (hpeak : ∀ z ∈ V, Peak V z) (hx : x ∈ V)
    {f : E →ₗ[ℝ] ℝ} (hf : ∃ z ∈ V, f x < f z) :
    ∃ y ∈ nbrs V x, f x < f y := by
  obtain ⟨p,hp⟩ := hpeak x hx
  obtain ⟨g,hg,htie,hbetter⟩ := first_tie hx hp hf
  -- Choose the runner-up for p on the tied face.
  let W := V.filter (fun z => z ≠ x ∧ g z = g x)
  obtain ⟨y,hy,hymax⟩ := W.exists_max_image p (filter_nonempty_iff.mpr htie)
  obtain ⟨hyV,hyx,hgy⟩ := mem_filter.mp hy
  obtain ⟨q,hq⟩ := hpeak y hyV
  let t := (q y - q x) / (p x - p y)
  have ht : 0 < t :=
    div_pos (sub_pos.mpr (hq x hx hyx.symm)) (sub_pos.mpr (hp y hyV hyx))
  have he : t * (p x - p y) = q y - q x :=
    div_mul_cancel₀ _ (sub_pos.mpr (hp y hyV hyx)).ne'
  refine ⟨y, mem_nbrs.mpr ⟨hyV, ?_⟩, hbetter y hyV hyx hgy⟩
  apply refine_tie hx hyx hg hgy (k := q + t • p)
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith
  · intro z hz hzx hzy heq
    have hz' : z ∈ W := mem_filter.mpr ⟨hz,hzx,heq⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith [hq z hz hzy, mul_le_mul_of_nonneg_left (hymax z hz') ht.le]

/-- The directions towards neighbors span the space. A functional annihilating
them and its negative both attain their maximum at `x`, hence are constant
on the vertices. Symmetry forces this constant to vanish. -/
theorem span_nbrs (hfull : Submodule.span ℝ (V : Set E) = ⊤)
    (hsym : ∀ z ∈ V, -z ∈ V) (hpeak : ∀ z ∈ V, Peak V z) (hx : x ∈ V) :
    Submodule.span ℝ (Set.range fun y : ↥(nbrs V x) => (y : E) - x) = ⊤ := by
  by_contra hn
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  have cf (y : E) (hy : y ∈ nbrs V x) : f y = f x := by
    have h : y - x ∈ LinearMap.ker f :=
      hker (Submodule.subset_span (Set.mem_range.mpr ⟨⟨y,hy⟩,rfl⟩))
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h
    exact h
  have const (y : E) (hy : y ∈ V) : f y = f x := by
    rcases lt_trichotomy (f y) (f x) with hl | he | hg
    · obtain ⟨z,hz,hz'⟩ := exists_better_nbr hpeak hx (f := -f)
        ⟨y,hy,by simpa only [LinearMap.neg_apply] using neg_lt_neg hl⟩
      simp [cf z hz] at hz'
    · exact he
    · obtain ⟨z,hz,hz'⟩ := exists_better_nbr hpeak hx (f := f) ⟨y,hy,hg⟩
      exact (hz'.ne (cf z hz).symm).elim
  have hzero := const (-x) (hsym x hx)
  rw [map_neg] at hzero
  apply hf
  rw [← LinearMap.ker_eq_top, eq_top_iff, ← hfull, Submodule.span_le]
  intro z hz
  exact LinearMap.mem_ker.mpr ((const z hz).trans (eq_zero_of_neg_eq hzero))

/-- Every vertex has at least `d` neighbors. -/
theorem degree_le (hfull : Submodule.span ℝ (V : Set E) = ⊤)
    (hsym : ∀ z ∈ V, -z ∈ V) (hpeak : ∀ z ∈ V, Peak V z) (hx : x ∈ V) :
    Module.finrank ℝ E ≤ (nbrs V x).card := by
  have h := finrank_range_le_card (R := ℝ) fun y : ↥(nbrs V x) => (y : E) - x
  rw [Set.finrank, span_nbrs hfull hsym hpeak hx, finrank_top, Fintype.card_coe] at h
  exact h

end FewFaces
