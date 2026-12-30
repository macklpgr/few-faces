import FewFaces.Degree

/-!
# Lifting an edge through a linear projection

Start over either prescribed endpoint. A small perturbation of a supporting
form in the direction of the other endpoint improves only within the preimage
of the edge. The improving neighbor gives an oriented, nonconstant lift.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace FewFaces

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {V : Finset E} {W : Finset F}

/-- Both a linear upper bound and the convex constraint on the points of
equality pass from the generators to their convex hull. -/
theorem support_hull {f : F →ₗ[ℝ] ℝ} {c : ℝ} {S : Set F} (hc : Convex ℝ S)
    (h : ∀ z ∈ W, f z ≤ c ∧ (f z = c → z ∈ S)) {z : F}
    (hz : z ∈ convexHull ℝ (W : Set F)) : f z ≤ c ∧ (f z = c → z ∈ S) := by
  let T := {v : F | f v ≤ c ∧ (f v = c → v ∈ S)}
  have hT : Convex ℝ T := by
    apply convex_iff_openSegment_subset.mpr
    rintro x hx y hy _ ⟨a,b,ha,hb,hab,rfl⟩
    have hu := mul_le_mul_of_nonneg_left hx.1 ha.le
    have hv := mul_le_mul_of_nonneg_left hy.1 hb.le
    have he : a * c + b * c = c := by rw [← add_mul,hab,one_mul]
    change f _ ≤ c ∧ (f _ = c → _)
    simp only [map_add,map_smul,smul_eq_mul]
    refine ⟨by linarith, fun eq => hc (hx.2 ?_) (hy.2 ?_) ha.le hb.le hab⟩
    · exact (mul_left_cancel₀ ha.ne' (show a * f x = a * c by linarith))
    · exact (mul_left_cancel₀ hb.ne' (show b * f y = b * c by linarith))
  exact convexHull_min (s := (W : Set F)) (fun x hx => h x hx) hT hz

/-- A directed edge of the image lifts to a directed edge starting over its
first endpoint and advancing strictly along the image segment. -/
theorem lift_dart (hp : ∀ x ∈ V, Peak V x) (q : E →ₗ[ℝ] F)
    (hin : ∀ x ∈ V, q x ∈ convexHull ℝ (W : Set F))
    (hout : ∀ z ∈ W, ∃ x ∈ V, q x = z) {a b : F} (hab : (a,b) ∈ darts W) :
    ∃ x y, (x,y) ∈ darts V ∧ q x = a ∧ q y ∈ segment ℝ a b ∧ q x ≠ q y := by
  obtain ⟨⟨ha,hb⟩,hne,g,he,hg⟩ := mem_darts.mp hab
  obtain ⟨x,hx,hxa⟩ := hout a ha
  obtain ⟨w,hw,hwb⟩ := hout b hb
  have hs (z) (hz : z ∈ V) : g (q z) ≤ g a ∧ (g (q z) = g a → q z ∈ segment ℝ a b) := by
    refine support_hull (convex_segment a b) ?_ (hin z hz)
    intro v hv
    by_cases hva : v = a
    · subst v
      exact ⟨le_rfl, fun _ => left_mem_segment ℝ _ _⟩
    by_cases hvb : v = b
    · subst v
      exact ⟨he.symm.le, fun _ => right_mem_segment ℝ _ _⟩
    have lt := hg v hv hva hvb
    exact ⟨lt.le, fun h => (lt.ne h).elim⟩
  obtain ⟨k,hk⟩ := Module.Projective.exists_dual_eq_one ℝ (sub_ne_zero.mpr hne.symm)
  rw [map_sub] at hk
  let r (z : E) := (k (q z) - k a) / (g a - g (q z))
  obtain ⟨u,_,hmax⟩ := V.exists_max_image r ⟨x,hx⟩
  let f := (k + (r u + 1) • g).comp q
  have hf : f x < f w := by
    simp only [f,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,
      hxa,hwb,he,smul_eq_mul]
    linarith
  obtain ⟨y,hy,hbetter⟩ := exists_better_nbr hp hx (f := f) ⟨w,hw,hf⟩
  obtain ⟨hyV,hadj⟩ := mem_nbrs.mp hy
  refine ⟨x,y,mem_darts.mpr ⟨⟨hx,hyV⟩,hadj⟩,hxa,(hs y hyV).2 ?_,?_⟩
  · rcases (hs y hyV).1.eq_or_lt with hy' | hy'
    · exact hy'
    have h := (div_le_iff₀ (sub_pos.mpr hy')).mp (hmax y hyV)
    simp only [f,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,
      hxa,smul_eq_mul] at hbetter
    linarith
  · intro heq
    exact hbetter.ne (congrArg (k + (r u + 1) • g) heq)

/-- No three distinct exposed vertices of a finite configuration lie on
one line. -/
private theorem third_off_line (hp : ∀ x ∈ V, Peak V x)
    {x y z : E} (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V)
    (hne : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    z - y ∉ Submodule.span ℝ {x-y} := by
  intro hm
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hm
  have eq (f : E →ₗ[ℝ] ℝ) : t * (f x - f y) = f z - f y := by
    simpa only [map_smul,map_sub,smul_eq_mul] using congrArg f ht
  obtain ⟨f,hf⟩ := hp x hx
  obtain ⟨g,hg⟩ := hp y hy
  obtain ⟨k,hk⟩ := hp z hz
  have hup : t < 1 := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (hf y hy hne.symm)).le
    rw [eq,one_mul]
    exact sub_lt_sub_right (hf z hz hzx) _
  have hlo : 0 < t := by
    by_contra! hn
    have h := mul_nonneg_of_nonpos_of_nonpos hn (sub_nonpos.mpr (hg x hx hne).le)
    rw [eq] at h
    exact (hg z hz hzy).not_ge (sub_nonneg.mp h)
  have a := mul_pos hlo (sub_pos.mpr (hk x hx hzx.symm))
  have b := mul_pos (sub_pos.mpr hup) (sub_pos.mpr (hk y hy hzy.symm))
  linarith [eq k]

/-- Collapsing a nonedge along its own direction hides its two endpoints
from the vertex set of the image. Otherwise a peak of the image would
expose precisely this pair in the original configuration. -/
theorem nonedge_hidden (hp : ∀ x ∈ V, Peak V x) (q : E →ₗ[ℝ] F)
    (hin : ∀ x ∈ V, q x ∈ convexHull ℝ (W : Set F))
    (hpW : ∀ z ∈ W, Peak W z) {x y : E} (hx : x ∈ V) (hy : y ∈ V)
    (hne : x ≠ y) (hker : q.ker = Submodule.span ℝ {x-y})
    (hnot : (x,y) ∉ darts V) : q x ∉ W := by
  intro hqx
  obtain ⟨f,hf⟩ := hpW _ hqx
  have he : q x = q y := by
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hker]
    exact Submodule.mem_span_singleton_self _
  apply hnot
  refine mem_darts.mpr ⟨⟨hx,hy⟩,hne,f.comp q,congrArg f he,?_⟩
  intro z hz hzx hzy
  have hc : f (q z) ≤ f (q x) ∧ (f (q z) = f (q x) → q z ∈ ({q x} : Set F)) := by
    refine support_hull (convex_singleton _) ?_ (hin z hz)
    intro v hv
    by_cases hvx : v = q x
    · subst v
      exact ⟨le_rfl,fun _ => rfl⟩
    have lt := hf v hv hvx
    exact ⟨lt.le,fun h => (lt.ne h).elim⟩
  refine hc.1.lt_of_ne fun h => third_off_line hp hx hy hz hne hzx hzy ?_
  rw [← hker, LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact (show q z = q x from hc.2 h).trans he

end FewFaces
