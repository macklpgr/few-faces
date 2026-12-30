import FewFaces.Minimum

/-!
# The Ammann–Löh edge conjecture, with equality cases

The ambient space is any d-dimensional real normed space. A choice of basis
specifies an invertible linear map from coordinate space. The generators
in the finite hull hypothesis need not be vertices.
-/
noncomputable section
open scoped Classical
open Module Set
namespace FewFaces

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Set E} {d : ℕ}

/-- The convex hull of a basis and its negatives. -/
def IsCross (P : Set E) (d : ℕ) : Prop :=
  ∃ b : Basis (Fin d) ℝ E, P = convexHull ℝ {x | ∃ i, x = b i ∨ x = -b i}

/-- The convex hull of all eight sign sums of a basis. -/
def IsCube (P : Set E) : Prop :=
  ∃ b : Basis (Fin 3) ℝ E, P = convexHull ℝ {x | ∃ c : Fin 3 → ℝ,
    (∀ i, c i = 1 ∨ c i = -1) ∧ x = ∑ i, c i • b i}

theorem model_edges (hd : 2 ≤ d) (h : IsCross P d ∨ (d = 3 ∧ IsCube P)) :
    edges P = 2*d*(d-1) := by
  have aux (V : Finset E) (he : P = convexHull ℝ (V : Set E))
      (hp : ∀ z ∈ V, Peak V z) (hm : Model V d) : edges P = 2*d*(d-1) := by
    rw [he]
    have h := darts_eq hp
    rw [model_count hd hm,show 4*d*(d-1) = 2*(2*d*(d-1)) by ring] at h
    omega
  rcases h with ⟨b,he⟩ | ⟨rfl,b,he⟩
  · have fin : {x | ∃ i, x = b i ∨ x = -b i}.Finite := by
      apply ((finite_range b).union (finite_range fun i => -b i)).subset
      rintro x ⟨i,rfl|rfl⟩
      · exact .inl ⟨i,rfl⟩
      · exact .inr ⟨i,rfl⟩
    have v (x) : x ∈ fin.toFinset ↔ ∃ i, x = b i ∨ x = -b i := fin.mem_toFinset
    exact aux fin.toFinset (by rwa [fin.coe_toFinset]) (cross_peak b v) (.inl ⟨b,v⟩)
  · have fin : {x | ∃ c : Fin 3 → ℝ, (∀ i, c i = 1 ∨ c i = -1) ∧
        x = ∑ i, c i • b i}.Finite := by
      apply (finite_range fun s : Fin 3 → Bool =>
        ∑ i, (if s i then (1 : ℝ) else -1) • b i).subset
      rintro x ⟨c,hc,rfl⟩
      refine ⟨fun i => decide (c i = 1),Finset.sum_congr rfl fun i _ => ?_⟩
      rcases hc i with h|h <;> norm_num [h]
    have v (x) : x ∈ fin.toFinset ↔ ∃ c : Fin 3 → ℝ, (∀ i, c i = 1 ∨ c i = -1) ∧
        x = ∑ i, c i • b i := fin.mem_toFinset
    exact aux fin.toFinset (by rwa [fin.coe_toFinset]) (cube_peak b v) (.inr ⟨rfl,b,v⟩)

/-- Theorem 1. Both the minimum number of one-dimensional faces and the
classification of all minimizers, up to invertible linear maps. -/
theorem ammann_loh (hd : 2 ≤ d) (dim : finrank ℝ E = d)
    (poly : ∃ S : Finset E, P = convexHull ℝ (S : Set E))
    (full : finrank ℝ (affineSpan ℝ P).direction = d)
    (sym : ∀ x ∈ P, -x ∈ P) :
    2*d*(d-1) ≤ edges P ∧
    (edges P = 2*d*(d-1) ↔ IsCross P d ∨ (d = 3 ∧ IsCube P)) := by
  obtain ⟨S,rfl⟩ := poly
  obtain ⟨V,hV,he,hp⟩ := hull_vertices S
  have hs : ∀ x ∈ V, -x ∈ V := fun x hx => hV.symm.subset (extreme_neg sym x (hV.subset hx))
  rw [affineSpan_convexHull] at full
  have hf := span_vertices he (full_span (full.trans dim.symm))
  have hc := darts_eq hp
  rw [he] at hc
  have classify (hle : edges (convexHull ℝ (S : Set E)) ≤ 2*d*(d-1)) :
      IsCross (convexHull ℝ (S : Set E)) d ∨
      (d = 3 ∧ IsCube (convexHull ℝ (S : Set E))) := by
    have bound : (darts V).card ≤ 4*d*(d-1) := by
      rw [hc,show 4*d*(d-1) = 2*(2*d*(d-1)) by ring]
      exact Nat.mul_le_mul_left _ hle
    rcases small_model hd dim hf hs hp bound with ⟨b,hb⟩|⟨h3,b,hb⟩
    · exact .inl ⟨b,he.symm.trans (congrArg (convexHull ℝ) (Set.ext hb))⟩
    · exact .inr ⟨h3,b,he.symm.trans (congrArg (convexHull ℝ) (Set.ext hb))⟩
  refine ⟨?_,fun h => classify h.le,model_edges hd⟩
  by_contra! hlt
  exact hlt.ne (model_edges hd (classify hlt.le))

end FewFaces
