import FewFaces.CircuitCount
import FewFaces.CircuitCube

/-!
# The edge minimum among polytopes with d + 1 vertex pairs

We count both orientations of each exposed edge. The same-sign and
opposite-sign constructions give disjoint families of directed edges,
including their antipodes. The exceptional configuration is a linear
image of the three-dimensional cube.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace FewFaces
namespace Circuit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d : ℕ} {V : Finset E} {v : Fin (d+1) → E} {a : Fin (d+1) → ℝ}

private theorem antipode (h : Labels V v) {x y : E} (hadj : Adj V x y) :
    Adj V (-x) (-y) := by
  obtain ⟨hne,f,he,hf⟩ := hadj
  refine ⟨neg_injective.ne hne, -f, by simp [he], ?_⟩
  intro z hz hx hy
  have hn : -z ∈ V := by
    obtain ⟨i,rfl|rfl⟩ := (h.verts _).mp hz
    · exact (h.verts _).mpr ⟨i,.inr rfl⟩
    · rw [neg_neg]
      exact (h.verts _).mpr ⟨i,.inl rfl⟩
  simpa using hf (-z) hn (fun e => hx (neg_eq_iff_eq_neg.mp e))
    (fun e => hy (neg_eq_iff_eq_neg.mp e))

private def encode {ι : Type} (w : ι → E) :
    Bool × ((ι × ι) ⊕ (ι × ι)) → E × E
  | (false, .inl (i,j)) => (w i,-w j)
  | (true, .inl (i,j)) => (-w i,w j)
  | (false, .inr (i,j)) => (w i,w j)
  | (true, .inr (i,j)) => (-w i,-w j)

private theorem encode_injective (h : Labels V v) : Function.Injective (encode v) := by
  have hopp (i j) : -v i ≠ v j := (h.opp j i).symm
  rintro ⟨b,⟨i,j⟩|⟨i,j⟩⟩ ⟨c,⟨k,l⟩|⟨k,l⟩⟩ <;> cases b <;> cases c <;>
    simp [encode, h.inj.eq_iff, h.opp, hopp]

theorem darts_lower (h : Labels V v) (hdim : finrank ℝ E = d)
    (hS : 0 < ∑ i, a i) (hrel : ∑ i, a i • v i = 0)
    (hlt : ∀ i, 2 * a i < ∑ j, a j) :
    2*((pairs d).card + (good a).card) ≤ (darts V).card := by
  let D := (univ : Finset Bool) ×ˢ (pairs d).disjSum (good a)
  have hD : D.card = 2*((pairs d).card + (good a).card) := by
    simp [D]
  have hv (i) : v i ∈ V := (h.verts _).mpr ⟨i,.inl rfl⟩
  have hn (i) : -v i ∈ V := (h.verts _).mpr ⟨i,.inr rfl⟩
  rw [← hD]
  refine card_le_card_of_injOn (encode v) ?_ (encode_injective h).injOn
  rintro ⟨b,p⟩ hbp
  obtain ⟨⟨i,j⟩,hp,rfl⟩ | ⟨⟨i,j⟩,hp,rfl⟩ :=
    mem_disjSum.mp (mem_product.mp hbp).2
  · have e := mixed h hdim hS hrel hlt (mem_offDiag.mp hp).2.2
    cases b
    · exact mem_darts.mpr ⟨⟨hv i,hn j⟩,e⟩
    · exact mem_darts.mpr ⟨⟨hn i,hv j⟩,by simpa using antipode h e⟩
  · have e := same h hdim hS hrel (mem_offDiag.mp (mem_filter.mp hp).1).2.2
      (mem_filter.mp hp).2
    cases b
    · exact mem_darts.mpr ⟨⟨hv i,hv j⟩,e⟩
    · exact mem_darts.mpr ⟨⟨hn i,hn j⟩,antipode h e⟩

end Circuit

open Circuit

theorem circuit_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hd : 3 ≤ d) (hdim : finrank ℝ E = d)
    (v : Fin (d+1) → E) (hfull : Submodule.span ℝ (Set.range v) = ⊤)
    (hinj : Function.Injective v) (hopp : ∀ i j, v i ≠ -v j)
    {V : Finset E} (hV : ∀ x, x ∈ V ↔ ∃ i, x = v i ∨ x = -v i)
    (hp : ∀ x ∈ V, Peak V x) :
    4*d*(d-1) < (darts V).card ∨
      (d = 3 ∧ ∃ b : Basis (Fin 3) ℝ E, ∀ x, x ∈ V ↔ ∃ c : Fin 3 → ℝ,
        (∀ i, c i = 1 ∨ c i = -1) ∧ x = ∑ i, c i • b i) := by
  obtain ⟨w,a,h,ha,hS,hrel⟩ := orient (show Labels V v from ⟨hfull,hinj,hopp,hV⟩) hdim
  have hlt := half h hp ha hS hrel
  rcases few_missing hd ha hS hlt with hmany | ⟨rfl,t,ht,he⟩
  · exact .inl (hmany.trans_le (darts_lower h hdim hS hrel hlt))
  · simp_rw [he] at hrel
    rw [← Finset.smul_sum, smul_eq_zero] at hrel
    exact .inr ⟨rfl, cube h hdim (hrel.resolve_left ht.ne')⟩

end FewFaces
