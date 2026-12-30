import FewFaces.Basic

/-!
# One more pair of vertices than the dimension

The representatives of the antipodal pairs satisfy a single linear relation.
Flip representatives to make its coefficients nonnegative. A proposed
list of values for a supporting form then has just one equation to meet.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace FewFaces.Circuit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d : ℕ} {V : Finset E} {v : Fin (d+1) → E} {a : Fin (d+1) → ℝ}

structure Labels (V : Finset E) (v : Fin (d+1) → E) : Prop where
  full : Submodule.span ℝ (Set.range v) = ⊤
  inj : Function.Injective v
  opp : ∀ i j, v i ≠ -v j
  verts : ∀ x, x ∈ V ↔ ∃ i, x = v i ∨ x = -v i

theorem ker_dim (h : Labels V v) (hdim : finrank ℝ E = d) :
    finrank ℝ (Fintype.linearCombination ℝ v).ker = 1 := by
  have he := (Fintype.linearCombination ℝ v).finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination, h.full, finrank_top, hdim, finrank_pi,
    Fintype.card_fin] at he
  omega

theorem orient (h : Labels V v) (hdim : finrank ℝ E = d) :
    ∃ (w : Fin (d+1) → E) (b : Fin (d+1) → ℝ), Labels V w ∧
      (∀ i, 0 ≤ b i) ∧ 0 < ∑ i, b i ∧ ∑ i, b i • w i = 0 := by
  obtain ⟨c, hc, -⟩ := finrank_eq_one_iff'.mp (ker_dim h hdim)
  let w := fun i => if 0 ≤ c.val i then v i else -v i
  have hw (i) : w i = v i ∨ w i = -v i := by unfold w; split <;> simp
  refine ⟨w, fun i => |c.val i|, ⟨?_, ?_, ?_, ?_⟩, fun _ => abs_nonneg _, ?_, ?_⟩
  · apply top_unique
    rw [← h.full, Submodule.span_le]
    rintro x ⟨i, rfl⟩
    have hi : w i ∈ Submodule.span ℝ (Set.range w) := Submodule.subset_span ⟨i,rfl⟩
    rcases hw i with eq | eq
    · rwa [eq] at hi
    · rw [eq] at hi
      exact neg_mem_iff.mp hi
  · intro i j hij
    rcases hw i with hi|hi <;> rcases hw j with hj|hj <;> rw [hi, hj] at hij
    · exact h.inj hij
    · exact (h.opp i j hij).elim
    · exact (h.opp j i hij.symm).elim
    · exact h.inj (neg_injective hij)
  · intro i j hij
    rcases hw i with hi|hi <;> rcases hw j with hj|hj <;> rw [hi, hj] at hij
    · exact h.opp i j hij
    · rw [neg_neg] at hij
      have hij' := h.inj hij
      subst j
      exact h.opp i i (hi.symm.trans hj)
    · have hij' := h.inj (neg_injective hij)
      subst j
      exact h.opp i i (hj.symm.trans hi)
    · exact h.opp i j (neg_injective hij)
  · intro x
    rw [h.verts]
    apply exists_congr
    intro i
    rcases hw i with e|e
    · rw [e]
    · rw [e, neg_neg, or_comm]
  · have hne : c.val ≠ 0 := fun hc0 => hc (Subtype.ext hc0)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact sum_pos' (fun _ _ => abs_nonneg _) ⟨i, mem_univ _, abs_pos.mpr hi⟩
  · have he : ∑ i, c.val i • v i = 0 := LinearMap.mem_ker.mp c.property
    refine Eq.trans (sum_congr rfl ?_) he
    intro i _
    dsimp only [w]
    split
    · next hi => rw [abs_of_nonneg hi]
    · next hi => rw [abs_of_neg (not_le.mp hi), neg_smul, smul_neg, neg_neg]

theorem prescribe (h : Labels V v) (hdim : finrank ℝ E = d)
    (hS : 0 < ∑ i, a i) (hrel : ∑ i, a i • v i = 0) (y : Fin (d+1) → ℝ)
    (hy : ∑ i, a i * y i = 0) :
    ∃ f : E →ₗ[ℝ] ℝ, ∀ i, f (v i) = y i := by
  let L := Fintype.linearCombination ℝ v
  let M := Fintype.linearCombination ℝ y
  have hL : Function.Surjective L := LinearMap.range_eq_top.mp
    ((Fintype.range_linearCombination ℝ v).trans h.full)
  let r : L.ker := ⟨a, LinearMap.mem_ker.mpr hrel⟩
  have hr : r ≠ 0 := by
    intro he
    have he' : a = 0 := congrArg Subtype.val he
    simp [he'] at hS
  have hk : L.ker ≤ M.ker := by
    intro z hz
    obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' r hr).mp
      (ker_dim h hdim) ⟨z,hz⟩
    have he : t • a = z := congrArg Subtype.val ht
    rw [← he]
    exact Submodule.smul_mem _ t (LinearMap.mem_ker.mpr hy)
  refine ⟨LinearMap.liftOfSurjective hL ⟨M,hk⟩, fun i => ?_⟩
  have e := LinearMap.equivOfSurjective_apply hL hk (m := Pi.single i (1:ℝ))
  simpa [L, M] using e

theorem half (h : Labels V v) (hp : ∀ x ∈ V, Peak V x)
    (ha : ∀ i, 0 ≤ a i) (hS : 0 < ∑ i, a i) (hrel : ∑ i, a i • v i = 0)
    (i : Fin (d+1)) : 2 * a i < ∑ j, a j := by
  obtain ⟨f,hf⟩ := hp (v i) ((h.verts _).mpr ⟨i,.inl rfl⟩)
  have hlow (j) : 0 < f (v i) + f (v j) := by
    have hn := hf (-v j) ((h.verts _).mpr ⟨j,.inr rfl⟩) (Ne.symm (h.opp i j))
    rw [map_neg] at hn
    linarith
  have hfpos : 0 < f (v i) := by linarith [hlow i]
  have he : ∑ j, a j * f (v j) = 0 := by
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg f hrel
  have hex : ∃ j, j ≠ i ∧ 0 < a j := by
    by_contra hn
    have hz (j) (hji : j ≠ i) : a j = 0 :=
      le_antisymm (not_lt.mp (fun e => hn ⟨j,hji,e⟩)) (ha j)
    rw [sum_eq_single i (fun j _ ne => by rw [hz j ne, zero_mul]) (by simp)] at he
    rw [sum_eq_single i (fun j _ ne => hz j ne) (by simp)] at hS
    exact (mul_pos hS hfpos).ne' he
  have hlt : (∑ j, if j = i then 2 * a i * f (v i) else 0) <
      ∑ j, (a j * f (v i) + a j * f (v j)) := by
    refine sum_lt_sum ?_ ?_
    · intro j _
      split
      · next hj => rw [hj]; linarith
      · rw [← mul_add]
        exact mul_nonneg (ha j) (hlow j).le
    · obtain ⟨j,hji,hj⟩ := hex
      refine ⟨j,mem_univ _,?_⟩
      rw [ite_eq_right hji, ← mul_add]
      exact mul_pos hj (hlow j)
  rw [sum_ite_eq', ite_eq_left (mem_univ i), sum_add_distrib, ← sum_mul, he, add_zero] at hlt
  exact lt_of_mul_lt_mul_right hlt hfpos.le

/-- Prescribe 1 at the first representative, `s` at the second and a
constant strictly between -1 and 1 at every remaining representative. -/
theorem pair_form (h : Labels V v) (hdim : finrank ℝ E = d)
    (hS : 0 < ∑ i, a i) (hrel : ∑ i, a i • v i = 0)
    {i j : Fin (d+1)} (hij : i ≠ j) (s : ℝ)
    (hsmall : |a i + a j * s| < (∑ k, a k) - a i - a j) :
    ∃ f : E →ₗ[ℝ] ℝ, f (v i) = 1 ∧ f (v j) = s ∧
      ∀ k, k ≠ i → k ≠ j → |f (v k)| < 1 := by
  let r := (∑ k, a k) - a i - a j
  have hr : 0 < r := lt_of_le_of_lt (abs_nonneg _) hsmall
  let c := -(a i + a j * s) / r
  have hc : |c| < 1 := by
    unfold c
    rw [abs_div, abs_neg, abs_of_pos hr, div_lt_iff₀ hr, one_mul]
    exact hsmall
  let y := fun k => c + (if k = i then 1 - c else 0) + (if k = j then s - c else 0)
  have hy : ∑ k, a k * y k = 0 := by
    simp only [y, mul_add, mul_ite, mul_zero, sum_add_distrib, Fintype.sum_ite_eq', ← sum_mul]
    have he : c * r = -(a i + a j * s) := div_mul_cancel₀ _ hr.ne'
    dsimp only [r] at he
    linarith
  obtain ⟨f,hf⟩ := prescribe h hdim hS hrel y hy
  refine ⟨f, ?_, ?_, ?_⟩
  · simp [hf, y, hij]
  · simp [hf, y, hij.symm]
  · intro k hki hkj
    simpa [hf, y, hki, hkj] using hc

theorem mixed (h : Labels V v) (hdim : finrank ℝ E = d)
    (hS : 0 < ∑ i, a i) (hrel : ∑ i, a i • v i = 0)
    (hlt : ∀ i, 2 * a i < ∑ j, a j)
    {i j : Fin (d+1)} (hij : i ≠ j) : Adj V (v i) (-v j) := by
  obtain ⟨f,hfi,hfj,hrest⟩ := pair_form h hdim hS hrel hij (-1)
    (abs_lt.mpr (by constructor <;> linarith [hlt i,hlt j]))
  refine ⟨h.opp i j, f, by rw [hfi, map_neg, hfj, neg_neg], ?_⟩
  intro z hz hzi hzj
  rw [hfi]
  obtain ⟨k,rfl|rfl⟩ := (h.verts _).mp hz
  · by_cases he : k = j
    · rw [he,hfj]; norm_num
    exact (abs_lt.mp (hrest k (fun e => hzi (congrArg v e)) he)).2
  · rw [map_neg]
    by_cases he : k = i
    · rw [he,hfi]; norm_num
    have hkj : k ≠ j := fun e => hzj (congrArg Neg.neg (congrArg v e))
    linarith [(abs_lt.mp (hrest k he hkj)).1]

theorem same (h : Labels V v) (hdim : finrank ℝ E = d)
    (hS : 0 < ∑ i, a i) (hrel : ∑ i, a i • v i = 0)
    {i j : Fin (d+1)} (hij : i ≠ j)
    (hgood : 2 * (a i + a j) < ∑ k, a k) : Adj V (v i) (v j) := by
  obtain ⟨f,hfi,hfj,hrest⟩ := pair_form h hdim hS hrel hij 1
    (abs_lt.mpr (by constructor <;> linarith))
  refine ⟨h.inj.ne hij, f, hfi.trans hfj.symm, ?_⟩
  intro z hz hzi hzj
  rw [hfi]
  obtain ⟨k,rfl|rfl⟩ := (h.verts _).mp hz
  · exact (abs_lt.mp (hrest k (fun e => hzi (congrArg v e)) (fun e => hzj (congrArg v e)))).2
  · rw [map_neg]
    by_cases hi : k = i
    · rw [hi,hfi]; norm_num
    by_cases hj : k = j
    · rw [hj,hfj]; norm_num
    linarith [(abs_lt.mp (hrest k hi hj)).1]

end FewFaces.Circuit
