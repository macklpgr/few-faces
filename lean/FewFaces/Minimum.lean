import FewFaces.Reduction
import FewFaces.Projection
import FewFaces.Labels
import FewFaces.Circuit
import FewFaces.Models

/-!
# The minimum by projection along a nonedge

Work with oriented edges. A missing pair and its negatives contribute at
least 8d − 8 more darts than the quotient has. In case of equality each
endpoint has degree d and is adjacent to the opposite of the other endpoint.
This leaves at most d+1 pairs of vertices.
-/

noncomputable section
open scoped Classical
open Finset Module
namespace FewFaces

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Finset E} {d : ℕ}

def Model (V : Finset E) (d : ℕ) : Prop :=
  (∃ b : Basis (Fin d) ℝ E, ∀ x, x ∈ V ↔ ∃ i, x = b i ∨ x = -b i) ∨
  (d = 3 ∧ ∃ b : Basis (Fin 3) ℝ E, ∀ x, x ∈ V ↔ ∃ c : Fin 3 → ℝ,
    (∀ i, c i = 1 ∨ c i = -1) ∧ x = ∑ i, c i • b i)

omit [FiniteDimensional ℝ E] in
theorem model_count (hd : 2 ≤ d) (h : Model V d) :
    (darts V).card = 4*d*(d-1) := by
  rcases h with ⟨b,hb⟩|⟨rfl,b,hb⟩
  · exact cross_darts hd b hb
  · exact cube_darts b hb

omit [FiniteDimensional ℝ E] in
private theorem uniform_bound {k : ℕ} (h : ∀ x ∈ V, k ≤ (nbrs V x).card) :
    V.card * k ≤ (darts V).card := by
  rw [degree_sum]
  simpa using (sum_le_sum h)

private theorem step_arithmetic (hd : 3 ≤ d) {n m a b i : ℕ}
    (hn : d ≤ n) (hm : d ≤ m) (ha : a ≤ 4*d*(d-1))
    (hb : 4*(d-1)*(d-1-1) ≤ b) (hc : b + 4*(n+m) ≤ a + 4 + i)
    (hi : i ≤ 4) : n = d ∧ i = 4 := by
  have h : 4*d*(d-1) = 4*(d-1)*(d-1-1) + 8*(d-1) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ d by omega)
    rw [hk,show 2+k-1=k+1 by omega,show k+1-1=k by omega]
    ring
  omega

/-- Any vertex set at or below the proposed minimum is one of the two models. -/
theorem small_model (hd : 2 ≤ d) (hdim : finrank ℝ E = d)
    (hf : Submodule.span ℝ (V : Set E) = ⊤)
    (hs : ∀ z ∈ V, -z ∈ V) (hp : ∀ z ∈ V, Peak V z)
    (hle : (darts V).card ≤ 4*d*(d-1)) : Model V d := by
  induction d using Nat.strong_induction_on generalizing E with
  | ind d ih =>
    have hd' : 2 ≤ finrank ℝ E := hdim.symm ▸ hd
    have hn := no_origin hf hs hp hd'
    have deg (x : E) (hx : x ∈ V) : d ≤ (nbrs V x).card :=
      hdim ▸ degree_le hf hs hp hx
    obtain ⟨p,hcard,hr,v,hv,hinj,hopp,hV⟩ := labels hf hs hn
    rw [hdim] at hr
    by_cases he : p = d
    · subst p
      obtain ⟨b,hb⟩ := labels_basis v hv hdim
      exact .inl ⟨b,by simpa only [hb] using hV⟩
    have h3 : 3 ≤ d := by
      by_contra! h
      have e : d = 2 := by omega
      rw [e] at deg hle hr he
      have hl := uniform_bound deg
      omega
    by_cases hc : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → x ≠ -y → Adj V x y
    · have low : V.card * (2*d) ≤ (darts V).card := uniform_bound fun x hx => by
        have := complete_size hs hn hc hx
        omega
      have h1 : 4*d*(d-1) < (2*d)*(2*d) := by
        rw [show 2*d*(2*d) = 4*d*d by ring]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      exact (h1.not_ge ((Nat.mul_le_mul_right (2*d) (show 2*d ≤ V.card by omega)).trans
        (low.trans hle))).elim
    have missing (x : E) (hx : x ∈ V) (y : E) (hy : y ∈ V) (hne : x ≠ y)
        (ho : x ≠ -y) (hmiss : ¬ Adj V x y) :
        (nbrs V x).card = d ∧ Adj V x (-y) := by
      let N := Submodule.span ℝ ({x-y} : Set E)
      let _ : IsClosed (N : Set E) := N.isClosed_of_finiteDimensional
      have hq : finrank ℝ (E ⧸ N) = d-1 := by
        have hN : finrank ℝ N = 1 := finrank_span_singleton (sub_ne_zero.mpr hne)
        have e := N.finrank_quotient_add_finrank
        rw [hN,hdim] at e
        omega
      obtain ⟨W,hw,hsw,hpw,hin,hout⟩ := quotient_vertices hf hs N
      have lower : 4*(d-1)*(d-1-1) ≤ (darts W).card := by
        by_contra! hl
        have hm := ih (d-1) (by omega) (by omega) hq hw hsw hpw hl.le
        exact hl.ne (model_count (by omega) hm)
      have hcount := projection_count hp hs hn (no_antipodes hf hs hp hd') N.mkQ
        hin hout hpw hx hy hne ho N.ker_mkQ hmiss
      have hl := step_arithmetic h3 (deg x hx) (deg y hy) hle lower hcount
        (by split <;> omega)
      exact ⟨hl.1,by by_contra h; simp [h] at hl⟩
    have ha : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → x ≠ -y → Adj V x y ∨ Adj V x (-y) :=
      fun x hx y hy hne ho => or_iff_not_imp_left.mpr fun hm => (missing x hx y hy hne ho hm).2
    push Not at hc
    obtain ⟨x,hx,y,hy,hne,ho,hm⟩ := hc
    have hl := simple_size hs hn ha hx
    rw [(missing x hx y hy hne ho hm).1] at hl
    have ep : p = d+1 := by omega
    subst p
    exact .inr ((circuit_bound h3 hdim v hv hinj hopp hV hp).resolve_left hle.not_gt)

end FewFaces
