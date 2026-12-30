import FewFaces.Basic

/-! Directed edges of the two equality models. We expose every required pair
and rule out all other pairs, including diagonals of square faces of the cube. -/

noncomputable section
open Finset Module
open scoped Classical
namespace FewFaces

variable {E : Type} [AddCommGroup E] [Module ℝ E] {V : Finset E} {d : ℕ}

private theorem regular_darts {n : ℕ} (h : ∀ x ∈ V, (nbrs V x).card = n) :
    (darts V).card = V.card * n := by
  calc
    (darts V).card = ∑ x ∈ V, (nbrs V x).card := by
      simp only [darts, nbrs, card_filter, sum_product]
    _ = ∑ _x ∈ V, n := sum_congr rfl h
    _ = V.card * n := by simp

private def sgn (s : Bool) : ℝ := if s then 1 else -1

private theorem sgn_mul (s t : Bool) : sgn s * sgn t = if s = t then 1 else -1 := by
  cases s <;> cases t <;> simp [sgn]

private theorem sgn_inj : Function.Injective sgn := by
  intro s t
  cases s <;> cases t <;> simp [sgn] <;> norm_num

private theorem coord_basis (b : Basis (Fin d) ℝ E) (i j : Fin d) :
    b.coord i (b j) = if i = j then 1 else 0 := by
  rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]

section Cross

private def tip (b : Basis (Fin d) ℝ E) (p : Fin d × Bool) : E := sgn p.2 • b p.1

private theorem tip_inj (b : Basis (Fin d) ℝ E) : Function.Injective (tip b) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have he := congrArg (b.coord i) h
  simp only [tip, map_smul, coord_basis, smul_eq_mul, ite_true, mul_one] at he
  by_cases e : i = j
  · rw [ite_eq_left e, mul_one] at he
    exact Prod.ext e (sgn_inj he)
  · rw [ite_eq_right e, mul_zero] at he
    cases s <;> simp [sgn] at he

private theorem signed_coord (b : Basis (Fin d) ℝ E) (p q : Fin d × Bool) :
    (sgn p.2 • b.coord p.1) (tip b q) =
    if p.1 = q.1 then (if p.2 = q.2 then 1 else -1) else 0 := by
  simp only [tip, LinearMap.smul_apply, map_smul, smul_eq_mul, coord_basis]
  split <;> simp [sgn_mul,eq_comm]

variable (b : Basis (Fin d) ℝ E)
    (hV : ∀ x, x ∈ V ↔ ∃ i, x = b i ∨ x = -b i)
include hV

private theorem mem_cross (x : E) : x ∈ V ↔ ∃ p, x = tip b p := by
  rw [hV]
  constructor
  · rintro ⟨i,rfl|rfl⟩
    · exact ⟨(i,true), by simp [tip,sgn]⟩
    · exact ⟨(i,false), by simp [tip,sgn]⟩
  · rintro ⟨⟨i,s⟩,rfl⟩
    use i
    cases s <;> simp [tip,sgn]

/-- Each signed basis vector is exposed by its signed coordinate. -/
theorem cross_peak : ∀ x ∈ V, Peak V x := by
  intro x hx
  obtain ⟨p,rfl⟩ := (mem_cross b hV x).mp hx
  refine ⟨sgn p.2 • b.coord p.1, ?_⟩
  intro y hy h
  obtain ⟨q,rfl⟩ := (mem_cross b hV y).mp hy
  rw [signed_coord,signed_coord,ite_eq_left rfl,ite_eq_left rfl]
  by_cases e : p.1 = q.1
  · have hn : p.2 ≠ q.2 := fun e' => h (congrArg (tip b) (Prod.ext e e').symm)
    rw [ite_eq_left e,ite_eq_right hn]
    norm_num
  · rw [ite_eq_right e]
    exact zero_lt_one

private theorem cross_adj (hd : 2 ≤ d) (p q : Fin d × Bool) :
    Adj V (tip b p) (tip b q) ↔ p.1 ≠ q.1 := by
  constructor
  · rintro ⟨hne,f,he,hf⟩ e
    have hs : q.2 ≠ p.2 := fun h => hne (congrArg (tip b) (Prod.ext e h.symm))
    have opp : tip b q = -tip b p := by
      simp only [tip, e, Bool.eq_not_of_ne hs]
      cases p.2 <;> simp [sgn]
    rw [opp, map_neg] at he
    let _ := Fin.nontrivial_iff_two_le.mpr hd
    obtain ⟨j,hj⟩ := exists_ne p.1
    have lo (s : Bool) : f (tip b (j,s)) < f (tip b p) := by
      refine hf _ ((mem_cross b hV _).mpr ⟨(j,s),rfl⟩) ?_ ?_
      · exact fun eq => hj (congrArg Prod.fst (tip_inj b eq))
      · exact fun eq => hj ((congrArg Prod.fst (tip_inj b eq)).trans e.symm)
    have ha := lo true
    have hb := lo false
    simp [tip,sgn] at ha hb he
    linarith
  · intro h
    refine ⟨fun e => h (congrArg Prod.fst (tip_inj b e)),
      sgn p.2 • b.coord p.1 + sgn q.2 • b.coord q.1, ?_, ?_⟩
    · simp only [LinearMap.add_apply,signed_coord, ite_eq_right h,ite_eq_right h.symm,
        add_zero,zero_add]
    · intro z hz hp hq
      obtain ⟨r,rfl⟩ := (mem_cross b hV z).mp hz
      have nz (u : Fin d × Bool) (hu : tip b r ≠ tip b u) :
          (sgn u.2 • b.coord u.1) (tip b r) ≤ 0 := by
        rw [signed_coord]
        by_cases e : u.1 = r.1
        · have hn : u.2 ≠ r.2 := fun e' => hu (congrArg (tip b) (Prod.ext e e').symm)
          rw [ite_eq_left e,ite_eq_right hn]
          norm_num
        · simp [e]
      rw [LinearMap.add_apply, LinearMap.add_apply _ _ (tip b p),
        signed_coord b p p,signed_coord b q p,ite_eq_left rfl,ite_eq_left rfl,ite_eq_right h.symm,add_zero]
      exact lt_of_le_of_lt (add_nonpos (nz p hp) (nz q hq)) zero_lt_one

theorem cross_card : V.card = 2 * d := by
  have hc : (univ : Finset (Fin d × Bool)).card = V.card := by
    apply card_bij (fun p _ => tip b p)
    · exact fun p _ => (mem_cross b hV _).mpr ⟨p,rfl⟩
    · exact fun _ _ _ _ h => tip_inj b h
    · intro x hx
      obtain ⟨p,rfl⟩ := (mem_cross b hV _).mp hx
      exact ⟨p,mem_univ _,rfl⟩
  rw [← hc]
  simp [mul_comm]

end Cross

/-- The neighbors of a signed basis vector are exactly the vertices on the other axes. -/
theorem cross_darts (hd : 2 ≤ d) (b : Basis (Fin d) ℝ E)
    (hV : ∀ x, x ∈ V ↔ ∃ i, x = b i ∨ x = -b i) : (darts V).card = 4*d*(d-1) := by
  have h : ∀ x ∈ V, (nbrs V x).card = (d-1)*2 := by
    intro x hx
    obtain ⟨p,rfl⟩ := (mem_cross b hV x).mp hx
    have hc : ((univ.erase p.1) ×ˢ (univ : Finset Bool)).card =
        (nbrs V (tip b p)).card := by
      apply card_bij (fun q _ => tip b q)
      · intro q hq
        exact mem_nbrs.mpr ⟨(mem_cross b hV _).mpr ⟨q,rfl⟩,
          (cross_adj b hV hd p q).mpr (mem_erase.mp (mem_product.mp hq).1).1.symm⟩
      · exact fun _ _ _ _ h => tip_inj b h
      · intro y hy
        obtain ⟨hyV,ha⟩ := mem_nbrs.mp hy
        obtain ⟨q,rfl⟩ := (mem_cross b hV y).mp hyV
        exact ⟨q,mem_product.mpr ⟨mem_erase.mpr
          ⟨((cross_adj b hV hd p q).mp ha).symm,mem_univ _⟩,mem_univ _⟩,rfl⟩
    rw [← hc,card_product,card_erase_of_mem (mem_univ _)]
    simp
  rw [regular_darts h, cross_card b hV]
  ring

section Cube

private def corner (b : Basis (Fin 3) ℝ E) (c : Fin 3 → Bool) : E :=
  ∑ i, sgn (c i) • b i

private theorem coord_corner (b : Basis (Fin 3) ℝ E) (i : Fin 3) (c : Fin 3 → Bool) :
    b.coord i (corner b c) = sgn (c i) := by
  simp only [corner, map_sum, map_smul, coord_basis, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]

private theorem corner_inj (b : Basis (Fin 3) ℝ E) : Function.Injective (corner b) := by
  intro c c' h
  funext i
  exact sgn_inj (by rw [← coord_corner b i c, h, coord_corner])

private def flipAt (c : Fin 3 → Bool) (i j : Fin 3) : Bool :=
  if j = i then !(c j) else c j

private theorem flipAt_ne (c : Fin 3 → Bool) (i : Fin 3) : flipAt c i ≠ c := by
  intro h
  have := congrFun h i
  simp [flipAt] at this

private theorem flipAt_inj (c : Fin 3 → Bool) : Function.Injective (flipAt c) := by
  intro i j h
  by_contra hn
  have := congrFun h i
  simp [flipAt,hn] at this

private theorem flipAt_twice (c : Fin 3 → Bool) (i : Fin 3) : flipAt (flipAt c i) i = c := by
  funext j
  by_cases h : j = i <;> simp [flipAt,h]

private theorem flipAt_sum (b : Basis (Fin 3) ℝ E) (c c' : Fin 3 → Bool) (i : Fin 3)
    (hne : c i ≠ c' i) :
    corner b (flipAt c i) + corner b (flipAt c' i) = corner b c + corner b c' := by
  unfold corner
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : j = i
  · subst j
    have h₁ := Bool.eq_not_of_ne hne
    have h₂ := Bool.eq_not_of_ne hne.symm
    simp only [flipAt, ite_true, ← h₂, ← h₁, add_comm]
  · simp [flipAt,h]

private def score (b : Basis (Fin 3) ℝ E) (c : Fin 3 → Bool) (S : Finset (Fin 3)) :
    E →ₗ[ℝ] ℝ := ∑ i ∈ S, sgn (c i) • b.coord i

private theorem score_eq (b : Basis (Fin 3) ℝ E) (c c' : Fin 3 → Bool) (S : Finset (Fin 3))
    (h : ∀ i ∈ S, c i = c' i) : score b c S (corner b c') = S.card := by
  simp only [score,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,coord_corner]
  calc
    _ = ∑ _i ∈ S, (1 : ℝ) := sum_congr rfl fun i hi => by rw [sgn_mul,ite_eq_left (h i hi)]
    _ = _ := by simp

private theorem score_lt (b : Basis (Fin 3) ℝ E) (c c' : Fin 3 → Bool) (S : Finset (Fin 3))
    (h : ∃ i ∈ S, c i ≠ c' i) : score b c S (corner b c') < S.card := by
  simp only [score,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,coord_corner]
  calc
    _ < ∑ _i ∈ S, (1 : ℝ) := by
      apply sum_lt_sum
      · intro i _
        rw [sgn_mul]
        split <;> norm_num
      · obtain ⟨i,hi,hne⟩ := h
        exact ⟨i,hi,by rw [sgn_mul,ite_eq_right hne]; norm_num⟩
    _ = _ := by simp

variable (b : Basis (Fin 3) ℝ E)
    (hV : ∀ x, x ∈ V ↔ ∃ c : Fin 3 → ℝ, (∀ i, c i = 1 ∨ c i = -1) ∧ x = ∑ i, c i • b i)
include hV

private theorem mem_cube (x : E) : x ∈ V ↔ ∃ c, x = corner b c := by
  rw [hV]
  constructor
  · rintro ⟨c,h,rfl⟩
    refine ⟨fun i => decide (c i = 1), sum_congr rfl ?_⟩
    intro i _
    rcases h i with he | he <;> norm_num [he,sgn]
  · rintro ⟨c,rfl⟩
    refine ⟨fun i => sgn (c i), ?_,rfl⟩
    intro i
    change sgn (c i) = 1 ∨ sgn (c i) = -1
    cases c i <;> simp [sgn]

/-- The sum of the three signed coordinates exposes a given corner. -/
theorem cube_peak : ∀ x ∈ V, Peak V x := by
  intro x hx
  obtain ⟨c,rfl⟩ := (mem_cube b hV x).mp hx
  refine ⟨score b c univ,?_⟩
  intro y hy hne
  obtain ⟨c',rfl⟩ := (mem_cube b hV y).mp hy
  rw [score_eq b c c univ (fun _ _ => rfl)]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show c ≠ c' from fun h => hne (congrArg (corner b) h.symm))
  exact score_lt b c c' univ ⟨i,mem_univ i,hi⟩

/-- Fixing two signs leaves exactly an exposed pair. A pair disagreeing in
two or more signs shares its midpoint with a second pair of vertices. -/
private theorem cube_adj (c c' : Fin 3 → Bool) :
    Adj V (corner b c) (corner b c') ↔ ∃ i, c' = flipAt c i := by
  constructor
  · rintro ⟨hne,f,he,hf⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (ne_of_apply_ne (corner b) hne)
    refine ⟨i,?_⟩
    by_contra h
    have h₁ := hf _ ((mem_cube b hV _).mpr ⟨flipAt c i,rfl⟩)
      ((corner_inj b).ne (flipAt_ne c i)) ((corner_inj b).ne (Ne.symm h))
    have h₂ : flipAt c' i ≠ c := by
      intro eq
      apply h
      rw [← eq,flipAt_twice]
    have h₃ := hf _ ((mem_cube b hV _).mpr ⟨flipAt c' i,rfl⟩)
      ((corner_inj b).ne h₂) ((corner_inj b).ne (flipAt_ne c' i))
    have hn := congrArg f (flipAt_sum b c c' i hi)
    rw [map_add,map_add] at hn
    linarith
  · rintro ⟨i,rfl⟩
    let S := univ.erase i
    have hm := score_eq b c c S (fun _ _ => rfl)
    refine ⟨(corner_inj b).ne (flipAt_ne c i).symm, score b c S, ?_, ?_⟩
    · rw [hm,score_eq b c (flipAt c i) S]
      intro j hj
      simp [flipAt,(mem_erase.mp hj).1]
    · intro z hz h₁ h₂
      obtain ⟨r,rfl⟩ := (mem_cube b hV z).mp hz
      rw [hm]
      apply score_lt
      by_contra! h
      by_cases e : c i = r i
      · apply h₁
        apply congrArg
        funext j
        by_cases ej : j = i
        · exact ej ▸ e.symm
        · exact (h j (mem_erase.mpr ⟨ej,mem_univ j⟩)).symm
      · apply h₂
        apply congrArg
        funext j
        by_cases ej : j = i
        · subst j
          simp only [flipAt,ite_true]
          exact Bool.eq_not_of_ne (Ne.symm e)
        · simp [flipAt,ej,h j (mem_erase.mpr ⟨ej,mem_univ j⟩)]

theorem cube_card : V.card = 8 := by
  have hc : (univ : Finset (Fin 3 → Bool)).card = V.card := by
    apply card_bij (fun c _ => corner b c)
    · exact fun c _ => (mem_cube b hV _).mpr ⟨c,rfl⟩
    · exact fun _ _ _ _ h => corner_inj b h
    · intro x hx
      obtain ⟨c,rfl⟩ := (mem_cube b hV _).mp hx
      exact ⟨c,mem_univ _,rfl⟩
  rw [← hc]
  simp

/-- Each of the eight corners has one neighbor per coordinate. -/
theorem cube_darts : (darts V).card = 24 := by
  have h : ∀ x ∈ V, (nbrs V x).card = 3 := by
    intro x hx
    obtain ⟨c,rfl⟩ := (mem_cube b hV x).mp hx
    have hc : (univ : Finset (Fin 3)).card = (nbrs V (corner b c)).card := by
      apply card_bij (fun i _ => corner b (flipAt c i))
      · intro i _
        exact mem_nbrs.mpr ⟨(mem_cube b hV _).mpr ⟨_,rfl⟩,
          (cube_adj b hV c _).mpr ⟨i,rfl⟩⟩
      · exact fun _ _ _ _ h => flipAt_inj c (corner_inj b h)
      · intro y hy
        obtain ⟨hyV,ha⟩ := mem_nbrs.mp hy
        obtain ⟨c',rfl⟩ := (mem_cube b hV y).mp hyV
        obtain ⟨i,rfl⟩ := (cube_adj b hV c c').mp ha
        exact ⟨i,mem_univ _,rfl⟩
    rw [← hc]
    simp
  rw [regular_darts h,cube_card b hV]

end Cube
end FewFaces
