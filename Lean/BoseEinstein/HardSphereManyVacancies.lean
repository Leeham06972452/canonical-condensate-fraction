import BoseEinstein.CanonicalVacancyColorTail
import BoseEinstein.VacancyMeshColoring

/-!
# An extensive number of vacancies in the hard-sphere loop law
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

private theorem card_failedSites_color {X I C : Type*} [Fintype I] [DecidableEq C]
    (color : I → C) (c : C) (A : I → Set X) (x : X) :
    (failedSites (fun i : {i // color i = c} ↦ A i.val) x).card =
      ((failedSites A x).filter (fun i ↦ color i = c)).card := by
  classical
  let e : {i // color i = c} ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have hEq : (failedSites (fun i : {i // color i = c} ↦ A i.val) x).map e =
      (failedSites A x).filter (fun i ↦ color i = c) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, mem_failedSites_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hj, j.property⟩
    · rintro ⟨hi, hc⟩
      exact ⟨⟨i, hc⟩, hi, rfl⟩
  rw [← hEq, Finset.card_map]

private theorem exists_color_card_ge_average {I C : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    (color : I → C) (G : Finset I) :
    ∃ c : C, (G.card : ℝ) / (Fintype.card C : ℝ) ≤
      ((G.filter (fun i ↦ color i = c)).card : ℝ) := by
  classical
  have hK : 0 < (Fintype.card C : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hCount : (G.card : ℝ) = ∑ c : C, ((G.filter (fun i ↦ color i = c)).card : ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := color) (s := G) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _))
  by_contra! h
  have hLt := Finset.sum_lt_sum_of_nonempty (f := fun c : C ↦ ((G.filter (fun i ↦ color i = c)).card : ℝ))
    (g := fun _ ↦ (G.card : ℝ) / (Fintype.card C : ℝ)) Finset.univ_nonempty (fun c _ ↦ h c)
  have hMul : (Fintype.card C : ℝ) * ((G.card : ℝ) / (Fintype.card C : ℝ)) = G.card := by
    field_simp [hK.ne']
  rw [← hCount, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hMul] at hLt
  exact (lt_irrefl _ hLt)

set_option maxHeartbeats 1600000 in
private theorem measureReal_vacancyTail_le_colors (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {I C : Type} [Fintype I] [Fintype C] [Nonempty C] [DecidableEq C]
    (z : I → Torus b.side) (color : I → C) (a r gap : ℝ) (m : ℕ) (δ : ℝ → ℝ)
    {q θ s : ℝ} (hq : 0 ≤ q)
    (hGood : (canonicalLoopMeasure b v T).real
      {p | ((canonicalGoodVacancySites b T z a r gap m δ p).card : ℝ) < (Fintype.card I : ℝ) / 2} ≤ θ)
    (hs : s ≤ (q * ((Fintype.card I : ℝ) / 2 / (Fintype.card C : ℝ))) / 4)
    (hColor : ∀ c : C, (canonicalLoopMeasure b v T)
      (canonicalLoopCutPaths b T ⁻¹' vacancyLowerTailEvent b (fun i : {i // color i = c} ↦ z i.val)
        a r gap m δ q (q * ((Fintype.card I : ℝ) / 2 / (Fintype.card C : ℝ)))) ≤
          ENNReal.ofReal (Real.exp (-(q * ((Fintype.card I : ℝ) / 2 / (Fintype.card C : ℝ))) / 4))) :
    (canonicalLoopMeasure b v T).real
      {p | (vacantSiteCount b (T.val⁻¹ / 2) (2 * a) z p).toReal < s} ≤
      θ + (Fintype.card C : ℝ) * Real.exp (-(q * ((Fintype.card I : ℝ) / 2 / (Fintype.card C : ℝ))) / 4) := by
  classical
  let μ := canonicalLoopMeasure b v T
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let K := (Fintype.card C : ℝ)
  have hK : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  let M := q * ((Fintype.card I : ℝ) / 2 / K)
  let F := canonicalLoopCutPaths b T
  let Good := {p | ((canonicalGoodVacancySites b T z a r gap m δ p).card : ℝ) < (Fintype.card I : ℝ) / 2}
  let Bad (c : C) := F ⁻¹' vacancyLowerTailEvent b (fun i : {i // color i = c} ↦ z i.val) a r gap m δ q M
  let Vac := {p | (vacantSiteCount b (T.val⁻¹ / 2) (2 * a) z p).toReal < s}
  have hSub : Vac ⊆ Good ∪ ⋃ c, Bad c := by
    intro p hp
    by_cases hh : p ∈ Good
    · exact Or.inl hh
    right
    let G := testedVacancySites b z a r gap m δ (F p)
    let V := vacantPathPairSites b z (2 * a) (F p).2
    have hG : (Fintype.card I : ℝ) / 2 ≤ (G.card : ℝ) := by
      dsimp only [G, F]
      rw [testedVacancySites_canonicalLoopCutPaths]
      exact le_of_not_gt hh
    have hV : (V.card : ℝ) < s := by
      have hCount := sum_indicator_eq_failedSites_card
        (fun i ↦ vacantSiteEvent b (T.val⁻¹ / 2) (2 * a) (z i)) p
      change (vacantSiteCount b (T.val⁻¹ / 2) (2 * a) z p) = _ at hCount
      change (vacantSiteCount b (T.val⁻¹ / 2) (2 * a) z p).toReal < s at hp
      rw [hCount, ENNReal.toReal_natCast] at hp
      dsimp only [V, F]
      rw [vacantPathPairSites_canonicalLoopCutPaths]
      exact hp
    obtain ⟨c, hc⟩ := exists_color_card_ge_average color G
    apply mem_iUnion.mpr
    refine ⟨c, ?_⟩
    change (M ≤ q * ((testedVacancySites b (fun i : {i // color i = c} ↦ z i.val)
        a r gap m δ (F p)).card : ℝ)) ∧
      ((vacantPathPairSites b (fun i : {i // color i = c} ↦ z i.val) (2 * a) (F p).2).card : ℝ) ≤ M / 4
    have hCG := card_failedSites_color color c (fun i ↦ passedVacancyTests b (z i) a r gap m δ) (F p)
    have hCV := card_failedSites_color color c (fun i ↦ vacantPathPair b (2 * a) (z i)) (F p).2
    change (testedVacancySites b (fun i : {i // color i = c} ↦ z i.val) a r gap m δ (F p)).card =
      (G.filter (fun i ↦ color i = c)).card at hCG
    change (vacantPathPairSites b (fun i : {i // color i = c} ↦ z i.val) (2 * a) (F p).2).card =
      (V.filter (fun i ↦ color i = c)).card at hCV
    rw [hCG, hCV]
    have hCardV : ((V.filter (fun i ↦ color i = c)).card : ℝ) ≤ (V.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le V _
    exact ⟨mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hG hK.le).trans hc) hq,
      hCardV.trans (hV.le.trans hs)⟩
  have hEach (c : C) : μ.real (Bad c) ≤ Real.exp (-M / 4) := by
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hColor c)
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at he
    exact he
  calc
    _ ≤ μ.real (Good ∪ ⋃ c, Bad c) := measureReal_mono hSub
    _ ≤ μ.real Good + μ.real (⋃ c, Bad c) := measureReal_union_le _ _
    _ ≤ θ + ∑ c, μ.real (Bad c) := add_le_add hGood (measureReal_iUnion_fintype_le Bad)
    _ ≤ θ + ∑ _ : C, Real.exp (-M / 4) := add_le_add le_rfl (Finset.sum_le_sum (fun c _ ↦ hEach c))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

set_option maxHeartbeats 2350000 in
/-- A single grid in each large box works throughout the dilute density
range. The probability that its vacancy count is below a positive
fraction of the volume is arbitrarily small. -/
theorem exists_uniform_many_hardSphere_vacantSites
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D θ : ℝ}
    (hD : 0 < D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) (hθ : 0 < θ) :
    ∃ (α L₀ : ℝ), 0 < α ∧ ∀ (L : SideLength), L₀ ≤ L.val →
      ∃ n : ℕ, 0 < n ∧ 10 * a.val ≤ torusMeshWidth L n ∧ torusMeshWidth L n ≤ 20 * a.val ∧
        ∀ N : ℕ, (N : ℝ) ≤ D * L.val ^ 3 →
          let b : Box := ⟨N, L⟩
          let z : (Fin 3 → Fin n) → Torus b.side := torusMeshCenter L
          (canonicalLoopMeasure b (.hardSphere a) T).real
            {p | (vacantSiteCount b (T.val⁻¹ / 2) (2 * a.val) z p).toReal < α * b.volume} < θ := by
  classical
  have ha := a.property
  obtain ⟨m, r, gap, δ, hr, _, hGap, hGa, hδ, hGood⟩ :=
    exists_uniform_many_canonicalGoodVacancySites a T hD hDilute (div_pos hθ (by norm_num) : 0 < θ / 2)
  let R := (m + 12 : ℝ) * a.val
  have hRa : a.val ≤ R := by
    dsimp only [R]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) ha.le]
  obtain ⟨q, hq, _, hColor⟩ := exists_uniform_measure_canonical_vacancyLowerTailEvent_le a T hr hGap hGa m δ hδ
  let period : ℕ := m + 12
  have hp : 0 < period := by dsimp only [period]; omega
  have hpR : 0 < (period : ℝ) := Nat.cast_pos.mpr hp
  have hPeriod : (period : ℝ) * a.val = R := by
    dsimp only [period, R]
    norm_cast
  let C := Fin 3 → Fin period
  let _ : Nonempty (Fin period) := ⟨⟨0, hp⟩⟩
  let K := (Fintype.card C : ℝ)
  have hK : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  let D₀ := (20 * a.val) ^ 3
  have hD₀ : 0 < D₀ := by dsimp only [D₀]; positivity
  let α := q / (8 * K * D₀)
  have hα : 0 < α := div_pos hq (by positivity)
  let L₀ := max 1 (max (20 * a.val * period) (max (24 * R) (4 * K / (α * θ))))
  refine ⟨α, L₀, hα, ?_⟩
  intro L hL
  have h1 : 1 ≤ L.val := (le_max_left _ _).trans hL
  have h2 : 20 * a.val * period ≤ L.val := ((le_max_left _ _).trans (le_max_right 1 _)).trans hL
  have h3 : 24 * R ≤ L.val := (((le_max_left _ _).trans (le_max_right (20 * a.val * period) _)).trans
    (le_max_right 1 _)).trans hL
  have h4 : 4 * K / (α * θ) ≤ L.val := (((le_max_right _ _).trans (le_max_right (20 * a.val * period) _)).trans
    (le_max_right 1 _)).trans hL
  have hSide : 20 * a.val ≤ L.val := by
    have h := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ period by exact_mod_cast Nat.succ_le_of_lt hp)
      (show 0 ≤ 20 * a.val by positivity)
    simpa only [mul_one] using h.trans h2
  obtain ⟨n, hn, hLo, hHi, hSep⟩ := exists_colored_vacancy_mesh L ha hp h2
  refine ⟨n * period, Nat.mul_pos hn hp, hLo, hHi, ?_⟩
  intro N hN b z
  let I := Fin 3 → Fin (n * period)
  let color : I → C := torusMeshColor
  let M := q * ((Fintype.card I : ℝ) / 2 / K)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hChart : 2 * (6 * R) ≤ b.side.val / 2 := by change _ ≤ L.val / 2; linarith
  have hChart' : 2 * (3 * R + 3 * a.val) ≤ b.side.val / 2 := by linarith
  have hSepGrid (i j : I) (hij : i ≠ j) : 8 * a.val ≤ torusDistance b.side (z i) (z j) :=
    (by linarith : 8 * a.val ≤ 10 * a.val).trans
      (hLo.trans (torusMeshWidth_le_dist_centers L (Nat.mul_pos hn hp) hij))
  have hGrid : b.volume / D₀ ≤ (Fintype.card I : ℝ) := by
    have hnR : 0 < ((n * period : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hn hp)
    have hWidth : L.val ≤ 20 * a.val * ((n * period : ℕ) : ℝ) :=
      (div_le_iff₀ hnR).mp hHi
    apply (div_le_iff₀ hD₀).mpr
    simp only [I, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    change L.val ^ 3 ≤ ((n * period : ℕ) : ℝ) ^ 3 * (20 * a.val) ^ 3
    rw [mul_comm, ← mul_pow]
    exact pow_le_pow_left₀ L.property.le hWidth _
  have hV : 0 < b.volume := by change 0 < L.val ^ 3; exact pow_pos L.property 3
  have hN' : 8 * b.particles ≤ Fintype.card I := by
    have hDensity : 8 * D ≤ 1 / D₀ := (le_div_iff₀ hD₀).mpr hDilute
    have hBound : 8 * (N : ℝ) ≤ (Fintype.card I : ℝ) := calc
      _ ≤ 8 * (D * b.volume) := mul_le_mul_of_nonneg_left hN (by norm_num)
      _ = (8 * D) * b.volume := by ring
      _ ≤ (1 / D₀) * b.volume := mul_le_mul_of_nonneg_right hDensity hV.le
      _ = b.volume / D₀ := by ring
      _ ≤ _ := hGrid
    exact_mod_cast hBound
  let _ : Nonempty (Fin (n * period)) := ⟨⟨0, Nat.mul_pos hn hp⟩⟩
  have hZ := hardSpherePartitionFunction_pos_of_dilute_density b a T hDilute hSide hN
  have hGood' := hGood b hSide h1 hChart hN I z hSepGrid hN'
  have hC (c : C) (i j : {i : I // color i = c}) (hij : i ≠ j) :
      10 * R ≤ torusDistance b.side (z i.val) (z j.val) := by
    have h := hSep i.val j.val (fun h ↦ hij (Subtype.ext h)) (i.property.trans j.property.symm)
    have hScale : 10 * R = 10 * a.val * period := by rw [← hPeriod]; ring
    exact hScale.le.trans h
  have hThreshold : α * b.volume ≤ M / 4 := by
    have hM₀ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hGrid (by norm_num : (0 : ℝ) ≤ 2)) hK.le) hq.le
    have hM₁ := div_le_div_of_nonneg_right hM₀ (by norm_num : (0 : ℝ) ≤ 4)
    have hEq : α * b.volume = (q * ((b.volume / D₀) / 2 / K)) / 4 := by
      dsimp only [α]
      field_simp [hK.ne', hD₀.ne']
      ring
    rw [hEq]
    exact hM₁
  have hBound := measureReal_vacancyTail_le_colors b (.hardSphere a) T hZ z color a.val r gap m δ
    hq.le hGood'.le hThreshold
    (fun c ↦ hColor b h1 hChart' hZ _ (fun i : {i : I // color i = c} ↦ z i.val) (hC c) M hM)
  have hV₁ : L.val ≤ b.volume := by
    have h := mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg L.property.le (by linarith : 0 ≤ L.val + 1))
    change L.val ≤ L.val ^ 3
    nlinarith
  have hLarge := (div_le_iff₀ (mul_pos hα hθ)).mp (h4.trans hV₁)
  have hαV : 0 < α * b.volume := mul_pos hα hV
  have hExp : Real.exp (-M / 4) ≤ (α * b.volume)⁻¹ := calc
    _ ≤ Real.exp (-(α * b.volume)) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hαV (by linarith [Real.add_one_le_exp (α * b.volume)])
  have hSmall : K * (α * b.volume)⁻¹ ≤ θ / 4 := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ hαV).mpr
    nlinarith
  exact hBound.trans_lt (by
    have h := (mul_le_mul_of_nonneg_left hExp hK.le).trans hSmall
    linarith)

end
end BoseEinstein
