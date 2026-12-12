import BoseEinstein.CanonicalMarkedVisitorCover

/-! # Joint visitor-cap failures in the marked canonical half-period -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private pathCoverWeight measurable_pathCoverWeight freeHalfIncrementLaw_pathCoverMoment_small
  freeHalfIncrementLaw_pathCoverMoment_blocks from BoseEinstein.FreePathCoverEntropy
open private volume_singletonStartBall_le lintegral_localWeight_rpow_ne_top from BoseEinstein.SingletonPathLocalization

noncomputable section

private theorem lintegral_unitCoverWeight_ne_top {t : ℝ} (ht : 0 < t) :
    (∫⁻ w, pathCoverWeight 1 (by norm_num) w ∂freeHalfIncrementLaw t) ≠ ∞ := by
  obtain ⟨c, M, hc, hM, hTail⟩ := wiener_norm_gaussian_tail
  let B := FreeVisits.expTailBound 1 1 (3 * M)
  have hB : B ≠ ∞ := FreeVisits.expTailBound_ne_top _ _ (ENNReal.mul_ne_top (by norm_num) hM.ne)
  have hPos : 0 < c / 24 := div_pos hc (by norm_num)
  obtain ⟨k : ℕ, hk⟩ := exists_nat_gt (t / (c / 24))
  have hkR : 0 < (k : ℝ) := (div_pos ht hPos).trans hk
  have hkN : 0 < k := by exact_mod_cast hkR
  have hSmall : t / (k : ℝ) ≤ c / 24 * 1 ^ 2 := by
    refine (div_le_iff₀ hkR).mpr ?_
    simpa only [one_pow, one_mul, mul_one, mul_comm (c / 24)] using ((div_lt_iff₀ hPos).mp hk).le
  have hOne := freeHalfIncrementLaw_pathCoverMoment_small (div_pos ht hkR) (by norm_num) hSmall hTail
  have hAll := freeHalfIncrementLaw_pathCoverMoment_blocks (div_pos ht hkR) (by norm_num) B hOne k hkN
  rw [mul_div_cancel₀ t hkR.ne'] at hAll
  exact ne_top_of_le_ne_top (ENNReal.pow_ne_top hB) hAll

private def freeVisitorCoverDamping (t : ℝ) (w : CoordinatePaths 1) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((pathCoverCount 1 (by norm_num) (canonicalVisitorFreeIncrement t w) : ℝ) / 2))

private theorem measurable_freeVisitorCoverDamping (t : ℝ) : Measurable (freeVisitorCoverDamping t) := by
  exact (measurable_of_countable (fun n : ℕ ↦ ENNReal.ofReal (Real.exp ((n : ℝ) / 2)))).comp
    ((measurable_pathCoverCount (by norm_num : (0 : ℝ) < 1)).comp
      (measurePreserving_canonicalVisitorFreeIncrement t).measurable)

private theorem lintegral_freeVisitorCoverDamping_localWeight_ne_top {t : ℝ} (ht : 0 < t) :
    (∫⁻ w, ENNReal.ofReal ((1 + singletonNoiseRadius t w) ^ 3) * freeVisitorCoverDamping t w
      ∂coordinateWiener 1) ≠ ∞ := by
  let P := fun w ↦ ENNReal.ofReal ((1 + singletonNoiseRadius t w) ^ 3)
  let D := freeVisitorCoverDamping t
  have hP : Measurable P :=
    ((PathCutoff.noiseSize_continuous.measurable.const_mul _).const_add 1 |>.pow_const 3).ennreal_ofReal
  have hD := measurable_freeVisitorCoverDamping t
  have hTwo : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hBound := ENNReal.lintegral_mul_le_Lp_mul_Lq (coordinateWiener 1) hTwo hP.aemeasurable hD.aemeasurable
  have hDsq (w : CoordinatePaths 1) : D w ^ (2 : ℝ) = pathCoverWeight 1 (by norm_num) (canonicalVisitorFreeIncrement t w) := by
    dsimp [D, freeVisitorCoverDamping, pathCoverWeight]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (Real.exp_nonneg _), pow_two, ← Real.exp_add]
    congr 2
    ring
  have hDfin : (∫⁻ w, D w ^ (2 : ℝ) ∂coordinateWiener 1) ≠ ∞ := by
    simp_rw [hDsq]
    rw [(measurePreserving_canonicalVisitorFreeIncrement t).lintegral_comp
      (measurable_pathCoverWeight (by norm_num : (0 : ℝ) < 1))]
    exact lintegral_unitCoverWeight_ne_top ht
  apply ne_top_of_le_ne_top _ hBound
  apply ENNReal.mul_ne_top
  · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (lintegral_localWeight_rpow_ne_top t)
  · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hDfin

private def meshVisitorWeight {L : SideLength} {m : ℕ} (S : Finset (GoodSiteRouting.Child m))
    (center : GoodSiteRouting.Child m → Torus L) (R : ℝ) (q : ℕ) (ω : ConfigurationPath 1 L) : ℝ :=
  ((canonicalPathVisitedSites S center R ω).card : ℝ) / (2 * (↑((2 * q + 1) ^ 3 : ℕ) : ℝ))

private theorem measurable_meshVisitorWeight {L : SideLength} {m : ℕ} (S : Finset (GoodSiteRouting.Child m))
    (center : GoodSiteRouting.Child m → Torus L) (R : ℝ) (q : ℕ) :
    Measurable (meshVisitorWeight S center R q) :=
  (measurable_of_countable (fun n : ℕ ↦ (n : ℝ) / (2 * (↑((2 * q + 1) ^ 3 : ℕ) : ℝ)))).comp
    (measurable_card_canonicalPathVisitedSites S center R)

/-- The one-free-path generating weight is localized to the volume of
possible starts near the tested balls. The weighted path-cover moment is
finite at fixed temperature, uniformly over the periodic box and site list. -/
theorem exists_uniform_freeMeshVisitorWeight_le {t : ℝ} (ht : 0 < t) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (L : SideLength) {m : ℕ}, 0 < m →
      ∀ (S : Finset (GoodSiteRouting.Child m)) (center : GoodSiteRouting.Child m → Torus L),
      (∀ i ∈ S, center i ∈ torusMeshCell L i) → ∀ (q : ℕ) {R : ℝ},
      0 ≤ R → 2 * (R + 3) < (q : ℝ) * torusMeshWidth L m →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (meshVisitorWeight S center R q ω) - 1) ∂freePathLaw 1 L t) ≤
        K * (S.card : ℝ≥0∞) * ENNReal.ofReal ((1 + R) ^ 3) := by
  let M := ∫⁻ w, ENNReal.ofReal ((1 + singletonNoiseRadius t w) ^ 3) * freeVisitorCoverDamping t w ∂coordinateWiener 1
  let P := ENNReal.ofReal (4 * Real.pi)
  have hM := lintegral_freeVisitorCoverDamping_localWeight_ne_top ht
  refine ⟨P * M, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM, ?_⟩
  intro L m hm S center hHome q R hR hRadius
  let F := meshVisitorWeight S center R q
  let W := fun ω ↦ ENNReal.ofReal (Real.exp (F ω) - 1)
  let μ := (volume : Measure (Configuration ⟨1, L⟩))
  let G := fun p : CoordinatePaths 1 × Configuration ⟨1, L⟩ ↦ freeTrajectory 1 L t p.1 p.2
  have hW : Measurable W := ((Real.continuous_exp.measurable.comp
    (measurable_meshVisitorWeight S center R q)).sub_const 1).ennreal_ofReal
  have hG : Measurable G := (freeTrajectory_continuous 1 L t).measurable
  have hSection (w : CoordinatePaths 1) :
      (∫⁻ X, W (G (w, X)) ∂μ) ≤
        (S.card : ℝ≥0∞) * ENNReal.ofReal ((1 + R) ^ 3) * P *
          (ENNReal.ofReal ((1 + singletonNoiseRadius t w) ^ 3) * freeVisitorCoverDamping t w) := by
    let U := ⋃ i ∈ S, {X : Configuration ⟨1, L⟩ | torusDistance L (center i) (X 0) ≤ R + singletonNoiseRadius t w}
    have hU : MeasurableSet U := S.measurableSet_biUnion (fun _ _ ↦
      measurableSet_le ((measurable_torusDistance_at L _).comp (measurable_pi_apply 0)) measurable_const)
    have hD (X : Configuration ⟨1, L⟩) : W (G (w, X)) ≤ U.indicator (fun _ ↦ freeVisitorCoverDamping t w) X := by
      let K := pathCoverCount 1 (by norm_num) (canonicalVisitorFreeIncrement t w)
      by_cases hX : X ∈ U
      · rw [Set.indicator_of_mem hX]
        apply ENNReal.ofReal_le_ofReal
        refine (sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr ?_)
        have hCount := card_canonicalPathVisitedSites_le_cover hm S center hHome q hRadius t w X
        have hCountR : ((canonicalPathVisitedSites S center R (G (w, X))).card : ℝ) ≤
            (↑((2 * q + 1) ^ 3 : ℕ) : ℝ) * (K : ℝ) := by exact_mod_cast hCount
        have hd : 0 < (↑((2 * q + 1) ^ 3 : ℕ) : ℝ) := by positivity
        have hMul := div_le_div_of_nonneg_right hCountR (show 0 ≤ 2 * (↑((2 * q + 1) ^ 3 : ℕ) : ℝ) by positivity)
        change F (G (w, X)) ≤ (K : ℝ) / 2
        refine hMul.trans_eq ?_
        field_simp
      · rw [Set.indicator_of_notMem hX]
        have hEmpty : canonicalPathVisitedSites S center R (G (w, X)) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro i hi
          obtain ⟨hiS, u, hu⟩ := Finset.mem_filter.mp hi
          have hu' : torusDistance L (center i) (G (w, X) u 0) ≤ R := by
            rw [torusDistance_comm]
            exact hu
          have hStart := torusDistance_freeSingleton_start_le L t w X u
          refine hX (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hiS, ?_⟩⟩)
          exact (torusDistance_triangle L (center i) (G (w, X) u 0) (X 0)).trans (add_le_add hu' hStart)
        simp [W, F, meshVisitorWeight, hEmpty]
    have hStart : μ U ≤ (S.card : ℝ≥0∞) * ENNReal.ofReal (4 * Real.pi * (R + singletonNoiseRadius t w) ^ 3) := by
      refine (measure_biUnion_finset_le S _).trans ?_
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i _ ↦ volume_singletonStartBall_le L (center i)
        (add_nonneg hR (singletonNoiseRadius_nonneg t w))
    have hLocal : ENNReal.ofReal (4 * Real.pi * (R + singletonNoiseRadius t w) ^ 3) ≤
        ENNReal.ofReal ((1 + R) ^ 3) * P * ENNReal.ofReal ((1 + singletonNoiseRadius t w) ^ 3) := by
      have hw := singletonNoiseRadius_nonneg t w
      have hRad : R + singletonNoiseRadius t w ≤ (1 + R) * (1 + singletonNoiseRadius t w) := by
        nlinarith [mul_nonneg hR hw]
      dsimp only [P]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by
        have hPow := pow_le_pow_left₀ (add_nonneg hR hw) hRad 3
        rw [mul_pow] at hPow
        calc
          _ ≤ 4 * Real.pi * ((1 + R) ^ 3 * (1 + singletonNoiseRadius t w) ^ 3) :=
            mul_le_mul_of_nonneg_left hPow (by positivity)
          _ = _ := by ring)
    calc
      _ ≤ ∫⁻ X, U.indicator (fun _ ↦ freeVisitorCoverDamping t w) X ∂μ := lintegral_mono hD
      _ = freeVisitorCoverDamping t w * μ U := lintegral_indicator_const hU _
      _ ≤ freeVisitorCoverDamping t w * ((S.card : ℝ≥0∞) *
          (ENNReal.ofReal ((1 + R) ^ 3) * P * ENNReal.ofReal ((1 + singletonNoiseRadius t w) ^ 3))) :=
        mul_le_mul' le_rfl (hStart.trans (mul_le_mul' le_rfl hLocal))
      _ = _ := by ac_rfl
  change (∫⁻ ω, W ω ∂((coordinateWiener 1).prod μ).map G) ≤ _
  rw [lintegral_map hW hG]
  have hFubini := lintegral_prod (μ := coordinateWiener 1) (ν := μ)
    (fun p ↦ W (G p)) (show AEMeasurable (fun p ↦ W (G p)) _ from (hW.comp hG).aemeasurable)
  rw [hFubini]
  refine (lintegral_mono hSection).trans_eq ?_
  have hMeas : Measurable (fun w ↦ ENNReal.ofReal ((1 + singletonNoiseRadius t w) ^ 3) * freeVisitorCoverDamping t w) :=
    ((PathCutoff.noiseSize_continuous.measurable.const_mul _).const_add 1 |>.pow_const 3).ennreal_ofReal.mul
      (measurable_freeVisitorCoverDamping t)
  rw [lintegral_const_mul _ hMeas]
  change (S.card : ℝ≥0∞) * ENNReal.ofReal ((1 + R) ^ 3) * P * M = _
  ac_rfl

private theorem sum_pathVisitedSites_card_eq {b : Box} {m : ℕ} (S : Finset (GoodSiteRouting.Child m))
    (center : GoodSiteRouting.Child m → Torus b.side) (R : ℝ) (ω : ConfigurationPath b.particles b.side) :
    (∑ i : Fin b.particles, ((canonicalPathVisitedSites S center R (MarkedSegment.singleSegment ω i)).card : ℝ)) =
      ∑ j ∈ S, ((canonicalHalfTestedLabels b {η | pathVisitsBall b.side R (center j) 0 η} ω).card : ℝ) := by
  simp only [canonicalPathVisitedSites, canonicalHalfTestedLabels, Finset.card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mem_ofPred_eq]
  exact Finset.sum_comm

/-- Joint tail for actual visitor counts in any finite list of mesh test
balls at fixed temperature. A path crossing multiple sites is accounted
for by its covering count before using factorial domination and Markov. -/
theorem exists_uniform_canonicalMarkedHardSphere_jointVisitorCap_le
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D : ℝ}
    (hD : 0 < D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (b : Box), 20 * a.val ≤ b.side.val → 1 ≤ b.side.val →
      (b.particles : ℝ) ≤ D * b.volume → ∀ (α : Icc (0 : ℝ) 1) {m : ℕ}, 0 < m →
      ∀ (S : Finset (GoodSiteRouting.Child m)) (center : GoodSiteRouting.Child m → Torus b.side),
      (∀ i ∈ S, center i ∈ torusMeshCell b.side i) → ∀ (q : ℕ) {R : ℝ},
      0 ≤ R → 2 * (R + 3) < (q : ℝ) * torusMeshWidth b.side m → ∀ (k : ℕ),
      canonicalMarkedLoopMeasure b (.hardSphere a) T α
        {p | ∀ i ∈ S, k ≤ (canonicalHalfTestedLabels b {ω | pathVisitsBall b.side R (center i) 0 ω}
          (canonicalMarkedFirstHalf b T p)).card} ≤
        ENNReal.ofReal (Real.exp ((S.card : ℝ) * (A * (1 + R) ^ 3 -
          (k : ℝ) / (2 * (↑((2 * q + 1) ^ 3 : ℕ) : ℝ))))) := by
  obtain ⟨C, _, hDom⟩ := exists_uniform_hardSphereHalfFactorialDomination a T hD hDilute
  have ht : 0 < T.val⁻¹ / 2 := div_pos (inv_pos.mpr T.property) (by norm_num)
  obtain ⟨K, hK, hFree⟩ := exists_uniform_freeMeshVisitorWeight_le ht
  let A := (ENNReal.ofReal C * K).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hAK : ENNReal.ofReal A = ENNReal.ofReal C * K :=
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK)
  refine ⟨A, hA, fun b hSide hL hN α m hm S center hHome q R hR hRadius k ↦ ?_⟩
  let d := (2 * q + 1) ^ 3
  let F := meshVisitorWeight S center R q
  let M := (S.card : ℝ) * (A * (1 + R) ^ 3)
  let X := (S.card : ℝ) * ((k : ℝ) / (2 * (d : ℝ)))
  have hFree' : ENNReal.ofReal C *
      (∫⁻ ω, ENNReal.ofReal (Real.exp (F ω) - 1) ∂freePathLaw 1 b.side (T.val⁻¹ / 2)) ≤ ENNReal.ofReal M := by
    refine (mul_le_mul' le_rfl (hFree b.side hm S center hHome q hR hRadius)).trans_eq ?_
    rw [show M = (S.card : ℝ) * (A * (1 + R) ^ 3) from rfl,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hA, ENNReal.ofReal_natCast, hAK]
    ac_rfl
  have hMarkov := canonicalMarkedHalfPath_sumTail_le b (.hardSphere a) T α (ENNReal.ofReal C)
    (measurable_meshVisitorWeight S center R q) (fun ω ↦ by dsimp [meshVisitorWeight]; positivity)
    (hDom b hSide hL hN) (by dsimp [M]; positivity : 0 ≤ M) hFree' X
  refine (measure_mono (s := {p | ∀ i ∈ S, k ≤ (canonicalHalfTestedLabels b
    {ω | pathVisitsBall b.side R (center i) 0 ω} (canonicalMarkedFirstHalf b T p)).card})
    (t := {p | X ≤ ∑ i, F (MarkedSegment.singleSegment (canonicalMarkedFirstHalf b T p) i)}) ?_).trans
    (hMarkov.trans_eq ?_)
  · intro p hp
    have hCount : (S.card : ℝ) * k ≤ ∑ j ∈ S, ((canonicalHalfTestedLabels b
        {ω | pathVisitsBall b.side R (center j) 0 ω} (canonicalMarkedFirstHalf b T p)).card : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j hj ↦ by exact_mod_cast hp j hj
    change X ≤ ∑ i, F (MarkedSegment.singleSegment (canonicalMarkedFirstHalf b T p) i)
    simpa only [X, F, meshVisitorWeight, ← Finset.sum_div, sum_pathVisitedSites_card_eq, ← mul_div_assoc] using
      div_le_div_of_nonneg_right hCount (show 0 ≤ 2 * (d : ℝ) by positivity)
  · congr 2
    dsimp only [M, X, d]
    ring

end
end BoseEinstein
