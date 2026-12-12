import BoseEinstein.CanonicalColdEligibleSupply
import BoseEinstein.OpenArmSubperiodFreeTerminalTail
import BoseEinstein.WholePeriodArmQualityFromFreeze

/-! The localized Gaussian moment for diameter failures of the actual cold arc. -/
namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal Classical

open private scaledSingletonIncrements measurePreserving_scaledSingletonIncrements halfIncrementDiameterFail
  measurableSet_halfIncrementDiameterFail exists_freeHalfIncrementLaw_diameter_tail
  from BoseEinstein.OpenArmSubperiodFreeTerminalTail
open private measurable_singleSegment from BoseEinstein.MarkedSegmentCanonicalDomination

noncomputable section

set_option synthInstance.maxSize 512

/-- A free singleton with its initial point in a measurable region has
localized diameter tail equal to the same Gaussian bound times the region volume. -/
theorem exists_freePathLaw_coldOutwardDiameter_tail :
    ∃ (c : ℝ) (C : ℝ≥0∞), 0 < c ∧ C < ∞ ∧ ∀ (L : SideLength) {r R : ℝ}, 0 < r → 0 ≤ R →
      ∀ {A : Set (Torus L)}, MeasurableSet A →
      freePathLaw 1 L r (coldOutwardDiameterTest ⟨1, L⟩ A R) ≤
        (volume : Measure (Torus L)) A * (C * ENNReal.ofReal (Real.exp (-c * R ^ 2 / r))) := by
  obtain ⟨c, C, hc, hC, hTail⟩ := exists_freeHalfIncrementLaw_diameter_tail
  refine ⟨c, C, hc, hC, fun L r R hr hR A hA ↦ ?_⟩
  let B : Box := ⟨1, L⟩
  let E := coldOutwardDiameterTest B A R
  let ν := (volume : Measure (Configuration B))
  let μ := coordinateWiener 1
  let ψ := scaledSingletonIncrements r
  let S := ψ ⁻¹' halfIncrementDiameterFail R
  let G (p : CoordinatePaths 1 × Configuration B) := freeTrajectory 1 L r p.1 p.2
  let V := (volume : Measure (Torus L)) A
  have hE : MeasurableSet E := measurableSet_coldOutwardDiameterTest B hA R
  have hψ : MeasurePreserving ψ μ (freeHalfIncrementLaw r) := measurePreserving_scaledSingletonIncrements r
  have hS : MeasurableSet S := hψ.measurable (measurableSet_halfIncrementDiameterFail R)
  have hG : Measurable G := (freeTrajectory_continuous 1 L r).measurable
  have hSection (w : CoordinatePaths 1) : ν {x | G (w, x) ∈ E} ≤ S.indicator (fun _ ↦ V) w := by
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw]
      let a : Torus L := localTorusPositionProject L (fun j ↦ ψ w j 0)
      have hm : MeasurePreserving (fun x : Configuration B ↦ x 0 + a) ν volume :=
        (measurePreserving_torus_translate_singleton L a).comp (measurePreserving_singletonConfiguration_apply B)
      exact (measure_mono (t := (fun x : Configuration B ↦ x 0 + a) ⁻¹' A) (fun _ hx ↦ hx.1)).trans_eq
        (hm.measure_preimage hA.nullMeasurableSet)
    · rw [indicator_of_notMem hw]
      have hEmpty : {x : Configuration B | G (w, x) ∈ E} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro x ⟨_, s, u, hWide⟩
        let a (q : Time) := fun j ↦ ψ w j q
        change R < torusDistance L (x 0 + localTorusPositionProject L (a s))
          (x 0 + localTorusPositionProject L (a u)) at hWide
        have hWide' : R < torusDistance L (localTorusPositionProject L (a s)) (localTorusPositionProject L (a u)) := by
          simpa only [torusDistance, Pi.add_apply, dist_add_left] using hWide
        exact hw ⟨u, s, hWide'.trans_le (torusDistance_project_le_openArmLiftedNorm L _ _)⟩
      rw [hEmpty, measure_empty]
  change (μ.prod ν).map G E ≤ _
  rw [Measure.map_apply hG hE, Measure.prod_apply (hE.preimage hG)]
  refine (lintegral_mono hSection).trans ?_
  rw [lintegral_indicator_const hS, hψ.measure_preimage (measurableSet_halfIncrementDiameterFail R).nullMeasurableSet]
  exact mul_le_mul' le_rfl (hTail hr hR)

set_option maxHeartbeats 1300000 in
/-- The physical cold-arc exponential moment follows from the parent
half-period factorial bound and one short free singleton. -/
theorem lintegral_canonicalColdArc_count_exp_le (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
    {r : ℝ} (hr : 0 < r) (hrβ : r < T.val⁻¹ / 2) {z : ℝ} (hz : 0 ≤ z)
    {E : Set (ConfigurationPath 1 b.side)} (hE : MeasurableSet E) (C : ℝ≥0∞)
    (hDom : ∀ k, canonicalHalfFactorialPathMeasure b (.hardSphere a) T k ≤
      C ^ k • freePathLaw k b.side (T.val⁻¹ / 2))
    {M : ℝ} (hM : 0 ≤ M)
    (hBound : C * (ENNReal.ofReal (Real.exp z - 1) * freePathLaw 1 b.side r E) ≤ ENNReal.ofReal M) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (z * ((canonicalHalfTestedLabels b E ω).card : ℝ)))
        ∂(freePathLaw b.particles b.side r).withDensity (canonicalColdArcDensity b a T r)) ≤
      ENNReal.ofReal (Real.exp M) := by
  let u := canonicalColdArmClock T r hr hrβ
  let P (N : ℕ) := configurationPrefix N b.side u
  let F : ConfigurationPath 1 b.side → ℝ := E.indicator (fun _ ↦ z)
  have hF : Measurable F := measurable_const.indicator hE
  have hNonneg : ∀ γ, 0 ≤ F γ := indicator_nonneg (fun _ _ ↦ hz)
  have hLift : Measurable (F ∘ P 1) := hF.comp (configurationPrefix_continuous 1 b.side u).measurable
  have hPrefix := measurePreserving_canonicalColdPrefix_freePathLaw 1 b.side T r hr hrβ
  have hMass : C * (∫⁻ ω, ENNReal.ofReal (Real.exp ((F ∘ P 1) ω) - 1)
      ∂freePathLaw 1 b.side (T.val⁻¹ / 2)) ≤ ENNReal.ofReal M := by
    let W (γ : ConfigurationPath 1 b.side) := ENNReal.ofReal (Real.exp (F γ) - 1)
    have hW : Measurable W := ((Real.continuous_exp.measurable.comp hF).sub_const 1).ennreal_ofReal
    have hChange : (∫⁻ ω, W (P 1 ω) ∂freePathLaw 1 b.side (T.val⁻¹ / 2)) =
        ∫⁻ ω, W ω ∂freePathLaw 1 b.side r := hPrefix.lintegral_comp hW
    change C * (∫⁻ ω, W (P 1 ω) ∂freePathLaw 1 b.side (T.val⁻¹ / 2)) ≤ _
    rw [hChange]
    have hFun (ω : ConfigurationPath 1 b.side) : ENNReal.ofReal (Real.exp (F ω) - 1) =
        E.indicator (fun _ ↦ ENNReal.ofReal (Real.exp z - 1)) ω := by
      by_cases hω : ω ∈ E <;> simp [F, hω]
    simpa only [W, hFun, lintegral_indicator_const hE, mul_comm (freePathLaw 1 b.side r E)] using hBound
  let α : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  have hExp := lintegral_canonicalMarkedHalfPath_expSum_le b (.hardSphere a) T α C hLift
    (fun ω ↦ hNonneg (P 1 ω)) hDom (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMass)
  have hMarkov := hExp.trans (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (ENNReal.toReal_le_of_le_ofReal hM hMass)))
  let G (ω : ConfigurationPath b.particles b.side) :=
    ENNReal.ofReal (Real.exp (∑ i, F (MarkedSegment.singleSegment ω i)))
  have hG : Measurable G := (Real.continuous_exp.measurable.comp
    (Finset.measurable_fun_sum _ fun i _ ↦ hF.comp (measurable_singleSegment i))).ennreal_ofReal
  have hEq (ω : ConfigurationPath b.particles b.side) :
      G ω = ENNReal.ofReal (Real.exp (z * ((canonicalHalfTestedLabels b E ω).card : ℝ))) := by
    unfold canonicalHalfTestedLabels
    rw [show (z * ((Finset.univ.filter fun i ↦ MarkedSegment.singleSegment ω i ∈ E).card : ℝ)) =
        ∑ _i ∈ Finset.univ.filter (fun i ↦ MarkedSegment.singleSegment ω i ∈ E), z by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]]
    rw [Finset.sum_filter]
    rfl
  have hMap : Measurable (P b.particles ∘ canonicalMarkedFirstHalf b T) :=
    (configurationPrefix_continuous b.particles b.side u).measurable.comp (measurable_canonicalMarkedFirstHalf b T)
  change (∫⁻ p, G ((P b.particles ∘ canonicalMarkedFirstHalf b T) p)
    ∂canonicalMarkedLoopMeasure b (.hardSphere a) T α) ≤ _ at hMarkov
  rw [← lintegral_map hG hMap, ← Measure.map_map (configurationPrefix_continuous b.particles b.side u).measurable
    (measurable_canonicalMarkedFirstHalf b T), map_canonicalMarkedLoopMeasure_firstHalf,
    map_canonicalHalfPathMeasure_coldPrefix_eq_withDensity] at hMarkov
  simpa only [hEq] using hMarkov

/-- Diameter failures of actual cold arms have a volume-local exponential
moment with a Gaussian cost at the short arm's physical duration. -/
theorem exists_lintegral_canonicalColdArc_diameterCount_exp_le :
    ∃ (c K : ℝ), 0 < c ∧ 0 ≤ K ∧ ∀ (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
      {r : ℝ}, (hr : 0 < r) → (hrβ : r < T.val⁻¹ / 2) → ∀ {R z D : ℝ},
      0 ≤ R → 0 ≤ z → 0 ≤ D → ∀ {A : Set (Torus b.side)}, MeasurableSet A →
      (∀ k, canonicalHalfFactorialPathMeasure b (.hardSphere a) T k ≤
        ENNReal.ofReal D ^ k • freePathLaw k b.side (T.val⁻¹ / 2)) →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (z *
          ((canonicalHalfTestedLabels b (coldOutwardDiameterTest b A R) ω).card : ℝ)))
          ∂(freePathLaw b.particles b.side r).withDensity (canonicalColdArcDensity b a T r)) ≤
        ENNReal.ofReal (Real.exp (D * (Real.exp z - 1) * ((volume : Measure (Torus b.side)).real A) *
          K * Real.exp (-c * R ^ 2 / r))) := by
  obtain ⟨c, C, hc, hC, hTail⟩ := exists_freePathLaw_coldOutwardDiameter_tail
  refine ⟨c, C.toReal, hc, ENNReal.toReal_nonneg, fun b a T r hr hrβ R z D hR hz hD A hA hDom ↦ ?_⟩
  let ν : Measure (Torus b.side) := volume
  let V := ν.real A
  let M := D * (Real.exp z - 1) * V * C.toReal * Real.exp (-c * R ^ 2 / r)
  have hz' : 0 ≤ Real.exp z - 1 := sub_nonneg.mpr (Real.one_le_exp hz)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hD hz')
    ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) (Real.exp_pos _).le
  refine lintegral_canonicalColdArc_count_exp_le b a T hr hrβ hz
    (measurableSet_coldOutwardDiameterTest b hA R) (ENNReal.ofReal D) hDom hM ?_
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hTail b.side hr hR hA))).trans_eq ?_
  change ENNReal.ofReal D * (ENNReal.ofReal (Real.exp z - 1) *
    (ν A * (C * ENNReal.ofReal (Real.exp (-c * R ^ 2 / r))))) = ENNReal.ofReal M
  rw [show M = D * ((Real.exp z - 1) * (V * (C.toReal * Real.exp (-c * R ^ 2 / r)))) by dsimp only [M]; ring,
    ENNReal.ofReal_mul hD, ENNReal.ofReal_mul hz', ENNReal.ofReal_mul (show 0 ≤ V from ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC.ne,
    show ENNReal.ofReal V = ν A from ENNReal.ofReal_toReal (measure_ne_top _ _)]

end
end BoseEinstein
