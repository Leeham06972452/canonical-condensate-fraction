import BoseEinstein.SparseFieldRepulsivePressureBarrier
import BoseEinstein.CanonicalColdPhysicalTrimmedLaplace
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The integrated sparse pressure barrier and the cold central-cut count. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open scoped ENNReal Topology Classical

noncomputable section

private theorem continuous_staticFieldSectorRatio_repulsive
    (b : Box) (v : Interaction) (T : Temperature) {f : Torus b.side → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hZ : 0 < interactionPartitionFunction b v T) (μ : ℝ) (j : ℕ) :
    Continuous (fun t ↦ staticFieldSectorRatio b v T f (-t) μ j) := by
  by_cases hZj : 0 < interactionPartitionFunction (b.withParticles j) v T
  · let cost := canonicalFreeEnergy (b.withParticles j) v T - canonicalFreeEnergy b v T +
        μ * ((b.particles : ℝ) - j)
    have hBranch : Continuous (fun t ↦ canonicalStaticFieldPressure (b.withParticles j) v T f t) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_canonicalStaticFieldPressure (b.withParticles j) v T hf hC hZj t).continuousAt
    have hExp : Continuous (fun t ↦ Real.exp ((canonicalStaticFieldPressure
        (b.withParticles j) v T f (-t) - cost) / T.val)) :=
      Real.continuous_exp.comp (((hBranch.comp continuous_neg).sub continuous_const).div_const T.val)
    refine hExp.congr ?_
    intro t
    have hLog := staticFieldSectorRatio_log b v T hf hC (-t) μ j hZ hZj
    change T.val * Real.log (staticFieldSectorRatio b v T f (-t) μ j) =
      canonicalStaticFieldPressure (b.withParticles j) v T f (-t) - cost at hLog
    rw [← hLog, mul_div_cancel_left₀ _ T.property.ne',
      Real.exp_log (staticFieldSectorRatio_pos b v T hf hC (-t) μ j hZ hZj)]
  · exact continuous_const.congr fun t ↦
      (staticFieldSectorRatio_eq_zero_of_partition_nonpos b v T f (-t) μ j (le_of_not_gt hZj)).symm

/-- A continuous lower profile for the physical cut mass in a maximizing
sector integrates to a barrier for the fugacity-weighted sector maximum.
An active branch is enough at each strictly positive coupling, even at a tie. -/
theorem staticFieldMaxPressure_le_neg_integral_activeDensity
    (b : Box) (v : Interaction) (T : Temperature) {f : Torus b.side → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hZ : 0 < interactionPartitionFunction b v T) (μ : ℝ)
    {field : ℝ} (hField : 0 ≤ field) {mass : ℝ → ℝ} (hMass : Continuous mass)
    (hSupport : ∀ j : Fin (b.particles + 1), canonicalFreeEnergy b v T -
      μ * ((b.particles : ℝ) - j.val) ≤ canonicalFreeEnergy (b.withParticles j) v T)
    (hDensity : ∀ t ∈ Ioc 0 field, ∃ j : Fin (b.particles + 1),
      staticFieldMaxSectorRatio b v T f (-t) μ = staticFieldSectorRatio b v T f (-t) μ j ∧
      mass t ≤ ∫ x, f x * (canonicalStaticFieldCutOneBodyDensity
        (b.withParticles j) v T f (-t) x).toReal) :
    T.val * Real.log (staticFieldMaxSectorRatio b v T f (-field) μ) ≤
      -(∫ t in 0..field, mass t) := by
  let Q (t : ℝ) := staticFieldMaxSectorRatio b v T f (-t) μ
  let P (t : ℝ) := T.val * Real.log (Q t)
  let A (t : ℝ) := ∫ u in 0..t, mass u
  have hQ₀ (t : ℝ) : 0 < Q t := staticFieldMaxSectorRatio_pos b v T hf hC (-t) μ hZ
  have hQ : Continuous Q :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦
      continuous_staticFieldSectorRatio_repulsive b v T hf hC hZ μ j
  have hP : Continuous P := (hQ.log fun t ↦ (hQ₀ t).ne').const_mul T.val
  have hA (t : ℝ) : HasDerivAt A (mass t) t :=
    intervalIntegral.integral_hasDerivAt_right (hMass.intervalIntegrable _ _)
      hMass.aestronglyMeasurable.stronglyMeasurableAtFilter hMass.continuousAt
  have hZero : P 0 + A 0 = 0 := by
    simp [P, Q, A, staticFieldMaxSectorRatio_zero b v T hf hC μ hZ hSupport]
  change P field ≤ -A field
  by_contra! hFail
  have hField₀ : 0 < field := hField.lt_of_ne (fun h ↦ by subst field; linarith only [hZero, hFail])
  let δ := (P field + A field) / (2 * field)
  have hδ : 0 < δ := div_pos (by linarith) (mul_pos (by norm_num) hField₀)
  let F (t : ℝ) := P t + A t - δ * t
  have hF : Continuous F := (hP.add (continuous_iff_continuousAt.mpr fun t ↦
    (hA t).continuousAt)).sub (continuous_id.const_mul δ)
  have hF₀ : F 0 = 0 := by simpa [F] using hZero
  have hTop : 0 < F field := by
    have hδField : δ * field = (P field + A field) / 2 := by
      dsimp only [δ]
      field_simp [hField₀.ne']
    dsimp only [F]
    rw [hδField]
    linarith
  have hStart : (0 : ℝ) ∈ Icc 0 field := ⟨le_rfl, hField⟩
  obtain ⟨t, ht, hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, hStart⟩ hF.continuousOn
  have ht₀ : 0 < t := ht.1.lt_of_ne (fun he ↦ by
    have h := hMax (show field ∈ Icc 0 field from ⟨hField, le_rfl⟩)
    rw [← he, hF₀] at h
    exact hTop.not_ge h)
  obtain ⟨j, hj, hD⟩ := hDensity t ⟨ht₀, ht.2⟩
  have hZj := interactionPartitionFunction_pos_of_staticFieldSectorRatio_pos b v T (-t) μ j
    (hj ▸ (show 0 < staticFieldMaxSectorRatio b v T f (-t) μ from hQ₀ t))
  let n := canonicalStaticFieldTiltedOccupation (b.withParticles j) v T f (-t)
  have hn : mass t ≤ n := by
    rw [show n = _ from canonicalStaticFieldTiltedOccupation_eq_density
      (b.withParticles j) v T hf hC hZj (-t)]
    exact hD
  let Pj (s : ℝ) := T.val * Real.log (staticFieldSectorRatio b v T f (-s) μ j)
  have hPj (s : ℝ) : Pj s = canonicalStaticFieldPressure (b.withParticles j) v T f (-s) -
      (canonicalFreeEnergy (b.withParticles j) v T - canonicalFreeEnergy b v T +
        μ * ((b.particles : ℝ) - j.val)) :=
    staticFieldSectorRatio_log b v T hf hC (-s) μ j hZ hZj
  have hDeriv : HasDerivAt Pj (-n) t := by
    let _ := isProbabilityMeasure_canonicalLoopMeasure (b.withParticles j) v T hZj
    have h := hasDerivAt_canonicalStaticFieldPressure (b.withParticles j) v T hf hC hZj (-t)
    rw [← integral_staticFieldTiltedLaw (canonicalLoopMeasure (b.withParticles j) v T)
      (measurable_canonicalStaticFieldOccupation _ _ hf)
      (abs_canonicalStaticFieldOccupation_le _ _ hC)] at h
    have h' : HasDerivAt (fun s ↦ canonicalStaticFieldPressure (b.withParticles j) v T f (-s))
        (-n) t := by
      simpa only [n, canonicalStaticFieldTiltedOccupation, canonicalStaticFieldTiltedLaw,
        mul_neg_one, Function.comp_def] using h.comp t (hasDerivAt_id t).neg
    exact (h'.sub_const _).congr_of_eventuallyEq (Eventually.of_forall hPj)
  let Fj (s : ℝ) := Pj s + A s - δ * s
  have hDerivFj : HasDerivAt Fj (-n + mass t - δ) t :=
    (hDeriv.add (hA t)).sub ((hasDerivAt_id t).const_mul δ |>.congr_deriv (by simp))
  have hBranchMax : IsMaxOn Fj (Icc 0 field) t := by
    intro s hs
    have hLe : Pj s ≤ P s := mul_le_mul_of_nonneg_left
      (Real.log_le_log (staticFieldSectorRatio_pos b v T hf hC (-s) μ j hZ hZj)
        (staticFieldSectorRatio_le_max b v T f (-s) μ j)) T.property.le
    have hEq : Pj t = P t := by simp only [Pj, P, Q, hj]
    calc
      Fj s ≤ F s := sub_le_sub_right (add_le_add_left hLe _) _
      _ ≤ F t := hMax hs
      _ = Fj t := by simp only [F, Fj, hEq]
  have hTangent : 0 - t ∈ posTangentConeAt (Icc 0 field) t :=
    sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc 0 field).segment_subset ht hStart)
  have hSign := hBranchMax.isLocalMaxOn.hasFDerivWithinAt_nonpos
    hDerivFj.hasFDerivAt.hasFDerivWithinAt hTangent
  change (0 - t) * (-n + mass t - δ) ≤ 0 at hSign
  exact (not_lt_of_ge hSign) (mul_pos_of_neg_of_neg (sub_neg.mpr ht₀) (by linarith))

/-- The negative Laplace transform on the physical canonical loop law
inherits the integrated barrier for the full sector maximum. -/
theorem canonicalStaticField_laplace_le_neg_integral_activeDensity
    (b : Box) (v : Interaction) (T : Temperature) {f : Torus b.side → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hZ : 0 < interactionPartitionFunction b v T) (μ : ℝ)
    {field : ℝ} (hField : 0 ≤ field) {mass : ℝ → ℝ} (hMass : Continuous mass)
    (hSupport : ∀ j : Fin (b.particles + 1), canonicalFreeEnergy b v T -
      μ * ((b.particles : ℝ) - j.val) ≤ canonicalFreeEnergy (b.withParticles j) v T)
    (hDensity : ∀ t ∈ Ioc 0 field, ∃ j : Fin (b.particles + 1),
      staticFieldMaxSectorRatio b v T f (-t) μ = staticFieldSectorRatio b v T f (-t) μ j ∧
      mass t ≤ ∫ x, f x * (canonicalStaticFieldCutOneBodyDensity
        (b.withParticles j) v T f (-t) x).toReal) :
    (∫ p, Real.exp ((-field / T.val) * canonicalStaticFieldOccupation b T f p)
      ∂canonicalLoopMeasure b v T) ≤ Real.exp (-(∫ t in 0..field, mass t) / T.val) := by
  let Q := staticFieldMaxSectorRatio b v T f (-field) μ
  have hQ := staticFieldMaxPressure_le_neg_integral_activeDensity b v T hf hC hZ μ
    hField hMass hSupport hDensity
  have hQBound : Q ≤ Real.exp (-(∫ t in 0..field, mass t) / T.val) := by
    apply (Real.log_le_iff_le_exp (staticFieldMaxSectorRatio_pos b v T hf hC (-field) μ hZ)).mp
    rw [le_div_iff₀ T.property, mul_comm]
    exact hQ
  refine (staticFieldSectorRatio_le_max b v T f (-field) μ (Fin.last b.particles)).trans hQBound |>.trans' ?_
  unfold staticFieldSectorRatio
  change _ ≤ Real.exp (μ * ((b.particles : ℝ) - b.particles) / T.val) *
    ((canonicalStaticFieldLoopMeasure b v T f (-field)) univ).toReal / interactionPartitionFunction b v T
  rw [canonicalStaticFieldLoopMeasure_univ b v T hf hC hZ]
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  have hR := staticFieldPartitionRatio_pos (canonicalLoopMeasure b v T)
    (measurable_canonicalStaticFieldOccupation b T hf) (abs_canonicalStaticFieldOccupation_le b T hC)
    (-field / T.val)
  rw [ENNReal.toReal_ofReal (mul_pos hZ hR).le]
  change _ ≤ Real.exp (μ * ((b.particles : ℝ) - b.particles) / T.val) *
    (interactionPartitionFunction b v T * _) / interactionPartitionFunction b v T
  rw [sub_self, mul_zero, zero_div, Real.exp_zero, one_mul, mul_div_cancel_left₀ _ hZ.ne']
  exact le_rfl

/-- A physical quarter-cell field admits an active sector with the stated
lower density. The field strength is `ε / radius²`. -/
def sparseProbeQuarterActiveDensity (b : Box) (v : Interaction) (T : Temperature)
    {m : ℕ} (S : Finset (Child m)) (ε μ density : ℝ) : Prop :=
  let radius := torusMeshWidth b.side m
  let inner := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
  let f := inner.indicator (fun _ ↦ (1 : ℝ))
  let field := ε / radius ^ 2
  ∃ j : Fin (b.particles + 1),
    staticFieldMaxSectorRatio b v T f (-field) μ = staticFieldSectorRatio b v T f (-field) μ j ∧
    density * (volume : Measure (Torus b.side)).real inner ≤ ∫ x, f x *
      (canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T f (-field) x).toReal

/-- At the chosen coupling, one active sector suffices for the quarter-cell
pressure barrier in the growing inverse-temperature regime. -/
theorem sparseProbeQuarter_pressureBarrier
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {m : ℕ} (hm : 0 < m) (S : Finset (Child m)) {ε : ℝ} (hε : 0 ≤ ε) (μ density : ℝ)
    (hSupport : ∀ j : Fin (b.particles + 1), canonicalFreeEnergy b v T -
      μ * ((b.particles : ℝ) - j.val) ≤ canonicalFreeEnergy (b.withParticles j) v T)
    (hDensity : sparseProbeQuarterActiveDensity b v T S ε μ density) :
    let radius := torusMeshWidth b.side m
    let inner := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
    (ε * density / 64) * (S.card : ℝ) * radius ≤
      -canonicalStaticFieldPressure b v T (inner.indicator (fun _ ↦ (1 : ℝ))) (-(ε / radius ^ 2)) := by
  intro radius inner
  let f := inner.indicator (fun _ ↦ (1 : ℝ))
  let field := ε / radius ^ 2
  have hInner : MeasurableSet inner := measurableSet_coldProbeHalfRegion _ _ _ _
  have hf : Measurable f := measurable_const.indicator hInner
  have hBound (x : Torus b.side) : |f x| ≤ 1 := by
    by_cases hx : x ∈ inner <;> simp [f, hx]
  obtain ⟨j, hj, hMass⟩ := hDensity
  have h := canonicalStaticFieldPressure_le_of_activeDensity b v T hf hBound hZ
    (div_nonneg hε (sq_nonneg radius)) μ j hj (hSupport j) _ hMass
  refine (le_of_eq ?_).trans (by simpa only [neg_neg, neg_mul] using neg_le_neg h)
  have hr : 0 < radius := div_pos b.side.property (Nat.cast_pos.mpr hm)
  change _ = field * (density * (volume : Measure (Torus b.side)).real inner)
  rw [volume_real_coldProbeQuarterCells b.side hm S]
  change _ = ε / radius ^ 2 * (density * ((S.card : ℝ) * (radius / 4) ^ 3))
  field_simp [hr.ne']
  ring

/-- With inverse temperature diverging, the physical count in the trimmed
half-cells has an exponential lower tail. At each fixed nominal side the
estimate is uniform in the rounded sides and applies to each probe family
for which a supporting line and an active quarter-cell density are available. -/
theorem exists_eventually_canonicalCutLaw_sparseCount_lowerTail_growingInverseTemperature
    {ι : Type*} {F : Filter ι} (B : ι → Box) (a : ι → {a : ℝ // 0 < a}) (T : ι → Temperature)
    (hβ : Tendsto (fun i ↦ (T i).val⁻¹) F atTop)
    (hZ : ∀ᶠ i in F, 0 < interactionPartitionFunction (B i) (.hardSphere (a i)) (T i))
    {densityBound round ε density : ℝ} (hDensityBound : 0 ≤ densityBound) (_hRound : 0 < round)
    (hRefDensity : ∀ᶠ i in F, (B i).density ≤ densityBound) (hε : 0 < ε) (hDensity : 0 < density) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun nominal : ℝ ↦ Real.exp (-(c * nominal ^ 3))) atTop (𝓝 0) ∧
      ∀ nominal > 0, ∀ᶠ i in F, ∀ {m : ℕ}, 0 < m → ∀ (S : Finset (Child m)) (μ : ℝ),
      let b := B i
      let v := Interaction.hardSphere (a i)
      let T' := T i
      let radius := torusMeshWidth b.side m
      let U := ⋃ j ∈ S, torusTrimmedMeshCell b.side j (1 / 4)
      radius ∈ Icc nominal (round * nominal) →
      (∀ j : Fin (b.particles + 1), canonicalFreeEnergy b v T' -
        μ * ((b.particles : ℝ) - j.val) ≤ canonicalFreeEnergy (b.withParticles j) v T') →
      sparseProbeQuarterActiveDensity b v T' S ε μ density →
      canonicalCutLaw b v T' {X | cutProbeCount b U X ≤ (S.card : ℝ) * (c * radius ^ 3)} ≤
        ENNReal.ofReal (Real.exp (-(c * nominal ^ 3))) ^ S.card := by
  obtain ⟨C, hC, hLaplace⟩ := exists_canonicalColdTrimmedLaplace_of_staticPressure
  let γ := ε * density / 64
  let c := γ / (4 * (ε + C))
  have hγ : 0 < γ := div_pos (mul_pos hε hDensity) (by norm_num)
  have hc : 0 < c := div_pos hγ (mul_pos (by norm_num) (add_pos hε hC))
  have hRate : Tendsto (fun nominal : ℝ ↦ c * nominal ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).const_mul_atTop hc
  refine ⟨c, hc, Real.tendsto_exp_neg_atTop_nhds_zero.comp hRate, ?_⟩
  intro nominal hNominal
  have hT : Tendsto (fun i ↦ (T i).val) F (𝓝 0) := by
    simpa only [Function.comp_def, inv_inv] using tendsto_inv_atTop_zero.comp hβ
  have hThermal : Tendsto (fun i ↦ (T i).val * densityBound * (round * nominal) ^ 2) F (𝓝 0) := by
    simpa only [zero_mul] using (hT.mul_const densityBound).mul_const ((round * nominal) ^ 2)
  filter_upwards [hZ, hRefDensity, (tendsto_order.1 hThermal).2 (4 * γ) (by positivity)]
    with i hiZ hiDensity hiThermal
  intro m hm S μ b v T' radius U hWidth hSupport hActive
  have hr : 0 < radius := hNominal.trans_le hWidth.1
  have hDensity' : (b.particles : ℝ) / b.side.val ^ 3 ≤ densityBound := hiDensity
  have hLoss : T'.val * ((b.particles : ℝ) / b.side.val ^ 3) * radius ^ 2 ≤ 4 * γ := calc
    _ ≤ T'.val * densityBound * radius ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDensity' T'.property.le) (sq_nonneg _)
    _ ≤ T'.val * densityBound * (round * nominal) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hWidth.2 _) (mul_nonneg T'.property.le hDensityBound)
    _ ≤ 4 * γ := hiThermal.le
  have hBarrier := sparseProbeQuarter_pressureBarrier b v T' hiZ hm S hε.le μ density hSupport hActive
  obtain ⟨η, hηm, hη, hSupportη, hMoment⟩ := hLaplace b (a i) T' hiZ hm S hε hLoss hBarrier
  have hTwice : γ / (2 * (ε + C)) = 2 * c := by
    dsimp only [c]
    field_simp [(add_pos hε hC).ne']; ring
  have hTail := canonicalCutLaw_coldProbeCount_lowerTail b T' (.hardSphere (a i)) hiZ hηm hη hSupportη
    ((S.card : ℝ) * (c * radius ^ 3)) ((S.card : ℝ) * (γ / (2 * (ε + C)) * radius ^ 3))
    (by simpa only [radius, neg_mul] using hMoment)
  rw [hTwice] at hTail
  refine hTail.trans ?_
  rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
  apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hCube := pow_le_pow_left₀ hNominal.le hWidth.1 (3 : ℕ)
  have hScale := mul_le_mul_of_nonneg_left hCube (mul_nonneg (Nat.cast_nonneg S.card) hc.le)
  linarith only [hScale]

end
end BoseEinstein
