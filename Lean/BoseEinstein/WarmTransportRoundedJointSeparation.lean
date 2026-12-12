import BoseEinstein.WarmTransportCloseSparseCut
import BoseEinstein.ColdNativeOrderedPressureFromCoarse
import BoseEinstein.WarmTransportRoundedSeparation

/-! The marked warm close-pair tail on rounded periodic witnesses. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal Topology

open private coldCutSectorFugacityRatio_removed_eq from BoseEinstein.ColdNativePhysicalPositiveCut
open private measurableSet_warmTransportOpenSiteBall from BoseEinstein.WarmTransportCanonicalSiteProbability

noncomputable section

/-- The marked warm phase bound for a prescribed periodic mesh list. -/
def warmTransportMeshPhaseTail (b : Box) (v : Interaction) (T : Temperature)
    {m : ℕ} (S : Finset (Child m)) (clearance : ℝ) (p : ℝ≥0∞) : Prop :=
  ∀ (α : Icc (0 : ℝ) 1) (phase : Time),
  canonicalMarkedLoopMeasure b v T α {z | ∀ i ∈ S, canonicalPhaseClosePair b phase
    (warmTransportOpenSiteBall b (torusMeshWidth b.side m) (torusMeshCenter b.side i))
    clearance (canonicalLoopHalfPath b T false z.1)} ≤ p ^ S.card

set_option maxHeartbeats 2100000 in
/-- On the actual rounded warm witnesses the enlarged sparse static pressure
gives the simultaneous close-pair tail for each phase. The clock, all bath
sector comparisons and the clearance scale follow from the ordered warm limits. -/
theorem eventually_roundedWarmJointPhaseSeparation_of_sparsePressure
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) (ζ : ℝ) {gain mass : ℝ} (hGain : 0 < gain) (hMass : 0 ≤ mass)
    {p : ℝ≥0∞} (hp : 0 < p)
    {coarseMultiplier : ℝ}
    (hPressure : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ μ _ S ↦ coldNativeUpperSparsePressureBound b w τ S gain μ mass) coarseMultiplier) :
    EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ _ _ S ↦ warmTransportMeshPhaseTail b w τ S (w.scatteringLength ^ (1 / 16 : ℝ)) p) coarseMultiplier := by
  let β := (idealTemperature 1 * θ)⁻¹
  have hβ : 0 < β := inv_pos.mpr (mul_pos (idealTemperature_pos one_pos) hθ)
  let t := β / 16
  have ht : 0 < t := by dsimp only [t]; positivity
  have hTemp := (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).1
  have hTempLower : ∀ᶠ i in atTop, β / 2 < (densityDilationTemperature (hρ i) (T i)).val⁻¹ :=
    hTemp.eventually_const_lt (half_lt_self hβ)
  let u (i : ℕ) := (v.densityDilation (hρ i)).scatteringLength
  have hu : Tendsto u atTop (𝓝[>] 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun i ↦ (v.densityDilation (hρ i)).scatteringLength_pos⟩
    simpa only [u, Interaction.scatteringLength_densityDilation, zero_mul, Function.comp_apply] using
      h.mul_const v.scatteringLength
  have hμ : ∀ᶠ i in atTop, 108 / rescaledKineticCoefficient * u i ≤ 1 := by
    have h := (hu.mono_right nhdsWithin_le_nhds).const_mul (108 / rescaledKineticCoefficient)
    rw [mul_zero] at h
    exact (h.eventually_lt_const zero_lt_one).mono (fun _ hi ↦ hi.le)
  have hHealing := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  have hSupport := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  let C := 1 + Real.exp 1 * (sparseTorusEnvelopeWeight *
    (((54 : ℝ≥0∞) * ENNReal.ofReal ((Real.pi / 2) ^ ζ)) * ENNReal.ofReal (2 ^ ζ))).toReal
  have hC : 0 < C := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg)
  obtain ⟨c, hc, hSmall⟩ := exists_sparseEnvelopeCutSmallness hC.le hGain
  unfold EventuallyColdRoundedWitnesses at hPressure ⊢
  filter_upwards [hPressure, eventually_ge_atTop (2 : ℝ)] with nominal hPressure hNominal
  let Rmax := (base : ℝ) * nominal
  let cut := c * min 1 ((β / 2) / Rmax ^ 2)
  have hRmax : 0 < Rmax := mul_pos (Nat.cast_pos.mpr hBase) (lt_of_lt_of_le (by norm_num) hNominal)
  have hCut : 0 < cut := mul_pos hc (lt_min one_pos (div_pos (half_pos hβ) (sq_pos_of_pos hRmax)))
  have hTail := hu.eventually (exists_eventually_warmTransportPhaseClosePairs_le_of_shiftedCut
    (Rmax := Rmax) ht hCut hMass hp)
  have hK := hHealing.eventually_ge_atTop ((Real.pi / 2) * Rmax)
  filter_upwards [hPressure, hTempLower, hμ, hPart, hSupport, hTail, hK] with i hiPressure hiTemp hiμ hiPart hiSupport hiTail hiK
  let K := densityDilationHealingLength v (hρ i)
  let sideMin := max 1 (max (4 * K) (Real.sqrt (16 * t)))
  have hSide := (tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  filter_upwards [hiPressure, hiPart, hiSupport, hSide.eventually_gt_atTop sideMin]
    with box hbPressure hbPart hbSupport hbSide
  intro B w τ K' mesh m r n N V hV hValid
  let μ := 108 / rescaledKineticCoefficient * w.scatteringLength
  let S := subperiodWitnessSites V hValid
  let z (i : S) := torusMeshCenter B.side i.val
  have hM : m = n * N := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hm : 0 < m := mesh.siteCount_pos hBase
  have hRounded : r ∈ Ico nominal Rmax := by
    change torusMeshWidth B.side mesh.siteCount ∈ _
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem
  have hr₂ : 2 ≤ r := hNominal.trans hRounded.1
  have hr : 0 < r := lt_of_lt_of_le (by norm_num) hr₂
  have hWide : (Real.pi / 2) * r ≤ K' :=
    (mul_le_mul_of_nonneg_left hRounded.2.le (by positivity)).trans hiK
  have hSide₁ : 1 ≤ B.side.val := (le_max_left _ _).trans hbSide.le
  have hSideK : 4 * K' < B.side.val := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hbSide
  have hHeatSide : 16 * t ≤ B.side.val ^ 2 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ 16 * t)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans ((le_max_right _ _).trans hbSide.le)) 2
  have hClock : t + t < τ.val⁻¹ / 2 := by
    change β / 2 < τ.val⁻¹ at hiTemp
    dsimp only [t]
    linarith only [hiTemp, hβ]
  have hZ : 0 < interactionPartitionFunction B w τ := (hbPart 0 (Nat.zero_le _)).2.1
  have hBath (j : ℕ) (hj : j ≤ B.particles) : 0 < interactionPartitionFunction (B.withParticles j) w τ := by
    have h := (hbPart (B.particles - j) (Nat.sub_le _ _)).1
    rwa [Nat.sub_sub_self hj] at h
  have hSupp (j : ℕ) (hj : j ≤ B.particles) :
      canonicalFreeEnergy B w τ - μ * ((B.particles : ℝ) - j) ≤ canonicalFreeEnergy (B.withParticles j) w τ := by
    have h := hbSupport (B.particles - j) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj, Nat.cast_sub hj] at h
  have hCard : S.card = V.card := card_subperiodWitnessSites V hValid
  have hS : S.Nonempty := Finset.card_pos.mp (hCard ▸ Finset.card_pos.mpr hV.1)
  let : Nonempty S := hS.coe_sort
  have hGrowth : SparseTorusGrowth B.side z r K' 54 ζ :=
    sparseTorusGrowth_subperiodWitnessSites B.side hm hM V hV hValid
  obtain ⟨D, _, hD, hDEq⟩ := exists_sparseSmoothEnvelopeUniformCap B.side z hr hWide hSideK (by norm_num) hGrowth
  rw [hDEq] at hD
  have hBroad : ∀ x, sparseTorusEnvelopeReal B.side ((Real.pi / 2) * r) z x ≤ C / Real.exp 1 := hD
  have hP := hbPressure mesh V hV hValid
  refine hiTail B w τ μ hiμ hSide₁ hHeatSide hClock hZ hBath hm hr₂ hRounded.2.le S ?_
  intro _radius k hk charge hCharge
  have hRatio : (β / 2) / Rmax ^ 2 ≤ τ.val⁻¹ / r ^ 2 :=
    (div_le_div_of_nonneg_left (half_pos hβ).le (sq_pos_of_pos hr)
      (pow_le_pow_left₀ hr.le hRounded.2.le _)).trans
      (div_le_div_of_nonneg_right hiTemp.le (sq_nonneg r))
  have hTime : charge ≤ c * min 1 (τ.val⁻¹ / r ^ 2) := hCharge.2.trans
    (mul_le_mul_of_nonneg_left (min_le_min le_rfl hRatio) hc.le)
  rw [← coldCutSectorFugacityRatio_removed_eq B w τ μ hk]
  exact canonicalCut_sparseEnvelope_le_sparsePressure B w τ hZ hBath μ hSupp z hr hC hGain hCharge.1 hBroad
    (sparseEnvelopeCutCost_le_half τ hr hC.le hGain hCharge.1 hc.le hSmall hTime) hP (Nat.sub_le _ _)

/-- For bounded-size families the ordered warm tail holds for both
interactions using the local Gibbs energy bound alone. -/
theorem eventually_roundedWarmJointPhaseSeparation_of_card_le
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 1 < base) (J : ℕ) {p : ℝ≥0∞} (hp : 0 < p) (hp₁ : p ≤ 1) :
    ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let B := scaledBox (hρ i) box
      let w := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      ∀ (L : ℝ) (mesh : RoundedCondensateMesh (base : ℝ) L nominal B.side.val)
        (S : Finset (Child mesh.siteCount)), S.card ≤ J →
        warmTransportMeshPhaseTail B w τ S (w.scatteringLength ^ (1 / 16 : ℝ)) p := by
  have hPowFin : p ^ J ≠ ∞ := ENNReal.pow_ne_top (ne_of_lt (hp₁.trans_lt ENNReal.one_lt_top))
  have hε : 0 < (p ^ J).toReal := ENNReal.toReal_pos (ENNReal.pow_pos hp _).ne' hPowFin
  have hTail := eventually_roundedWarmPhaseSeparation v ρ T hρ hρ₀ hθ hθ₁ hWarm hBase hε
  have hZ := (eventually_volumeThenDilute ρ).1
    (eventually_scaledBox_partition_pos_volumeThenDilute v ρ hρ T hρ₀)
  filter_upwards [hTail] with nominal hn
  filter_upwards [hn, hZ] with i hi hiZ
  filter_upwards [hi, hiZ] with box hb hbZ
  intro B w τ L mesh S hCard α phase
  let r := torusMeshWidth B.side mesh.siteCount
  let clearance := w.scatteringLength ^ (1 / 16 : ℝ)
  let ν := canonicalLoopMeasure B w τ
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_canonicalLoopMeasure B w τ hbZ
  let _ : IsProbabilityMeasure (MarkedSegment.markLaw α : Measure (Fin B.particles → Bool)) := by
    unfold MarkedSegment.markLaw
    infer_instance
  let μ := canonicalMarkedLoopMeasure B w τ α
  let _ : IsProbabilityMeasure μ := by unfold μ canonicalMarkedLoopMeasure; infer_instance
  by_cases hS : S.Nonempty
  · obtain ⟨i, hi⟩ := hS
    let x := torusMeshCenter B.side i
    let E (u : Time) : Set (CanonicalLoopSample B) := {s | canonicalPhaseClosePair B u
      (warmTransportOpenSiteBall B r x) clearance (canonicalLoopHalfPath B τ false s)}
    have hE (u : Time) : MeasurableSet (E u) := (measurable_canonicalLoopHalfPath B τ false)
      (measurableSet_canonicalPhaseClosePair B u (measurableSet_warmTransportOpenSiteBall B r x) clearance)
    have hPres : MeasurePreserving (Prod.fst : CanonicalMarkedLoopSample B → CanonicalLoopSample B) μ ν :=
      measurePreserving_fst
    have hSame : ν (E phase) = ν (E 0) :=
      (measure_warmTransportHalfClosePair_eq_cutLaw B w τ hbZ r clearance x phase).trans
        (measure_warmTransportHalfClosePair_eq_cutLaw B w τ hbZ r clearance x 0).symm
    have hOne : ν {s | WarmTransportHalfSeparationFail B τ r clearance x s} ≤ p ^ J := by
      have hBound := hb L mesh i
      have hFinite : ν {s | WarmTransportHalfSeparationFail B τ r clearance x s} ≠ ∞ := measure_ne_top _ _
      exact (ENNReal.toReal_le_toReal hFinite hPowFin).mp hBound
    change μ {z | ∀ j ∈ S, canonicalPhaseClosePair B phase
      (warmTransportOpenSiteBall B r (torusMeshCenter B.side j)) clearance
      (canonicalLoopHalfPath B τ false z.1)} ≤ p ^ S.card
    calc
      _ ≤ μ (Prod.fst ⁻¹' E phase) := by
        apply measure_mono
        intro z hz
        exact hz i hi
      _ = ν (E phase) := hPres.measure_preimage (hE phase).nullMeasurableSet
      _ = ν (E 0) := hSame
      _ ≤ ν {s | WarmTransportHalfSeparationFail B τ r clearance x s} := measure_mono (fun _ h ↦ Or.inl h)
      _ ≤ p ^ J := hOne
      _ ≤ p ^ S.card := pow_le_pow_right_of_le_one' hp₁ hCard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    change μ _ ≤ _
    simp

end
end BoseEinstein
