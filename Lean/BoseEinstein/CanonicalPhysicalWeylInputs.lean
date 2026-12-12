import BoseEinstein.CanonicalPhysicalWeylLimit
import BoseEinstein.CanonicalTerminalShortCycleThermodynamic
import BoseEinstein.LocalEquilibriumEntropyDefect
import BoseEinstein.TrialUpperOriginalCanonical

/-! Gibbs energy and entropy inputs from the sharp physical canonical upper bound. -/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal Topology

open private hardSphereDomain_nonempty_of_partition_pos from BoseEinstein.CanonicalObservationTrace
open private freeEnergyLowerMagnitude thermalSideFactor from BoseEinstein.CuttingTilingBounds
open private idealContinuumLogPressure_nonneg from BoseEinstein.LocalEquilibriumEntropyDefect
open private tendsto_volumeThenDilute_fst from BoseEinstein.CanonicalTerminalShortCycleThermodynamic

noncomputable section

/-- The native canonical Gibbs free energy in the manuscript's kinetic units. -/
theorem canonicalPhysicalSectorTrial_rescaledFreeEnergy_eq (b : Box) (v : Interaction) {β : ℝ} (hβ : 0 < β) :
    let T : Temperature := ⟨(β * rescaledKineticCoefficient)⁻¹,
      inv_pos.2 (mul_pos hβ rescaledKineticCoefficient_pos)⟩
    ∀ hZ : 0 < interactionPartitionFunction b v T,
      (canonicalPhysicalSectorTrial b v T hZ).asFockTrial.rescaledFreeEnergy hβ =
        rescaledKineticCoefficient * canonicalFreeEnergy b v T := by
  intro T hZ
  rw [SectorSpectralTrial.asFockTrial_rescaledFreeEnergy]
  cases v with
  | bounded w =>
    exact congrArg (rescaledKineticCoefficient * ·) (canonicalBoundedSectorTrial_energy_sub_entropy b w T)
  | hardSphere a =>
    exact congrArg (rescaledKineticCoefficient * ·) (canonicalHardSphereSectorTrial_energy_sub_entropy b a T hZ)

set_option maxHeartbeats 950000 in
/-- The sharp free-energy upper bound controls the physical massive
entropy defect in energy units and the energy above kinetic at all
inverse temperatures bounded away from zero. -/
theorem exists_canonicalPhysicalSectorTrial_defect_energy_le {β₀ D F : ℝ}
    (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (hF : 0 ≤ F) :
    ∃ C > (0 : ℝ), ∀ (b : Box) (v : Interaction) {β u : ℝ} (hβ : β₀ ≤ β),
      0 < u → u ≤ 1 → u ^ (-(1 / 2 : ℝ)) ≤ b.side.val → b.density ≤ D →
      let T : Temperature := ⟨(β * rescaledKineticCoefficient)⁻¹,
        inv_pos.2 (mul_pos (hβ₀.trans_le hβ) rescaledKineticCoefficient_pos)⟩
      rescaledKineticCoefficient * canonicalSpecificFreeEnergy b v T + idealContinuumLogPressure β / β ≤ F * u →
      ∀ hZ : 0 < interactionPartitionFunction b v T,
        let s := (canonicalPhysicalSectorTrial b v T hZ).asFockTrial
        let m := u ^ (5 / 4 : ℝ)
        0 ≤ s.massiveReferenceDefect β m ∧ 0 ≤ s.rescaledEnergyAboveKinetic ∧
        s.massiveReferenceDefect β m + s.rescaledEnergyAboveKinetic ≤ C * u * b.volume := by
  obtain ⟨C, hC, hBound⟩ := exists_localEquilibrium_defect_add_interaction_le hβ₀ hD hF
  refine ⟨C, hC, ?_⟩
  intro b v β u hβ hu hu₁ hL hN T hUp hZ
  let s := canonicalPhysicalSectorTrial b v T hZ
  have hFree := canonicalPhysicalSectorTrial_rescaledFreeEnergy_eq b v (hβ₀.trans_le hβ) hZ
  have hInput : s.asFockTrial.rescaledFreeEnergy (hβ₀.trans_le hβ) / b.side.val ^ 3 +
      idealContinuumLogPressure β / β ≤ F * u := by
    rw [hFree]
    simpa only [canonicalSpecificFreeEnergy, Box.volume, mul_div_assoc] using hUp
  exact hBound b.side v s.asFockTrial hβ hu hu₁ hL s.asFockTrial_weightedSectorEnergy_summable
    (by simpa only [s.asFockTrial_meanParticles, Box.density, Box.volume] using hN) hInput

private theorem canonicalPhysicalSectorTrial_partition_pos_at_other_temperature
    (b : Box) (v : Interaction) (T S : Temperature) (hZ : 0 < interactionPartitionFunction b v T) :
    0 < interactionPartitionFunction b v S := by
  cases v with
  | bounded w => exact boundedPartitionFunction_pos b w S
  | hardSphere a =>
    let _ := hardSphereL2_nontrivial_of_domain_nonempty b (hardSphereDomain_nonempty_of_partition_pos b a T hZ)
    exact hardSpherePartitionFunction_pos b a S

set_option maxHeartbeats 1100000 in
/-- The same upper bound and the ideal fugacity lower bound supply the
two-temperature estimate for the actual canonical Gibbs energy. -/
theorem exists_canonicalPhysicalSectorTrial_twoTemperature_le {β₀ D F : ℝ}
    (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (hF : 0 ≤ F) :
    ∃ C > (0 : ℝ), ∀ (b : Box) (v : Interaction) {β u : ℝ} (hβ : β₀ ≤ β),
      0 < u → u ≤ 1 → 1 ≤ b.side.val → b.density ≤ D →
      let T : Temperature := ⟨(β * rescaledKineticCoefficient)⁻¹,
        inv_pos.2 (mul_pos (hβ₀.trans_le hβ) rescaledKineticCoefficient_pos)⟩
      rescaledKineticCoefficient * canonicalSpecificFreeEnergy b v T + idealContinuumLogPressure β / β ≤ F * u →
      0 < interactionPartitionFunction b v T →
      (2 * canonicalFreeEnergy b v T - canonicalFreeEnergy b v (doubleTemperature T)) / b.volume ≤ C := by
  let c := rescaledKineticCoefficient
  have hc : 0 < c := rescaledKineticCoefficient_pos
  let Tmax : Temperature := doubleTemperature ⟨(β₀ * c)⁻¹, inv_pos.2 (mul_pos hβ₀ hc)⟩
  let C := 2 * (F / c) + freeEnergyLowerMagnitude Tmax D + 1
  have hMag₀ : 0 ≤ freeEnergyLowerMagnitude Tmax D := by
    unfold freeEnergyLowerMagnitude thermalSideFactor
    exact mul_nonneg Tmax.property.le (add_nonneg (mul_nonneg hD (Real.log_nonneg (by norm_num))) (by positivity))
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro b v β u hβ hu hu₁ hL hN T hUp hZ
  have hβ' := hβ₀.trans_le hβ
  have hMax : (doubleTemperature T).val ≤ Tmax.val := by
    change 2 * (β * c)⁻¹ ≤ 2 * (β₀ * c)⁻¹
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hβ₀ hc)
      (mul_le_mul_of_nonneg_right hβ hc.le)) (by norm_num)
  have hMag : freeEnergyLowerMagnitude (doubleTemperature T) D ≤ freeEnergyLowerMagnitude Tmax D := by
    have hTmax₀ : 0 ≤ Tmax.val := Tmax.property.le
    unfold freeEnergyLowerMagnitude thermalSideFactor
    gcongr
  have hCount : (b.particles : ℝ) ≤ D * b.volume := (div_le_iff₀ b.volume_pos).1 hN
  have hLow := canonicalFreeEnergy_ge_fugacity_volume_bound b v (doubleTemperature T) hL hCount
    (canonicalPhysicalSectorTrial_partition_pos_at_other_temperature b v T (doubleTemperature T) hZ)
  have hLow' : -freeEnergyLowerMagnitude Tmax D ≤ canonicalFreeEnergy b v (doubleTemperature T) / b.volume :=
    (le_div_iff₀ b.volume_pos).2 (by simpa only [neg_mul] using
      (neg_le_neg (mul_le_mul_of_nonneg_right hMag b.volume_pos.le)).trans hLow)
  have hUp' : canonicalFreeEnergy b v T / b.volume ≤ F / c := (le_div_iff₀ hc).2 (by
    have hP := div_nonneg (idealContinuumLogPressure_nonneg hβ'.le) hβ'.le
    have hU := mul_le_mul_of_nonneg_left hu₁ hF
    change c * (canonicalFreeEnergy b v T / b.volume) + idealContinuumLogPressure β / β ≤ F * u at hUp
    rw [mul_comm]
    linarith only [hUp, hP, hU])
  rw [sub_div, mul_div_assoc]
  unfold C
  linarith only [hUp', hLow']

/-- The density-one boxes grow without bound in the successive limits. -/
theorem tendsto_scaledBox_side_volumeThenDilute {ι : Type*} (l : Filter ι) (ρ : ι → ℝ)
    (hρ : ∀ i, 0 < ρ i) :
    Tendsto (fun p : ι × Box ↦ (scaledBox (hρ p.1) p.2).side.val) (volumeThenDilute l ρ) atTop := by
  apply tendsto_atTop.2
  intro R
  exact (eventually_volumeThenDilute ρ).2 (Eventually.of_forall fun i ↦
    (tendsto_atTop.1 ((tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i)))) R)

/-- The rescaled physical particle density tends to one in the successive limits. -/
theorem tendsto_scaledBox_density_volumeThenDilute {ι : Type*} (l : Filter ι) (ρ : ι → ℝ)
    (hρ : ∀ i, 0 < ρ i) :
    Tendsto (fun p : ι × Box ↦ (scaledBox (hρ p.1) p.2).density) (volumeThenDilute l ρ) (𝓝 1) := by
  apply tendsto_def.2
  intro s hs
  exact (eventually_volumeThenDilute ρ).2 (Eventually.of_forall fun i ↦
    ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually hs)

/-- Positive canonical Gibbs sectors are eventual in the same physical
box filter, including the hard-sphere interaction. -/
theorem eventually_scaledBox_partition_pos_volumeThenDilute {ι : Type*} {l : Filter ι}
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature)
    (hρ₀ : Tendsto ρ l (𝓝 0)) :
    ∀ᶠ p in volumeThenDilute l ρ, 0 < interactionPartitionFunction (scaledBox (hρ p.1) p.2)
      (v.densityDilation (hρ p.1)) (densityDilationTemperature (hρ p.1) (T p.1)) := by
  apply (eventually_volumeThenDilute ρ).2
  filter_upwards [eventually_hardSphere_admissible v ρ hρ₀] with i hi
  filter_upwards [hi] with B hB
  let s := densityDilationScale (hρ i)
  let A := canonicalKineticDilationAmplitude s
  have hEq := interactionPartitionFunction_canonicalDilation B v (T i) s
  change interactionPartitionFunction (canonicalDilationBox B s) (v.densityDilation (hρ i))
    ⟨A.val * (T i).val, mul_pos A.property (T i).property⟩ =
      interactionPartitionFunction B v (T i) at hEq
  rw [canonicalDilationBox_density B (hρ i),
    ← show densityDilationTemperature (hρ i) (T i) = ⟨A.val * (T i).val, mul_pos A.property (T i).property⟩ from
      Subtype.ext (densityDilationTemperature_val (hρ i) (T i))] at hEq
  rw [hEq]
  cases v with
  | bounded w => exact boundedPartitionFunction_pos B w (T i)
  | hardSphere a =>
    let _ := hardSphereL2_nontrivial_of_domain_nonempty B (hB a rfl)
    exact hardSpherePartitionFunction_pos B a (T i)

/-- The physical canonical upper bound supplies the box size, dilute
scale, density, and free-energy hypotheses in the successive limit. -/
theorem eventually_canonicalPhysicalWeyl_freeEnergy_inputs {ι : Type*} {l : Filter ι}
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature)
    (hρ₀ : Tendsto ρ l (𝓝 0)) {β₀ b₀ : ℝ} (hβ₀ : 0 < β₀)
    (hβ : ∀ᶠ i in l, β₀ ≤ scaledInverseTemperature (ρ i) (T i))
    (hb : Tendsto (fun i ↦ zetaThreeHalves * (scaledInverseTemperature (ρ i) (T i)) ^ (-(3 / 2 : ℝ))) l (𝓝 b₀))
    (hb₀ : b₀ < 1) :
    ∀ᶠ p in volumeThenDilute l ρ,
      let β := scaledInverseTemperature (ρ p.1) (T p.1)
      let u := (ρ p.1) ^ (1 / 3 : ℝ) * v.scatteringLength
      let B := scaledBox (hρ p.1) p.2
      β₀ ≤ β ∧ 0 < u ∧ u ≤ 1 ∧ u ^ (-(1 / 2 : ℝ)) ≤ B.side.val ∧ B.density ≤ 2 ∧
      rescaledKineticCoefficient * canonicalSpecificFreeEnergy B (v.densityDilation (hρ p.1))
        (densityDilationTemperature (hρ p.1) (T p.1)) + idealContinuumLogPressure β / β ≤ 3 * u := by
  let u (i : ι) := (ρ i) ^ (1 / 3 : ℝ) * v.scatteringLength
  have hu (i : ι) : 0 < u i := mul_pos (Real.rpow_pos_of_pos (hρ i) _) v.scatteringLength_pos
  have hU : Tendsto u l (𝓝 0) := by
    have hPow := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    simpa only [Function.comp_apply, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), zero_mul] using
      hPow.mul_const v.scatteringLength
  have hUp := eventually_trialUpper_original_canonicalFreeEnergy_le v ρ hρ T hρ₀ hβ₀ hβ hb hb₀ 1 one_pos
  apply (eventually_volumeThenDilute ρ).2
  filter_upwards [hUp, hβ, (tendsto_order.1 hU).2 1 zero_lt_one] with i hi hβi hUi
  have hS := ((tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_ge_atTop
    (u i ^ (-(1 / 2 : ℝ)))
  have hN := (tendsto_order.1 ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i)))).2 2 one_lt_two
  filter_upwards [hi, hS, hN] with B hF hL hD
  refine ⟨hβi, hu i, hUi.le, hL, hD.le, ?_⟩
  rw [canonicalSpecificFreeEnergy_densityDilation]
  apply (div_le_iff₀ (hu i)).1
  calc
    _ ≤ localScatteringPolynomial (zetaThreeHalves * scaledInverseTemperature (ρ i) (T i) ^ (-(3 / 2 : ℝ))) 1 + 1 := hF
    _ ≤ 3 := by
      unfold localScatteringPolynomial
      nlinarith only [sq_nonneg (1 - zetaThreeHalves * scaledInverseTemperature (ρ i) (T i) ^ (-(3 / 2 : ℝ)))]

set_option maxHeartbeats 1550000 in
/-- Along any selection of physical boxes respecting the successive
limits, the Gibbs states satisfy the two-temperature energy bound. At
bounded inverse temperature the raw entropy defect is (O(u V)), and
at diverging inverse temperature the physical kinetic density vanishes. -/
theorem canonicalPhysicalWeyl_inputs_from_original_upper {ι κ : Type*} {dilute : Filter ι} {l : Filter κ}
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature)
    (hρ₀ : Tendsto ρ dilute (𝓝 0)) {β₀ b₀ : ℝ} (hβ₀ : 0 < β₀)
    (hβ : ∀ᶠ i in dilute, β₀ ≤ scaledInverseTemperature (ρ i) (T i))
    (hb : Tendsto (fun i ↦ zetaThreeHalves * (scaledInverseTemperature (ρ i) (T i)) ^ (-(3 / 2 : ℝ))) dilute (𝓝 b₀))
    (hb₀ : b₀ < 1) (γ : κ → ι × Box) (hγ : Tendsto γ l (volumeThenDilute dilute ρ)) :
    let i (j : κ) := (γ j).1
    let β (j : κ) := scaledInverseTemperature (ρ (i j)) (T (i j))
    let u (j : κ) := (ρ (i j)) ^ (1 / 3 : ℝ) * v.scatteringLength
    let m (j : κ) := (u j) ^ (5 / 4 : ℝ)
    let B (j : κ) := scaledBox (hρ (i j)) (γ j).2
    let w (j : κ) := v.densityDilation (hρ (i j))
    let τ (j : κ) := densityDilationTemperature (hρ (i j)) (T (i j))
    ∀ (hZ : ∀ j, 0 < interactionPartitionFunction (B j) (w j) (τ j)),
    let s (j : κ) := canonicalPhysicalSectorTrial (B j) (w j) (τ j) (hZ j)
    (∃ C > (0 : ℝ), ∀ᶠ j in l,
      (2 * canonicalFreeEnergy (B j) (w j) (τ j) -
        canonicalFreeEnergy (B j) (w j) (doubleTemperature (τ j))) / (B j).volume ≤ C) ∧
    (∃ C > (0 : ℝ), ∀ᶠ j in l,
      let f := (s j).asFockTrial
      0 ≤ f.massiveReferenceDefect (β j) (m j) ∧ 0 ≤ f.rescaledEnergyAboveKinetic ∧
        f.massiveReferenceDefect (β j) (m j) + f.rescaledEnergyAboveKinetic ≤ C * u j * (B j).volume) ∧
    ((∃ β₁ : ℝ, ∀ᶠ j in l, β j ≤ β₁) →
      ∀ (r : κ → ℝ), (∀ j, 0 < r j) → Tendsto (fun j ↦ u j / (r j) ^ 2) l (𝓝 0) →
      Tendsto (fun j ↦ (ENNReal.ofReal ((s j).asFockTrial.idealEntropyDefect
        (idealModeGap (B j).side (β j) (m j)))).toReal / ((B j).volume * (r j) ^ 2)) l (𝓝 0)) ∧
    (Tendsto β l atTop → Tendsto (fun j ↦ (s j).asFockTrial.modeExpectation
      (fun k ↦ rescaledKineticCoefficient * momentumNorm (B j).side k ^ 2) / (B j).volume) l (𝓝 0)) := by
  intro i β u m B w τ hZ s
  let hβPos (j : κ) : 0 < β j := scaledInverseTemperature_pos (hρ (i j)) (T (i j))
  have hUpos (j : κ) : 0 < u j := mul_pos (Real.rpow_pos_of_pos (hρ (i j)) _) v.scatteringLength_pos
  have hU₀ : Tendsto u l (𝓝 0) := by
    have hρ' := hρ₀.comp ((tendsto_volumeThenDilute_fst dilute ρ).comp hγ)
    have hPow := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ'
    simpa only [Function.comp_apply, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), zero_mul] using
      hPow.mul_const v.scatteringLength
  have hF := hγ.eventually (eventually_canonicalPhysicalWeyl_freeEnergy_inputs v ρ hρ T hρ₀ hβ₀ hβ hb hb₀)
  obtain ⟨Cenergy, hCenergy, hEnergy⟩ := exists_canonicalPhysicalSectorTrial_twoTemperature_le
    (D := 2) (F := 3) hβ₀ (by norm_num) (by norm_num)
  have hBulk : ∀ᶠ j in l, (2 * canonicalFreeEnergy (B j) (w j) (τ j) -
      canonicalFreeEnergy (B j) (w j) (doubleTemperature (τ j))) / (B j).volume ≤ Cenergy := by
    filter_upwards [hF] with j ⟨hβj, huj, hu₁, hLj, hNj, hUpper⟩
    have hHeal : 1 ≤ u j ^ (-(1 / 2 : ℝ)) := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge huj hu₁
        (by norm_num : (-(1 / 2) : ℝ) ≤ 0)
    exact hEnergy (B j) (w j) hβj huj hu₁ (hHeal.trans hLj) hNj hUpper (hZ j)
  obtain ⟨Cdef, hCdef, hDef⟩ := exists_canonicalPhysicalSectorTrial_defect_energy_le
    (D := 2) (F := 3) hβ₀ (by norm_num) (by norm_num)
  have hDefect : ∀ᶠ j in l,
      let F := (s j).asFockTrial
      0 ≤ F.massiveReferenceDefect (β j) (m j) ∧ 0 ≤ F.rescaledEnergyAboveKinetic ∧
        F.massiveReferenceDefect (β j) (m j) + F.rescaledEnergyAboveKinetic ≤ Cdef * u j * (B j).volume := by
    filter_upwards [hF] with j ⟨hβj, huj, hu₁, hLj, hNj, hUpper⟩
    exact hDef (B j) (w j) hβj huj hu₁ hLj hNj hUpper (hZ j)
  refine ⟨⟨Cenergy, hCenergy, hBulk⟩, ⟨Cdef, hCdef, hDefect⟩, ?_, ?_⟩
  · rintro ⟨β₁, hβ₁⟩ r hr hRate
    have hTop : Tendsto (fun j ↦ (Cdef * β₁) * (u j / (r j) ^ 2)) l (𝓝 0) := by
      simpa only [mul_zero] using hRate.const_mul (Cdef * β₁)
    apply squeeze_zero' (Eventually.of_forall fun j ↦ div_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (B j).volume_pos.le (sq_nonneg _))) _ hTop
    filter_upwards [hDefect, hβ₁] with j ⟨hPos, hAbove, hLe⟩ hCap
    let D := (s j).asFockTrial.idealEntropyDefect (idealModeGap (B j).side (β j) (m j))
    have hD : 0 ≤ D := by simpa only [zero_mul] using (le_div_iff₀ (hβPos j)).1 hPos
    have hD' : D ≤ Cdef * u j * (B j).volume * β₁ := by
      have hA := ((le_add_of_nonneg_right hAbove).trans hLe : D / β j ≤ Cdef * u j * (B j).volume)
      exact ((div_le_iff₀ (hβPos j)).1 hA).trans
        (mul_le_mul_of_nonneg_left hCap (mul_nonneg (mul_nonneg hCdef.le (hUpos j).le) (B j).volume_pos.le))
    change (ENNReal.ofReal D).toReal / ((B j).volume * (r j) ^ 2) ≤ _
    rw [ENNReal.toReal_ofReal hD]
    exact (div_le_div_of_nonneg_right hD' (mul_nonneg (B j).volume_pos.le (sq_nonneg _))).trans_eq (by
      field_simp [(B j).volume_pos.ne', (hr j).ne'])
  · intro hCold
    apply tendsto_localEquilibrium_kinetic_density_cold (fun j ↦ (B j).side) w
      (fun j ↦ (s j).asFockTrial) u β hUpos hβPos hU₀ hCold (D := 2) (F := 3) (by norm_num) (by norm_num)
    · exact hF.mono (fun _ hj ↦ hj.2.2.2.1)
    · exact Eventually.of_forall (fun j ↦ (s j).asFockTrial_weightedSectorEnergy_summable)
    · exact hF.mono (fun j hj ↦ by
        simpa only [SectorSpectralTrial.asFockTrial_meanParticles, Box.density, Box.volume] using hj.2.2.2.2.1)
    · exact hF.mono (fun j hj ↦ by
        have hEq := canonicalPhysicalSectorTrial_rescaledFreeEnergy_eq (B j) (w j) (hβPos j) (hZ j)
        change (s j).asFockTrial.rescaledFreeEnergy (hβPos j) = rescaledKineticCoefficient *
          canonicalFreeEnergy (B j) (w j) (τ j) at hEq
        rw [hEq]
        simpa only [canonicalSpecificFreeEnergy, Box.volume, mul_div_assoc] using hj.2.2.2.2.2)


end
end BoseEinstein
