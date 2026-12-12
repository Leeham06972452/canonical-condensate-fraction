import BoseEinstein.CanonicalBoundedTranslationCovariance
import BoseEinstein.CanonicalHardSphereTranslationCovariance
import BoseEinstein.CuttingCanonicalTrial
import BoseEinstein.SharpScatteringErrorAbsorptionFreeEnergy
import BoseEinstein.FockHusimiWeylReplacement

/-!
# Entropy and kinetic energy bounds from the local equilibrium free energy

The massive reference at mass `u^(5/4)` controls the physical entropy
at bounded inverse temperature. Reducing the kinetic coefficient by
one half yields the kinetic energy bound at diverging inverse temperature.
-/

namespace BoseEinstein

open Filter InformationTheory MeasureTheory
open scoped ENNReal Topology

noncomputable section

open private SectorSpectralTrial.asFockTrial_weightedSectorEnergy_eq from
  BoseEinstein.CanonicalHusimiFockLift
open private canonicalBoundedForm_jet from BoseEinstein.CanonicalBoundedTranslationCovariance

@[simp] theorem SectorSpectralTrial.asFockTrial_meanParticles {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) : s.asFockTrial.meanParticles = (b.particles : ℝ) := by
  unfold FockSpectralTrial.meanParticles
  rw [tsum_eq_single b.particles]
  · simp
  · intro n hn
    simp [hn]

theorem SectorSpectralTrial.asFockTrial_rescaledFreeEnergy {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) {β : ℝ} (hβ : 0 < β) :
    s.asFockTrial.rescaledFreeEnergy hβ =
      rescaledKineticCoefficient * (s.energy - (β * rescaledKineticCoefficient)⁻¹ * s.entropy) := by
  change rescaledKineticCoefficient * ((∑' n, s.asFockTrial.weightedSectorEnergy n) -
    (β * rescaledKineticCoefficient)⁻¹ * s.asFockTrial.entropy) = _
  simp only [SectorSpectralTrial.asFockTrial_weightedSectorEnergy_eq, tsum_ite_eq, s.asFockTrial_entropy]

/-- The physical bounded-repulsion Gibbs spectral trial has the exact
partition-trace free energy. -/
theorem canonicalBoundedSectorTrial_energy_sub_entropy (b : Box) (v : BoundedRepulsion)
    (T : Temperature) :
    (canonicalBoundedSectorTrial b v T).energy - T.val * (canonicalBoundedSectorTrial b v T).entropy =
      canonicalFreeEnergy b (.bounded v) T := by
  change (∑' i : BoundedEigenIndex b v, gibbsEnergyWeight (boundedEigenenergy b v) T i *
    quadraticEnergy b (.bounded v) (hilbertJetEquiv b ((canonicalBoundedSectorTrial b v T).state i).val)) -
      T.val * (∑' i : BoundedEigenIndex b v, Real.negMulLog (gibbsEnergyWeight (boundedEigenenergy b v) T i)) = _
  simp only [canonicalBoundedSectorTrial, canonicalBoundedForm_jet, quadraticEnergy_boundedEigenJet]
  exact (energy_sub_entropy_gibbsEnergyWeight (boundedEigenenergy b v) T (boundedEigenenergy_nonneg b v)
    (boundedPartitionFunction_pos b v T) (boundedBoltzmannTrace b v T).1
    (boundedBoltzmannTrace b v (doubleTemperature T)).1).2

/-- The hard-sphere Gibbs spectral trial has the partition-trace free
energy on the boxes with a positive hard-sphere partition function. -/
theorem canonicalHardSphereSectorTrial_energy_sub_entropy (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) :
    (canonicalHardSphereSectorTrial b a T hZ).energy -
      T.val * (canonicalHardSphereSectorTrial b a T hZ).entropy = canonicalFreeEnergy b (.hardSphere a) T := by
  change (∑' i : HardSphereEigenIndex b a, gibbsEnergyWeight (hardSphereEigenenergy b a) T i *
    quadraticEnergy b (.hardSphere a) (hardSphereEigenJet b a i)) -
      T.val * (∑' i : HardSphereEigenIndex b a, Real.negMulLog (gibbsEnergyWeight (hardSphereEigenenergy b a) T i)) = _
  simp only [quadraticEnergy_hardSphereEigenJet]
  exact (energy_sub_entropy_gibbsEnergyWeight (hardSphereEigenenergy b a) T (hardSphereEigenenergy_nonneg b a)
    hZ (hardSphereBoltzmannTrace b a T).1 (hardSphereBoltzmannTrace b a (doubleTemperature T)).1).2

private theorem idealModeGap_pos_of_mass (L : SideLength) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (k : Mode) : 0 < idealModeGap L β m k :=
  mul_pos hβ (add_pos_of_nonneg_of_pos
    (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) hm)

private theorem idealModeGap_eq_affine (L : SideLength) (β m : ℝ) (k : Mode) :
    idealModeGap L β m k = (β * rescaledKineticCoefficient) * momentumNorm L k ^ 2 + β * m := by
  unfold idealModeGap
  ring

/-- The bound on the free energy above the continuum ideal value controls
the sum of the nonnegative massive reference defect and interaction energy. -/
theorem exists_localEquilibrium_defect_add_interaction_le {β₀ D F : ℝ}
    (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (hF : 0 ≤ F) :
    ∃ B > (0 : ℝ), ∀ (L : SideLength) (v : Interaction) (s : FockSpectralTrial L v)
      {u β : ℝ} (hβ : β₀ ≤ β), 0 < u → u ≤ 1 → u ^ (-(1 / 2 : ℝ)) ≤ L.val →
      Summable s.weightedSectorEnergy → s.meanParticles / L.val ^ 3 ≤ D →
      s.rescaledFreeEnergy (hβ₀.trans_le hβ) / L.val ^ 3 + idealContinuumLogPressure β / β ≤ F * u →
      0 ≤ s.massiveReferenceDefect β (u ^ (5 / 4 : ℝ)) ∧
      0 ≤ s.rescaledEnergyAboveKinetic ∧
      s.massiveReferenceDefect β (u ^ (5 / 4 : ℝ)) + s.rescaledEnergyAboveKinetic ≤ B * u * L.val ^ 3 := by
  obtain ⟨C, hC, hCorr⟩ := exists_sharpScattering_freeEnergy_pressureCorrection hβ₀ hD
  refine ⟨F + C, add_pos_of_nonneg_of_pos hF hC, ?_⟩
  intro L v s u β hβ hu hu₁ hL hE hN hFree
  let m := u ^ (5 / 4 : ℝ)
  have hβ' := hβ₀.trans_le hβ
  have hm : 0 < m := Real.rpow_pos_of_pos hu _
  have hDef := s.idealEntropyDefect_nonneg ⟨β⁻¹, inv_pos.mpr hβ'⟩ hE (idealModeGap L β m)
    (idealModeGap_pos_of_mass L hβ' hm) (summable_massiveIdealModeWeight L hβ' m)
    (fun k ↦ (idealModeGap_eq_affine L β m k).le)
  refine ⟨div_nonneg hDef hβ'.le, s.rescaledEnergyAboveKinetic_nonneg hE, ?_⟩
  have hPow : u ^ (19 / 16 : ℝ) ≤ u := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hu hu₁ (by norm_num : (1 : ℝ) ≤ 19 / 16)
  have hCorr' := (le_abs_self _).trans (hCorr L v s hβ hu hu₁ hL hE hN)
  have hErr := mul_le_mul_of_nonneg_left hPow hC.le
  apply (div_le_iff₀ (pow_pos L.property 3)).1
  linarith only [hCorr', hErr, hFree]

/-- On the canonical state at bounded inverse temperature, the free energy
bounds the relative entropy of the joint low and upper Husimi outcomes
against the independent massive ideal outcomes. -/
theorem exists_localEquilibrium_canonicalSplitHusimi_klDiv_le {β₀ β₁ D F : ℝ}
    (hβ₀ : 0 < β₀) (hβ₁ : β₀ ≤ β₁) (hD : 0 ≤ D) (hF : 0 ≤ F) :
    ∃ B > (0 : ℝ), ∀ (b : Box) (v : Interaction) (s : SectorSpectralTrial b v)
      {u β r R : ℝ} (hβ : β₀ ≤ β), β ≤ β₁ → (hu : 0 < u) → u ≤ 1 → u ^ (-(1 / 2 : ℝ)) ≤ b.side.val →
      b.density ≤ D →
      s.asFockTrial.rescaledFreeEnergy (hβ₀.trans_le hβ) / b.volume + idealContinuumLogPressure β / β ≤ F * u →
      let m := u ^ (5 / 4 : ℝ)
      let hm : 0 ≤ m := Real.rpow_nonneg hu.le _
      klDiv (s.selectedHusimiSplitMeasure (weylLowModes b.side r) (thermalAnnulusModes b.side r R))
        ((lowerIdealHusimi b.side β m r (hβ₀.trans_le hβ).le hm).prod
          ((upperIdealHusimi b.side β m r R (hβ₀.trans_le hβ).le hm).map
            (MeasurableEquiv.toLp 2 (thermalAnnulusModes b.side r R → ℂ)))) ≤
        ENNReal.ofReal (B * u * b.volume) := by
  obtain ⟨B, hB, hDef⟩ := exists_sharpScattering_defect_le_volume hβ₀ hD hF
  have hβ₁' := hβ₀.trans_le hβ₁
  refine ⟨β₁ * B, mul_pos hβ₁' hB, ?_⟩
  intro b v s u β r R hβ hβCap hu hu₁ hL hN hFree
  let m := u ^ (5 / 4 : ℝ)
  have hm : 0 < m := Real.rpow_pos_of_pos hu _
  have hβ' := hβ₀.trans_le hβ
  have hE := s.asFockTrial_weightedSectorEnergy_summable
  have hMean : s.asFockTrial.meanParticles / b.side.val ^ 3 ≤ D := by
    simpa only [s.asFockTrial_meanParticles, Box.density, Box.volume] using hN
  have h := hDef b.side v s.asFockTrial hβ hu hu₁ hL hE hMean hFree
  have hRaw := (div_le_iff₀ hβ').1 h
  have hLinear : s.asFockTrial.idealEntropyDefect (idealModeGap b.side β m) ≤ β₁ * B * u * b.volume := by
    calc
      _ ≤ (B * u * b.side.val ^ 3) * β := hRaw
      _ ≤ (B * u * b.side.val ^ 3) * β₁ :=
        mul_le_mul_of_nonneg_left hβCap (mul_nonneg (mul_nonneg hB.le hu.le) (pow_nonneg b.side.property.le 3))
      _ = _ := by unfold Box.volume; ring
  have hKl := s.asFockTrial.selectedHusimiSplit_klDiv_ideal_le ⟨β⁻¹, inv_pos.mpr hβ'⟩
    hE (r := r) (R := R) hβ' hm
  rw [s.asFockTrial_selectedHusimiSplitMeasure] at hKl
  exact hKl.trans (ENNReal.ofReal_le_ofReal hLinear)

/-- The ideal variational bound for half the kinetic dispersion. The
same mass in energy units becomes twice the mass parameter at inverse
temperature `β / 2`. -/
theorem FockSpectralTrial.halfKinetic_add_interaction_le_rescaledFreeEnergy
    {L : SideLength} {v : Interaction} (s : FockSpectralTrial L v)
    (hE : Summable s.weightedSectorEnergy) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    s.modeExpectation (fun k ↦ rescaledKineticCoefficient * momentumNorm L k ^ 2) / 2 +
      s.rescaledEnergyAboveKinetic ≤
        s.rescaledFreeEnergy hβ + m * s.meanParticles + massiveIdealLogPartition L (β / 2) (2 * m) / β := by
  let K (k : Mode) := rescaledKineticCoefficient * momentumNorm L k ^ 2
  let g := idealModeGap L β m
  let δ (k : Mode) := (β / 2) * K k
  have hβ₂ : 0 < β / 2 := by positivity
  have hm₂ : 0 < 2 * m := by positivity
  have hGap (k : Mode) : g k - δ k = idealModeGap L (β / 2) (2 * m) k := by
    unfold g δ K idealModeGap
    ring
  have hδ (k : Mode) : 0 ≤ δ k := mul_nonneg hβ₂.le
    (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _))
  have hPos (k : Mode) : 0 < g k - δ k := by
    rw [hGap]
    exact idealModeGap_pos_of_mass L hβ₂ hm₂ k
  have hSum : Summable (fun k ↦ Real.exp (-(g k - δ k))) := by
    simp_rw [hGap]
    exact summable_massiveIdealModeWeight L hβ₂ (2 * m)
  have h := (s.expectedRemovedGap_le_defect ⟨β⁻¹, inv_pos.mpr hβ⟩ hE g δ hδ hPos hSum
    (fun k ↦ (idealModeGap_eq_affine L β m k).le)).2
  change s.modeExpectation δ ≤ s.idealEntropyDefect g + _ at h
  rw [show s.modeExpectation δ = (β / 2) * s.modeExpectation K from s.modeExpectation_const_mul _ _] at h
  simp_rw [hGap] at h
  rw [← massiveIdealLogPartition_eq_dispersion, ← massiveIdealLogPartition_eq_dispersion] at h
  have hDiv := div_le_div_of_nonneg_right h hβ.le
  rw [add_div, sub_div] at hDiv
  have hLhs : (β / 2 * s.modeExpectation K) / β = s.modeExpectation K / 2 := by
    field_simp [hβ.ne']
  rw [hLhs] at hDiv
  change s.modeExpectation K / 2 ≤ s.massiveReferenceDefect β m +
    (massiveIdealLogPartition L (β / 2) (2 * m) / β - massiveIdealLogPartition L β m / β) at hDiv
  linarith only [hDiv, s.massiveReferenceDefect_add_energyAboveKinetic (m := m) hβ hE]

private theorem idealContinuumLogPressure_nonneg {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ idealContinuumLogPressure β := by
  unfold idealContinuumLogPressure zetaFiveHalves
  exact mul_nonneg (Real.rpow_nonneg hβ _)
    (tsum_nonneg (fun n ↦ Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ) + 1) _))

/-- The half-kinetic bound per volume has only an order-`u` error and the
continuum ideal pressure at the halved inverse temperature. -/
theorem exists_localEquilibrium_halfKinetic_density_le {β₀ D F : ℝ}
    (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (hF : 0 ≤ F) :
    ∃ B > (0 : ℝ), ∀ (L : SideLength) (v : Interaction) (s : FockSpectralTrial L v)
      {u β : ℝ} (hβ : β₀ ≤ β / 2), 0 < u → u ≤ 1 → u ^ (-(1 / 2 : ℝ)) ≤ L.val →
      Summable s.weightedSectorEnergy → s.meanParticles / L.val ^ 3 ≤ D →
      s.rescaledFreeEnergy (by linarith only [hβ₀, hβ] : 0 < β) / L.val ^ 3 +
        idealContinuumLogPressure β / β ≤ F * u →
      s.modeExpectation (fun k ↦ rescaledKineticCoefficient * momentumNorm L k ^ 2) / L.val ^ 3 ≤
        B * u + idealContinuumLogPressure (β / 2) / (β / 2) := by
  obtain ⟨C, hC, hPressure⟩ := exists_massiveIdeal_healingLength_bounds hβ₀
  refine ⟨2 * F + 2 * D + 3 * C, by linarith only [hF, hD, hC], ?_⟩
  intro L v s u β hβ hu hu₁ hL hE hN hFree
  let V := L.val ^ 3
  let m := u ^ (5 / 4 : ℝ)
  have hV : 0 < V := pow_pos L.property _
  have hβ' : 0 < β := by linarith only [hβ₀, hβ]
  have hm : 0 < m := Real.rpow_pos_of_pos hu _
  have hmU : m ≤ u := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hu hu₁ (by norm_num : (1 : ℝ) ≤ 5 / 4)
  have hPow : u ^ (19 / 16 : ℝ) ≤ u := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hu hu₁ (by norm_num : (1 : ℝ) ≤ 19 / 16)
  have hMass : m * (s.meanParticles / V) ≤ D * u :=
    (mul_le_mul_of_nonneg_left hN hm.le).trans ((mul_le_mul_of_nonneg_right hmU hD).trans_eq (mul_comm _ _))
  have hPressure' := (hPressure L hu hu₁ hβ hL (m := 2 * m) (show m ≤ 2 * m by linarith only [hm])).1
  have hPressureBound := (le_abs_self _).trans hPressure'
  have hError : C * (2 * m + u ^ (19 / 16 : ℝ)) ≤ 3 * C * u := by
    nlinarith only [mul_le_mul_of_nonneg_left hmU hC.le, mul_le_mul_of_nonneg_left hPow hC.le]
  have h := s.halfKinetic_add_interaction_le_rescaledFreeEnergy hE hβ' hm
  have hDiv := div_le_div_of_nonneg_right h hV.le
  rw [add_div, add_div, add_div, mul_div_assoc] at hDiv
  have hInteraction : 0 ≤ s.rescaledEnergyAboveKinetic / V :=
    div_nonneg (s.rescaledEnergyAboveKinetic_nonneg hE) hV.le
  have hP₀ := div_nonneg (idealContinuumLogPressure_nonneg hβ'.le) hβ'.le
  have hHalf (x : ℝ) : x / (β / 2) = 2 * (x / β) := by ring
  rw [hHalf (massiveIdealLogPartition L (β / 2) (2 * m) / V)] at hPressureBound
  rw [div_right_comm (_ : ℝ) 2 (L.val ^ 3), div_right_comm (_ : ℝ) β (L.val ^ 3)] at hDiv
  linarith only [hDiv, hFree, hInteraction, hMass, hPressureBound, hError, hP₀]

/-- Along the dilute cold limit, the measured physical kinetic energy per
volume tends to zero under the free-energy and density bounds. -/
theorem tendsto_localEquilibrium_kinetic_density_cold {ι : Type*} {l : Filter ι}
    (L : ι → SideLength) (v : ι → Interaction) (s : ∀ i, FockSpectralTrial (L i) (v i))
    (u β : ι → ℝ) (hU : ∀ i, 0 < u i) (hβ : ∀ i, 0 < β i)
    (hu₀ : Tendsto u l (𝓝 0)) (hCold : Tendsto β l atTop) {D F : ℝ} (hD : 0 ≤ D) (hF : 0 ≤ F)
    (hBox : ∀ᶠ i in l, u i ^ (-(1 / 2 : ℝ)) ≤ (L i).val)
    (hEnergy : ∀ᶠ i in l, Summable (s i).weightedSectorEnergy)
    (hDensity : ∀ᶠ i in l, (s i).meanParticles / (L i).val ^ 3 ≤ D)
    (hFree : ∀ᶠ i in l, (s i).rescaledFreeEnergy (hβ i) / (L i).val ^ 3 +
      idealContinuumLogPressure (β i) / β i ≤ F * u i) :
    Tendsto (fun i ↦ (s i).modeExpectation (fun k ↦ rescaledKineticCoefficient * momentumNorm (L i) k ^ 2) /
      (L i).val ^ 3) l (𝓝 0) := by
  obtain ⟨B, _, hKinetic⟩ := exists_localEquilibrium_halfKinetic_density_le (β₀ := 1) one_pos hD hF
  have hβ₂ : Tendsto (fun i ↦ β i / 2) l atTop := (tendsto_div_const_atTop_of_pos (by norm_num)).2 hCold
  have hPressure : Tendsto (fun i ↦ idealContinuumLogPressure (β i / 2) / (β i / 2)) l (𝓝 0) := by
    have hLog := ((tendsto_rpow_neg_atTop (show 0 < (3 / 2 : ℝ) by norm_num)).comp hβ₂).mul_const zetaFiveHalves
    simpa only [Function.comp_def, idealContinuumLogPressure, div_eq_mul_inv, zero_mul] using
      hLog.mul (tendsto_inv_atTop_zero.comp hβ₂)
  have hUpper := (hu₀.const_mul B).add hPressure
  rw [mul_zero, zero_add] at hUpper
  refine squeeze_zero' (Eventually.of_forall fun i ↦ ?_) ?_ hUpper
  · apply div_nonneg _ (pow_nonneg (L i).property.le 3)
    exact tsum_nonneg fun k ↦ mul_nonneg ((s i).modeProbability_nonneg k)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)))
  · filter_upwards [hBox, hEnergy, hDensity, hFree, (tendsto_order.1 hu₀).2 1 zero_lt_one,
      (tendsto_atTop.1 hβ₂) 1] with i hL hE hN hF' hu₁ hβ'
    exact hKinetic (L i) (v i) (s i) hβ' (hU i) hu₁.le hL hE hN hF'

end
end BoseEinstein
