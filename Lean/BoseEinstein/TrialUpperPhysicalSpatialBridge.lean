import BoseEinstein.ScatteringTrialSymmetricPositionLaw
import BoseEinstein.TrialUpperBoundedBridge
import BoseEinstein.TrialUpperHardSphereBridge

/-! The physical Poisson lists give both finite-volume scattering trials. -/

namespace BoseEinstein

noncomputable section

/-- The actual bounded-repulsion Weyl trial in a finite box. -/
theorem exists_trialUpper_bounded_le (L : SideLength) (w : BoundedRepulsion)
    {β₀ β D B R₁ q : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β) (hD : 0 ≤ D)
    (hu : 0 < w.scatteringLength) (hu₁ : w.scatteringLength ≤ 1)
    (hSmall : 4 * w.scatteringLength ^ (7 / 8 : ℝ) ≤ β₀)
    (hRange : w.range ≤ R₁ * w.scatteringLength) (hFits : R₁ * w.scatteringLength < L.val / 2)
    (hq : 1 / (1 - 1 / R₁) < q) :
    let u := w.scatteringLength
    let v := Interaction.bounded w
    let m := u ^ (5 / 4 : ℝ)
    let V := L.val ^ 3
    let bm := massiveIdealBoxDensity L β m
    let J := localScatteringPolynomial bm (D + bm)
    let A := 4 * Real.pi * R₁ ^ 2 + 1
    let Cnorm := 4 * Real.pi * B ^ 2 * R₁ ^ 3
    let Ctriple := rescaledKineticCoefficient * (64 * (D ^ 3 + 6 * B ^ 3) * A ^ 2)
    D + bm ≤ B →
    ∃ s : FockSpectralTrial L v,
      Summable s.weightedSectorEnergy ∧
      |s.meanParticles / V - (D + bm)| ≤ (Cnorm + (8 * B / β₀ + B)) * u ^ (7 / 8 : ℝ) ∧
      s.rescaledFreeEnergy (hβ₀.trans_le hβ) / V ≤ -(massiveIdealLogPartition L β m / V / β) +
        Cnorm * u ^ 3 / β + (q * u) * J + Ctriple * u ^ 4 := by
  intro u v m V bm J A Cnorm Ctriple hDensity
  have hm : 0 < m := Real.rpow_pos_of_pos hu _
  let _ := isProbabilityMeasure_scatteringSpatialListLaw L (hβ₀.trans_le hβ) hm (D := D)
  exact exists_trialUpper_bounded_le_of_invariantListLaw L w hβ₀ hβ hD hu hu₁ hSmall
    hRange hFits hq hDensity (weylDisplacedThermalPosition_matches_spatialPoissonLists L
      (hβ₀.trans_le hβ) hm hD)

/-- The actual hard-sphere Weyl trial in a finite box. -/
theorem exists_trialUpper_hardSphere_le (L : SideLength)
    {β₀ β u D B lam R₁ q : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β)
    (hu : 0 < u) (hu₁ : u ≤ 1) (hSmall : 4 * u ^ (7 / 8 : ℝ) ≤ β₀) (hD : 0 ≤ D)
    (hlam : 1 < lam) (hlamR : lam < R₁) (hFits : R₁ * u < L.val / 2) (hq : lam / (1 - lam / R₁) < q) :
    let a : {a : ℝ // 0 < a} := ⟨u, hu⟩
    let v := Interaction.hardSphere a
    let m := u ^ (5 / 4 : ℝ)
    let V := L.val ^ 3
    let bm := massiveIdealBoxDensity L β m
    let J := localScatteringPolynomial bm (D + bm)
    let A := 4 * Real.pi * lam * R₁ + 1
    let Cnorm := 4 * Real.pi * B ^ 2 * R₁ ^ 3
    let Ctriple := rescaledKineticCoefficient * (64 * (D ^ 3 + 6 * B ^ 3) * A ^ 2)
    D + bm ≤ B →
    ∃ s : FockSpectralTrial L v,
      Summable s.weightedSectorEnergy ∧
      |s.meanParticles / V - (D + bm)| ≤ (Cnorm + (8 * B / β₀ + B)) * u ^ (7 / 8 : ℝ) ∧
      s.rescaledFreeEnergy (hβ₀.trans_le hβ) / V ≤ -(massiveIdealLogPartition L β m / V / β) +
        Cnorm * u ^ 3 / β + (q * u) * J + Ctriple * u ^ 4 := by
  intro a v m V bm J A Cnorm Ctriple hDensity
  have hm : 0 < m := Real.rpow_pos_of_pos hu _
  let _ := isProbabilityMeasure_scatteringSpatialListLaw L (hβ₀.trans_le hβ) hm (D := D)
  exact exists_trialUpper_hardSphere_le_of_invariantListLaw L hβ₀ hβ hu hu₁ hSmall hD
    hlam hlamR hFits hq hDensity (weylDisplacedThermalPosition_matches_spatialPoissonLists L
      (hβ₀.trans_le hβ) hm hD)

end
end BoseEinstein
