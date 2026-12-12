import BoseEinstein.ColdCutPositivePhysicalTilt
import BoseEinstein.ColdCutPhysicalAbsorption
import BoseEinstein.StaticProbeAttractiveVariational

/-! # The hard-sphere canonical cut bound from sparse static pressure -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal
open private coldCutFieldSum_mem_Icc from BoseEinstein.ColdCutProbeEnergy

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

set_option maxHeartbeats 2600000 in
/-- A uniform sparse attractive-pressure cap controls the actual positive exponential moment at
the hard-sphere canonical cut, with the chemical-potential and partition ratio for each bath
sector already included. -/
theorem canonicalHardSphereCut_shiftedExp_le_sparsePressure
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (hZj : ∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) (.hardSphere a) T)
    (μ : ℝ) (hSupport : ∀ j ≤ b.particles,
      canonicalFreeEnergy b (.hardSphere a) T - μ * ((b.particles : ℝ) - j) ≤
        canonicalFreeEnergy (b.withParticles j) (.hardSphere a) T)
    {η : Torus b.side → ℝ} (hm : Measurable η) (hη : ContDiff ℝ smoothOrder (coldProbeLift b.side η))
    (hrange : ∀ x, η x ∈ Icc (0 : ℝ) 1) {K : ℝ} (hK₀ : 0 ≤ K)
    (hK : ∀ x, (∑ j, coldProbePartial b.side η j x ^ 2) ≤ K)
    {ε r mass t : ℝ} (hε : 0 < ε) (hr : 0 < r) (ht : 0 ≤ t)
    (hSmall : r ^ 2 / ε * (T.val * t + t ^ 2 * K) ≤ 1 / 2)
    (hPressure : T.val * Real.log (staticFieldMaxSectorRatio b (.hardSphere a) T
      (fun x ↦ (ε / r ^ 2) * η x ^ 2) 1 μ) ≤ ε / r ^ 2 * mass)
    {j : ℕ} (hj : j ≤ b.particles) :
    ENNReal.ofReal (coldCutSectorFugacityRatio b (.hardSphere a) T μ j) *
      (∫⁻ X, ENNReal.ofReal (Real.exp (t * cutFieldSum (b.withParticles j) (fun x ↦ η x ^ 2) X))
        ∂canonicalCutLaw (b.withParticles j) (.hardSphere a) T) ≤ ENNReal.ofReal (Real.exp (2 * t * mass)) := by
  let v := Interaction.hardSphere a
  let s (l : ℕ) (hl : l ≤ b.particles) :=
    coldPositiveCutGibbsTrial (b.withParticles l) hm hη hrange hK₀ hK ht a T (hZj l hl)
  let F (l : ℕ) (hl : l ≤ b.particles) := (s l hl).energy - T.val * (s l hl).entropy
  have hηcont : Continuous η := by
    have hQuotient : IsOpenQuotientMap (fun y : Fin 3 → ℝ ↦ fun c ↦ (y c : AddCircle b.side.val)) :=
      IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk
    exact hQuotient.continuous_comp_iff.mp hη.continuous
  have hCont : ∀ᵐ x ∂volume, ContinuousAt (fun x ↦ η x ^ 2) x :=
    Filter.Eventually.of_forall (fun _ ↦ (hηcont.pow 2).continuousAt)
  have hCap (x : Torus b.side) : η x ^ 2 ≤ 1 := pow_le_one₀ (hrange x).1 (hrange x).2
  apply canonicalCut_shiftedExp_le_of_physicalTilt b v T hZ hZj μ hSupport hm hrange hε hr ht hSmall F ?_ ?_ hj
  · intro l hl
    have hOcc := (coldPositiveCutGibbsTrial_occupation_hasSum (b.withParticles l)
      hm hη hrange hK₀ hK ht a T (hZj l hl)).tsum_eq
    change (s l hl).staticCutMoment (fun x ↦ η x ^ 2) = _ at hOcc
    rw [← hOcc]
    exact (s l hl).staticCutMoment_le_of_sparsePressure b a T hZ hl
      (hm.pow_const 2) hCont (fun _ ↦ sq_nonneg _) hCap μ hε hr hPressure
  · intro l hl
    exact coldPositiveCutGibbsTrial_excessFreeEnergy_le (b.withParticles l) a T hm hη hrange
      hK₀ hK ht (hZj l hl)

end
end BoseEinstein
