import BoseEinstein.TrialUpperConditioning
import BoseEinstein.TrialUpperMarkedTriples
import BoseEinstein.TrialUpperPairMass
import BoseEinstein.TrialUpperPhysicalAssembly
import BoseEinstein.TrialUpperPoissonDeletion

/-! The finite-volume bounded-repulsion trial from the physical Poisson-list law. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

noncomputable section

/-- Multiplying a bounded interaction by the kinetic prefactor gives
the radial potential in the normalized scattering equation. -/
theorem BoundedRepulsion.radialScatteringLength_physicalPotential (w : BoundedRepulsion) :
    let wp := w.canonicalDilation ⟨1, one_pos⟩ ⟨rescaledKineticCoefficient, rescaledKineticCoefficient_pos⟩
    boundedRadialScatteringLength wp.radialValue wp.range = w.scatteringLength := by
  intro wp
  simp only [wp, BoundedRepulsion.radialValue, BoundedRepulsion.canonicalDilation,
    BoundedRepulsion.scatteringLength, inv_one, one_smul, one_mul]
  rfl

set_option maxHeartbeats 2100000 in
/-- The bounded-repulsion trial has the sharp scattering cost with an
arbitrary strict allowance in the cutoff coefficient. Its density and
free energy are evaluated on the actual dephased Fock spectral trial. -/
theorem exists_trialUpper_bounded_le_of_invariantListLaw (L : SideLength) (w : BoundedRepulsion)
    {β₀ β D B R₁ q : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β) (hD : 0 ≤ D)
    (hu : 0 < w.scatteringLength) (hu₁ : w.scatteringLength ≤ 1)
    (hSmall : 4 * w.scatteringLength ^ (7 / 8 : ℝ) ≤ β₀)
    (hRange : w.range ≤ R₁ * w.scatteringLength) (hFits : R₁ * w.scatteringLength < L.val / 2)
    (hq : 1 / (1 - 1 / R₁) < q)
    {η : Measure (ScatteringTrialOrderedList (Torus L))} [IsProbabilityMeasure η] {rate : ℝ≥0} :
    let u := w.scatteringLength
    let v := Interaction.bounded w
    let m := u ^ (5 / 4 : ℝ)
    let V := L.val ^ 3
    let bm := massiveIdealBoxDensity L β m
    let J := localScatteringPolynomial bm (D + bm)
    let A := 4 * Real.pi * R₁ ^ 2 + 1
    let Cnorm := 4 * Real.pi * B ^ 2 * R₁ ^ 3
    let Ctriple := rescaledKineticCoefficient * (64 * (D ^ 3 + 6 * B ^ 3) * A ^ 2)
    let μ := weylDisplacedThermalPosition L (hβ₀.trans_le hβ) (Real.rpow_pos_of_pos hu (5 / 4 : ℝ)) D
    D + bm ≤ B → scatteringTrialPositionLawMatchesPoissonLists μ η rate →
    ∃ s : FockSpectralTrial L v,
      Summable s.weightedSectorEnergy ∧
      |s.meanParticles / V - (D + bm)| ≤ (Cnorm + (8 * B / β₀ + B)) * u ^ (7 / 8 : ℝ) ∧
      s.rescaledFreeEnergy (hβ₀.trans_le hβ) / V ≤ -(massiveIdealLogPartition L β m / V / β) +
        Cnorm * u ^ 3 / β + (q * u) * J + Ctriple * u ^ 4 := by
  intro u v m V bm J A Cnorm Ctriple μ hDensity hLaw
  let c := rescaledKineticCoefficient
  have hc : 0 < c := rescaledKineticCoefficient_pos
  let wp := w.canonicalDilation ⟨1, one_pos⟩ ⟨c, hc⟩
  have hRange' : wp.range ≤ R₁ * u := by
    simpa only [wp, BoundedRepulsion.canonicalDilation, one_mul] using hRange
  obtain ⟨C, hCB⟩ := wp.bounded
  have hCV (r : ℝ) : wp.radialValue r ∈ Icc (0 : ℝ) C := ⟨wp.nonnegative _, hCB _⟩
  let hR := wp.range_pos.trans_le hRange'
  let f := boundedScatteringTrialApproxProfile L wp.measurable_radialValue hCV hR hFits
  have hβ' : 0 < β := hβ₀.trans_le hβ
  have hm : 0 < m := Real.rpow_pos_of_pos hu _
  have hV : 0 < V := pow_pos L.property _
  have hR₁ : 1 < R₁ := (lt_of_mul_lt_mul_right
    (show 1 * u < R₁ * u by rw [one_mul]; exact w.scatteringLength_nonneg_lt_range.2.trans_le hRange) hu.le)
  have hR₁₀ : 0 < R₁ := zero_lt_one.trans hR₁
  have hbm : 0 ≤ bm := scatteringTrialMassiveThermalDensity_nonneg L hβ' hm
  have hB : 0 ≤ B := (add_nonneg hD hbm).trans hDensity
  have hJ : 0 ≤ J := by
    change 0 ≤ localScatteringPolynomial bm (D + bm)
    unfold localScatteringPolynomial
    rw [add_sub_cancel_right, show 2 * (D + bm) ^ 2 - D ^ 2 = D ^ 2 + 4 * D * bm + 2 * bm ^ 2 by ring]
    positivity
  have hJle : J ≤ 2 * B ^ 2 := by
    change localScatteringPolynomial bm (D + bm) ≤ _
    unfold localScatteringPolynomial
    exact (sub_le_self _ (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg hD hbm) hDensity 2) (by norm_num))
  have hq₀ : 0 ≤ q := (div_pos zero_lt_one (sub_pos.2 ((div_lt_one hR₁₀).2 hR₁))).le.trans hq.le
  have hE : boundedRadialScatteringLength wp.radialValue wp.range /
      (1 - boundedRadialScatteringLength wp.radialValue wp.range / (R₁ * u)) < q * u := by
    rw [show boundedRadialScatteringLength wp.radialValue wp.range = u from
      w.radialScatteringLength_physicalPotential,
      show u / (R₁ * u) = 1 / R₁ from by
        have hu' : u ≠ 0 := hu.ne'
        field_simp [hu', hR₁₀.ne'],
      show u / (1 - 1 / R₁) = (1 / (1 - 1 / R₁)) * u by ring]
    exact mul_lt_mul_of_pos_right hq hu
  have hMass := eventually_boundedScatteringTrialApprox_nativePairMass_le L w hRange hFits hCV hE
  have hGrad := eventually_boundedScatteringTrialApprox_gradientMass_le L wp hu hCV hRange' hFits
  obtain ⟨k, hPairMass, hGradMass⟩ := (hMass.and hGrad).exists
  let Z := ∫ x, (f k).factor x.1 x.2 ^ 2 ∂μ
  have hf : (f k).admissible v := trivial
  have hBoundFits : ∀ w', v = .bounded w' → w'.range < L.val / 2 := by
    intro w' h
    change Interaction.bounded w = .bounded w' at h
    cases h
    exact hRange.trans_lt hFits
  have hPairDel := (f k).weyl_markedPair_deletion_of_invariantLaw v zero_le_one hβ' hm hLaw
  have hTripleDel := (f k).weyl_markedTriple_deletion_of_invariantLaw hβ' hm hLaw
  have hNorm := weylDisplacedThermalPosition_neg_log_normalization_le L hβ' hm hD
    (contDiff_boundedScatteringTrialRadialApprox wp.measurable_radialValue hCV hR k).continuous.measurable
    hR.le (fun r hr ↦ boundedScatteringTrialRadialApprox_mem_Icc wp.measurable_radialValue hCV hR k hr)
    (fun _ h ↦ boundedScatteringTrialRadialApprox_one_of_ge wp.measurable_radialValue hCV hR k h.le)
  have hNZ : -Real.log Z ≤ Cnorm * V * u ^ 3 := hNorm.2.trans (by
    calc
      _ ≤ 2 * Real.pi * V * (2 * B ^ 2) * (R₁ * u) ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJle (by positivity)) (by positivity)
      _ = _ := by unfold Cnorm; ring)
  have hCount := trialUpper_weylScattering_countDensity_le_of_normalization L
    hβ₀ hβ hu hu₁ hSmall hD (f k) Cnorm B hNZ hDensity
  have hPair := (f k).weyl_markedPair_le_quartic_mul_mass v 1 hβ' hm hD hPairMass hPairDel
  have hTriple := (f k).markedTriple_le_quartic μ
    (show 0 ≤ 64 * (D ^ 3 + 6 * B ^ 3) by positivity)
    (show 0 ≤ A by unfold A; positivity) hGradMass hTripleDel
    ((f k).weyl_factorialTriple_le hβ' hm hD ((le_add_of_nonneg_left hD).trans hDensity))
  have hPair' : (∫⁻ x, ENNReal.ofReal ((f k).markedPairCost v 1 x.1 x.2) ∂μ) ≤
      ENNReal.ofReal (Z * ((V * ((q * u) * J)) / c)) := hPair.trans_eq (by
    change ENNReal.ofReal (Z * (V * J * (q * u / c))) = _
    congr 1
    ring)
  have hTriple' : (∫⁻ x, ENNReal.ofReal ((f k).markedTripleCost x.1 x.2) ∂μ) ≤
      ENNReal.ofReal (Z * ((V * (Ctriple * u ^ 4)) / c)) := hTriple.trans_eq (by
    congr 1
    unfold Ctriple
    field_simp [hc.ne']
    ring)
  obtain ⟨s, hSE, hSN, hSF⟩ := exists_weylScatteringFockSpectralTrial_freeEnergy_le hβ' hm hD
    (f k) v hf (mul_nonneg hV.le (mul_nonneg (mul_nonneg hq₀ hu.le) hJ))
    (mul_nonneg hV.le (mul_nonneg (by unfold Ctriple; positivity) (pow_nonneg hu.le _))) hBoundFits hPair' hTriple'
  refine ⟨s, hSE, by rw [hSN]; exact hCount, ?_⟩
  have h := div_le_div_of_nonneg_right hSF hV.le
  change s.rescaledFreeEnergy hβ' / V ≤ _ at h ⊢
  rw [show (-massiveIdealLogPartition L β m / β - Real.log Z / β + V * ((q * u) * J) +
      V * (Ctriple * u ^ 4)) / V = -(massiveIdealLogPartition L β m / V / β) +
      ((-Real.log Z) / V) / β + (q * u) * J + Ctriple * u ^ 4 by
    field_simp [hV.ne', hβ'.ne']
    ring] at h
  apply h.trans
  have hNorm' : (-Real.log Z) / V ≤ Cnorm * u ^ 3 := (div_le_iff₀ hV).2 (hNZ.trans_eq (by ring))
  exact add_le_add (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right hNorm' hβ'.le)) le_rfl) le_rfl

end
end BoseEinstein
