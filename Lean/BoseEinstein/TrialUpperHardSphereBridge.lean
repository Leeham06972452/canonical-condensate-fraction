import BoseEinstein.TrialUpperConditioning
import BoseEinstein.TrialUpperMarkedTriples
import BoseEinstein.TrialUpperPairMass
import BoseEinstein.TrialUpperPhysicalAssembly
import BoseEinstein.TrialUpperPoissonDeletion

/-! The finite-volume hard-sphere trial from the physical marked deletion estimates. -/

namespace BoseEinstein

open Filter MeasureTheory
open scoped Topology ENNReal NNReal

noncomputable section

set_option maxHeartbeats 1950000 in
/-- The smooth hard-sphere Weyl trial satisfies the upper bound in each
box with the physical Poisson-list law. -/
theorem exists_trialUpper_hardSphere_le_of_invariantListLaw (L : SideLength)
    {β₀ β u D B lam R₁ q : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β)
    (hu : 0 < u) (hu₁ : u ≤ 1) (hSmall : 4 * u ^ (7 / 8 : ℝ) ≤ β₀) (hD : 0 ≤ D)
    (hlam : 1 < lam) (hlamR : lam < R₁) (hFits : R₁ * u < L.val / 2) (hq : lam / (1 - lam / R₁) < q)
    {η : Measure (ScatteringTrialOrderedList (Torus L))} [IsProbabilityMeasure η] {rate : ℝ≥0} :
    let a : {a : ℝ // 0 < a} := ⟨u, hu⟩
    let v := Interaction.hardSphere a
    let m := u ^ (5 / 4 : ℝ)
    let V := L.val ^ 3
    let bm := massiveIdealBoxDensity L β m
    let J := localScatteringPolynomial bm (D + bm)
    let A := 4 * Real.pi * lam * R₁ + 1
    let Cnorm := 4 * Real.pi * B ^ 2 * R₁ ^ 3
    let Ctriple := rescaledKineticCoefficient * (64 * (D ^ 3 + 6 * B ^ 3) * A ^ 2)
    let μ := weylDisplacedThermalPosition L (hβ₀.trans_le hβ) (Real.rpow_pos_of_pos hu (5 / 4 : ℝ)) D
    D + bm ≤ B →
    scatteringTrialPositionLawMatchesPoissonLists μ η rate →
    ∃ s : FockSpectralTrial L v,
      Summable s.weightedSectorEnergy ∧
      |s.meanParticles / V - (D + bm)| ≤ (Cnorm + (8 * B / β₀ + B)) * u ^ (7 / 8 : ℝ) ∧
      s.rescaledFreeEnergy (hβ₀.trans_le hβ) / V ≤ -(massiveIdealLogPartition L β m / V / β) +
        Cnorm * u ^ 3 / β + (q * u) * J + Ctriple * u ^ 4 := by
  intro a v m V bm J A Cnorm Ctriple μ hDensity hLaw
  let c := rescaledKineticCoefficient
  have hc : 0 < c := rescaledKineticCoefficient_pos
  have hβ' : 0 < β := hβ₀.trans_le hβ
  have hm : 0 < m := Real.rpow_pos_of_pos hu _
  have hV : 0 < V := pow_pos L.property _
  have hlam₀ : 0 < lam := zero_lt_one.trans hlam
  have hR₀ : 0 < R₁ := hlam₀.trans hlamR
  let f := hardSphereScatteringTrialApproxProfile L (mul_pos hlam₀ hu)
    (mul_lt_mul_of_pos_right hlamR hu) hFits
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
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg hD hbm) hDensity 2) (by norm_num)
  have hq₀ : 0 ≤ q := (div_pos hlam₀ (sub_pos.2 ((div_lt_one hR₀).2 hlamR))).le.trans hq.le
  have hE : (lam * u) / (1 - (lam * u) / (R₁ * u)) < q * u := by
    rw [show (lam * u) / (R₁ * u) = lam / R₁ from by field_simp [hu.ne', hR₀.ne'],
      show lam * u / (1 - lam / R₁) = (lam / (1 - lam / R₁)) * u by ring]
    exact mul_lt_mul_of_pos_right hq hu
  have hMass := eventually_hardSphereScatteringTrialApprox_nativePairMass_le L
    (mul_pos hlam₀ hu) (mul_lt_mul_of_pos_right hlamR hu) hFits hE a
  have hGrad := eventually_hardSphereScatteringTrialApprox_gradientMass_le L hu hlam₀ hlamR hFits
  obtain ⟨k, hPairMass, hGradMass⟩ := (hMass.and hGrad).exists
  have hPairDel := (f k).weyl_markedPair_deletion_of_invariantLaw v zero_le_one hβ' hm hLaw
  have hTripleDel := (f k).weyl_markedTriple_deletion_of_invariantLaw hβ' hm hLaw
  let Z := ∫ x, (f k).factor x.1 x.2 ^ 2 ∂μ
  have hf : (f k).admissible v := hardSphereScatteringTrialApproxProfile_admissible L
    (mul_pos hlam₀ hu) (mul_lt_mul_of_pos_right hlamR hu) hFits k a
    (by change u < lam * u; simpa only [one_mul] using mul_lt_mul_of_pos_right hlam hu)
  have hNoBound : ∀ w, v = .bounded w → w.range < L.val / 2 := by
    intro w h
    change Interaction.hardSphere a = .bounded w at h
    cases h
  have hNorm := weylDisplacedThermalPosition_neg_log_normalization_le L hβ' hm hD
    (contDiff_hardSphereTrialRadialApprox (mul_pos hlam₀ hu) (R := R₁ * u) k).continuous.measurable
    (mul_nonneg hR₀.le hu.le) (fun r _ ↦ hardSphereTrialRadialApprox_mem_Icc
      (mul_pos hlam₀ hu) (mul_lt_mul_of_pos_right hlamR hu) k r)
    (fun _ h ↦ hardSphereTrialRadialApprox_one_of_ge (mul_pos hlam₀ hu) (mul_lt_mul_of_pos_right hlamR hu) k h.le)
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
    (mul_nonneg hV.le (mul_nonneg (by unfold Ctriple; positivity) (pow_nonneg hu.le _))) hNoBound hPair' hTriple'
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
