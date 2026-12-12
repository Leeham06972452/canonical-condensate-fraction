import BoseEinstein.ScatteringTrialWeylNumberMoments
import BoseEinstein.TrialUpperEnergy
import BoseEinstein.TrialUpperEntropy
import BoseEinstein.TrialUpperScales

/-!
# Physical upper trial free energy

The normalized position costs enter the interacting form energy. At the
same temperature, the entropy bound cancels the filtered reference
kinetic energy before taking any box or dilute limit.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {L : SideLength} {β m D : ℝ}

set_option maxHeartbeats 1500000 in
/-- The normalized marked pair and triple estimates give the
finite-volume free-energy upper bound for the physical Weyl trial. -/
theorem exists_weylScatteringFockSpectralTrial_freeEnergy_le
    (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D)
    (f : ScatteringTrialProfile L) (v : Interaction) (hf : f.admissible v) {P T : ℝ}
    (hP : 0 ≤ P) (hT : 0 ≤ T) (hFits : ∀ w, v = .bounded w → w.range < L.val / 2) :
    let μ := weylDisplacedThermalPosition L hβ hm D
    let Z := ∫ x, f.factor x.1 x.2 ^ 2 ∂μ
    (∫⁻ x, ENNReal.ofReal (f.markedPairCost v 1 x.1 x.2) ∂μ) ≤
      ENNReal.ofReal (Z * (P / rescaledKineticCoefficient)) →
    (∫⁻ x, ENNReal.ofReal (f.markedTripleCost x.1 x.2) ∂μ) ≤
      ENNReal.ofReal (Z * (T / rescaledKineticCoefficient)) →
    ∃ s : FockSpectralTrial L v,
      Summable s.weightedSectorEnergy ∧
      s.meanParticles = (∫ x, f.factor x.1 x.2 ^ 2 * (x.1 : ℝ) ∂μ) / Z ∧
      s.rescaledFreeEnergy hβ ≤ -massiveIdealLogPartition L β m / β - Real.log Z / β + P + T := by
  intro μ Z hPair hTriple
  let c := rescaledKineticCoefficient
  have hc : 0 < c := rescaledKineticCoefficient_pos
  have hTrace : HasSum (weylScatteringSectorTrace (β := β) (m := m) (D := D) f) Z :=
    weylScatteringSectorTrace_hasSum hβ hm f
  obtain ⟨z, hz₀, hz⟩ := exists_pos_le_weylScatteringSectorTrace (L := L) hβ hm D
  have hZ : 0 < Z := hz₀.trans_le ((hz f).trans_eq hTrace.tsum_eq)
  have hN := lintegral_weylDisplacedThermalPosition_count_ne_top L hβ hm hD
  have hNumber := weylScatteringSectorTrace_mul_hasSum hβ hm f (fun n ↦ (n : ℝ)) Nat.cast_nonneg hN
  obtain ⟨hFin, hCost⟩ := f.weyl_localEnergyCost_le_marked hβ hm v zero_le_one hZ
    (div_nonneg hP hc.le) (div_nonneg hT hc.le) hFits hPair hTriple
  let H := weylScatteringFilteredColumnEnergy_hasSum hβ hm f v hf hFin
  let hRows := fun n ↦ H.summable.prod_factor n
  let s := weylScatteringFockSpectralTrial f v hf hβ hm hZ hTrace hNumber.summable hRows
  have hEnergy := weylScatteringFockSpectralTrial_energy_hasSum hβ hm f v hf hZ hTrace hNumber.summable hFin
  refine ⟨s, hEnergy.summable, ?_, ?_⟩
  · have hMean := weylScatteringFockSpectralTrial_meanParticles f v hf hβ hm hZ hTrace hNumber.summable hRows
    rwa [hNumber.tsum_eq] at hMean
  · let B := ∑' p, weylScatteringFilteredColumnBaseline f β m D p
    let A := ∫ x, f.localEnergyCost v 1 x.1 x.2 ∂μ
    have hSum : (∑' n, s.weightedSectorEnergy n) = (B + A) / Z := hEnergy.tsum_eq
    have hEnt := weylScatteringFockSpectralTrial_entropy_lower f v hf hβ hm hZ hTrace
      hNumber.summable hRows hEnergy.summable
    have hS := div_le_div_of_nonneg_right hEnt hβ.le
    have hS' : massiveIdealLogPartition L β m / β + Real.log Z / β + c * (B / Z) ≤ s.entropy / β := by
      convert hS using 1
      dsimp only [c, B]
      field_simp [hβ.ne', hZ.ne']
    have hA := mul_le_mul_of_nonneg_left hCost hc.le
    rw [one_mul] at hA
    have hA' : c * (A / Z) ≤ P + T := hA.trans_eq (by
      change c * (P / c + T / c) = P + T
      field_simp [hc.ne'])
    change c * ((∑' n, s.weightedSectorEnergy n) - (β * c)⁻¹ * s.entropy) ≤ _
    rw [hSum, mul_sub, add_div, mul_add,
      show c * ((β * c)⁻¹ * s.entropy) = s.entropy / β from by field_simp [hβ.ne', hc.ne']]
    have hB : c * (B / Z) - s.entropy / β ≤ -massiveIdealLogPartition L β m / β - Real.log Z / β :=
      (sub_le_sub_left hS' _).trans_eq (by ring)
    calc
      _ = (c * (B / Z) - s.entropy / β) + c * (A / Z) := by ring
      _ ≤ (-massiveIdealLogPartition L β m / β - Real.log Z / β) + (P + T) := add_le_add hB hA'
      _ = _ := by ring

set_option maxHeartbeats 1750000 in
/-- The physical spatial estimates supply the trial input for canonical
density interpolation, with the pressure and all fixed-cutoff errors
in the paper's units. -/
theorem exists_trialUpper_hasFockDensityUpperBound_of_position {β₀ Dmax q Cnorm Ctriple Cmean : ℝ}
    (hβ₀ : 0 < β₀) (hDmax : 0 ≤ Dmax) (hq : 0 ≤ q) (hNorm₀ : 0 ≤ Cnorm)
    (hTriple₀ : 0 ≤ Ctriple) (hMean₀ : 0 ≤ Cmean) :
    ∃ C > (0 : ℝ), ∀ (v : Interaction) {u β d δ ε : ℝ} (hβ : β₀ ≤ β),
      (hu : 0 < u) → u ≤ 1 → C * u ^ (1 / 4 : ℝ) ≤ δ → C * u ^ (3 / 16 : ℝ) ≤ ε →
      let c := rescaledKineticCoefficient
      let T : Temperature := ⟨(β * c)⁻¹, inv_pos.2 (mul_pos (hβ₀.trans_le hβ) rescaledKineticCoefficient_pos)⟩
      let m := u ^ (5 / 4 : ℝ)
      let b := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
      0 ≤ d - b → d ≤ Dmax →
      (∀ R : ℝ, ∃ (L : SideLength) (f : ScatteringTrialProfile L),
        let V := L.val ^ 3
        let bm := massiveIdealBoxDensity L β m
        let μ := weylDisplacedThermalPosition L (hβ₀.trans_le hβ) (Real.rpow_pos_of_pos hu (5 / 4 : ℝ)) (d - b)
        let Z := ∫ x, f.factor x.1 x.2 ^ 2 ∂μ
        R ≤ L.val ∧ u ^ (-(1 / 2 : ℝ)) ≤ L.val ∧ f.admissible v ∧
        (∀ w, v = .bounded w → w.range < L.val / 2) ∧
        -Real.log Z ≤ Cnorm * V * u ^ 3 ∧
        |((∫ x, f.factor x.1 x.2 ^ 2 * (x.1 : ℝ) ∂μ) / Z) / V - (d - b + bm)| ≤
          Cmean * u ^ (7 / 8 : ℝ) ∧
        (∫⁻ x, ENNReal.ofReal (f.markedPairCost v 1 x.1 x.2) ∂μ) ≤
          ENNReal.ofReal (Z * ((V * ((q * u) * localScatteringPolynomial bm (d - b + bm))) / c)) ∧
        (∫⁻ x, ENNReal.ofReal (f.markedTripleCost x.1 x.2) ∂μ) ≤
          ENNReal.ofReal (Z * ((V * (Ctriple * u ^ 4)) / c))) →
      HasFockDensityUpperBound v T d δ
        ((-(idealContinuumLogPressure β / β) + u * (q * localScatteringPolynomial b d + ε)) / c) := by
  obtain ⟨C, hC, hScaled⟩ := exists_trialUpperScales_hasFockDensityUpperBound hβ₀ hDmax hq hNorm₀ hTriple₀ hMean₀
  refine ⟨C, hC, ?_⟩
  intro v u β d δ ε hβ hu hu₁ hδ hε c T m b hD hd hPosition
  apply hScaled v hβ hu hu₁ hδ hε hD hd
  intro R
  obtain ⟨L, f, hL, hHeal, hf, hFits, hNorm, hNumber, hPair, hTriple⟩ := hPosition R
  let V := L.val ^ 3
  let bm := massiveIdealBoxDensity L β m
  let μ := weylDisplacedThermalPosition L (hβ₀.trans_le hβ) (Real.rpow_pos_of_pos hu (5 / 4 : ℝ)) (d - b)
  let Z := ∫ x, f.factor x.1 x.2 ^ 2 ∂μ
  let P := (q * u) * localScatteringPolynomial bm (d - b + bm)
  let J := Ctriple * u ^ 4
  have hV : 0 < V := pow_pos L.property _
  have hbm : 0 ≤ bm := div_nonneg
    (tsum_nonneg (fun k ↦ inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_exp
      (idealModeGap_nonneg L (hβ₀.trans_le hβ).le (Real.rpow_nonneg hu.le _) k))))) hV.le
  have hP : 0 ≤ V * P := by
    have hpoly : 0 ≤ localScatteringPolynomial bm (d - b + bm) := by
      rw [show localScatteringPolynomial bm (d - b + bm) = (d - b) ^ 2 + 4 * (d - b) * bm + 2 * bm ^ 2 by
        unfold localScatteringPolynomial
        ring]
      positivity
    exact mul_nonneg hV.le (mul_nonneg (mul_nonneg hq hu.le) hpoly)
  obtain ⟨s, hE, hMean, hFree⟩ := exists_weylScatteringFockSpectralTrial_freeEnergy_le
    (hβ₀.trans_le hβ) (Real.rpow_pos_of_pos hu _) hD f v hf hP
    (mul_nonneg hV.le (mul_nonneg hTriple₀ (pow_nonneg hu.le _))) hFits hPair hTriple
  refine ⟨L, s, Z, hL, hHeal, hE, hNorm, ?_, ?_⟩
  · rw [hMean]
    exact hNumber
  · have h := div_le_div_of_nonneg_right hFree hV.le
    change s.rescaledFreeEnergy (hβ₀.trans_le hβ) / V ≤ _ at h ⊢
    rw [show (-massiveIdealLogPartition L β m / β - Real.log Z / β + V * P + V * J) / V =
      -(massiveIdealLogPartition L β m / V / β) + (-Real.log Z / V) / β + P + J by
        field_simp [hV.ne', (hβ₀.trans_le hβ).ne']
        ring] at h
    simpa only [P, localScatteringPolynomial, add_sub_cancel_right] using h

end
end BoseEinstein
