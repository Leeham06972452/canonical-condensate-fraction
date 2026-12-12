import BoseEinstein.CompactFormSpectrum
import BoseEinstein.HardSphereHeat
import BoseEinstein.IdealAnnulusBesselTrace

/-!
# Spectral Jensen for the hard-sphere heat diagonal

Parseval identifies the energy of a hard-sphere form vector in the
physical eigenbasis. The corresponding heat diagonal bounds the
Boltzmann weight of the vector's form energy.
-/

namespace BoseEinstein

open scoped ComplexConjugate InnerProductSpace ENNReal
noncomputable section

/-- The hard-sphere closed form energy is the spectral energy sum. -/
theorem hardSphereEigenbasis_energy_hasSum (b : Box) (a : {a : ℝ // 0 < a})
    (u : hilbertFormDomain b (.hardSphere a)) :
    HasSum (fun i ↦ hardSphereEigenenergy b a i *
      ‖(hardSphereEigenbasis b a).repr (hardSphereFormEmbedding b a u) i‖ ^ 2)
      (quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b u.val)) := by
  let J := hardSphereFormEmbedding b a
  have h := compactFormBasis_energy_hasSum J (isCompactOperator_hardSphereFormEmbedding b a)
    (denseRange_hardSphereFormEmbedding b a) (hardSphereFormEmbedding_injective b a) u
  have hEnergy : ‖u‖ ^ 2 - ‖J u‖ ^ 2 = quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b u.val) := by
    change ‖u.val‖ ^ 2 - ‖(hilbertJetEquiv b u.val).1‖ ^ 2 = _
    rw [hilbertJet_norm_sq]
    simp [quadraticEnergy, Interaction.pairEnergy]
  exact hEnergy ▸ h

set_option maxHeartbeats 850000 in
/-- Expansion of the heat diagonal on an arbitrary physical wave. -/
theorem hardSphereHeat_diagonal_hasSum (b : Box) (a : {a : ℝ // 0 < a}) {t : ℝ} (ht : 0 ≤ t)
    (x : HardSphereL2 b a.val) :
    HasSum (fun i ↦ Real.exp (-t * hardSphereEigenenergy b a i) *
      ‖(hardSphereEigenbasis b a).repr x i‖ ^ 2) (⟪x, hardSphereHeat b a t ht x⟫_ℂ).re := by
  let B := hardSphereEigenbasis b a
  let A := hardSphereHeat b a t ht
  have h := (((B.hasSum_repr x).mapL A).mapL (innerSL ℂ x)).mapL Complex.reCLM
  refine h.congr_fun (fun i ↦ ?_)
  symm
  change (⟪x, A (B.repr x i • B i)⟫_ℂ).re = Real.exp (-t * hardSphereEigenenergy b a i) * ‖B.repr x i‖ ^ 2
  have hEigen : A (B i) = (Real.exp (-t * hardSphereEigenenergy b a i) : ℂ) • B i :=
    hardSphereHeat_eigenbasis b a t ht i
  have hInner : ⟪x, B i⟫_ℂ = conj (B.repr x i) := by
    rw [B.repr_apply_apply]
    exact (inner_conj_symm x (B i)).symm
  rw [map_smul, hEigen, inner_smul_right, inner_smul_right, hInner]
  rw [mul_left_comm _ (Real.exp (-t * hardSphereEigenenergy b a i) : ℂ), Complex.mul_conj',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

set_option maxHeartbeats 850000 in
/-- The one-step heat diagonal bounds the Boltzmann factor calculated
with the energy of the original trial in the hard-sphere form. -/
theorem trialBoltzmannWeight_le_hardSphereHeat_diagonal (b : Box) (a : {a : ℝ // 0 < a})
    (T : Temperature) (u : hilbertFormDomain b (.hardSphere a)) :
    let x := hardSphereFormEmbedding b a u
    trialBoltzmannWeight T (‖x‖ ^ 2) (quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b u.val)) ≤
      (⟪x, hardSphereHeat b a T.val⁻¹ (inv_nonneg.mpr T.property.le) x⟫_ℂ).re := by
  intro x
  let B := hardSphereEigenbasis b a
  let E := hardSphereEigenenergy b a
  let S := ‖x‖ ^ 2
  let Q := quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b u.val)
  let P (i : HardSphereEigenIndex b a) := ‖B.repr x i‖ ^ 2
  let M := (⟪x, hardSphereHeat b a T.val⁻¹ (inv_nonneg.mpr T.property.le) x⟫_ℂ).re
  have hP : HasSum P S := by
    simpa only [P, S, ENNReal.toReal_ofNat, Real.rpow_two, B.repr.norm_map] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr x)
  have hMean : HasSum (fun i ↦ E i * P i) Q := hardSphereEigenbasis_energy_hasSum b a u
  have hHeat : HasSum (fun i ↦ boltzmannWeight E T i * P i) M := by
    have h := hardSphereHeat_diagonal_hasSum b a (inv_nonneg.mpr T.property.le) x
    refine h.congr_fun (fun i ↦ ?_)
    have he : -(T.val⁻¹) * E i = -E i / T.val := by rw [div_eq_mul_inv]; ring
    change Real.exp (-E i / T.val) * P i = Real.exp (-(T.val⁻¹) * E i) * P i
    rw [he]
  change S * Real.exp (-(Q / S) / T.val) ≤ M
  by_cases hS : S = 0
  · rw [hS, zero_mul]
    exact hHeat.nonneg (fun _ ↦ mul_nonneg (boltzmannWeight_pos E T _).le (sq_nonneg _))
  have hSpos : 0 < S := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hS)
  let p (i : HardSphereEigenIndex b a) := P i / S
  have hp : HasSum p 1 := by
    have h := hP.div_const S
    rwa [div_self hS] at h
  have hp₀ (i : HardSphereEigenIndex b a) : 0 ≤ p i := div_nonneg (sq_nonneg _) hSpos.le
  have hE : HasSum (fun i ↦ E i * p i) (Q / S) := by
    simpa only [p, mul_div_assoc] using hMean.div_const S
  have hW : HasSum (fun i ↦ boltzmannWeight E T i * p i) (M / S) := by
    simpa only [p, mul_div_assoc] using hHeat.div_const S
  have hj := exp_neg_div_le_weighted_sum T E p hp₀ hp hE le_rfl hW.summable
  rw [hW.tsum_eq] at hj
  rw [mul_comm S]
  exact (le_div_iff₀ hSpos).mp hj

end
end BoseEinstein
