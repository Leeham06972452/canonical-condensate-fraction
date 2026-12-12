import BoseEinstein.CuttingGibbsVariational
import BoseEinstein.IdealAnnulusFormTrace

/-!
# Physical variational comparison for spectral mixtures
-/

namespace BoseEinstein

open scoped InnerProductSpace

noncomputable section

/-- An orthonormal mixture in the physical form domain has free energy at
least that of the canonical Gibbs state. -/
theorem canonicalFreeEnergy_le_orthonormal_trial {I : Type*}
    (b : Box) (v : Interaction) (T : Temperature)
    (trial : I → hilbertFormDomain b v) (hTrial : Orthonormal ℂ (formEmbedding b v ∘ trial))
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : HasSum p 1)
    {A : ℝ} (hA : HasSum (fun i ↦ p i * quadraticEnergy b v (hilbertJetEquiv b (trial i).val)) A) :
    0 < interactionPartitionFunction b v T ∧
      Summable (fun i ↦ Real.negMulLog (p i)) ∧
      canonicalFreeEnergy b v T ≤ A - T.val * (∑' i, Real.negMulLog (p i)) := by
  classical
  let E (i : I) := quadraticEnergy b v (hilbertJetEquiv b (trial i).val)
  have hTrace := interactionPartitionFunction_ge_of_formTrials b v T trial E hTrial (fun _ ↦ le_rfl)
  have hS : Summable (boltzmannWeight E T) := by
    apply summable_of_sum_le (c := interactionPartitionFunction b v T) (fun i ↦ (boltzmannWeight_pos E T i).le)
    intro s
    let r (i : ↑s) := trial i.val
    have hR : Orthonormal ℂ (formEmbedding b v ∘ r) :=
      hTrial.comp (fun i : ↑s ↦ i.val) Subtype.val_injective
    have h := interactionPartitionFunction_ge_of_formTrials b v T r (fun i ↦ E i.val) hR (fun _ ↦ le_rfl)
    rw [← Finset.sum_coe_sort s (boltzmannWeight E T)]
    simpa only [partitionFunction, tsum_fintype, boltzmannWeight] using h
  have hI : Nonempty I := by
    by_contra h
    let _ : IsEmpty I := not_nonempty_iff.1 h
    have h := hP.tsum_eq
    simp at h
  obtain ⟨i⟩ := hI
  have hZ : 0 < partitionFunction E T :=
    (boltzmannWeight_pos E T i).trans_le (hS.le_tsum i (fun j _ ↦ (boltzmannWeight_pos E T j).le))
  obtain ⟨hS', hF⟩ := spectralFreeEnergy_le_meanEnergy_sub_entropy E p T hp hP hA hS hZ
  exact ⟨hZ.trans_le hTrace, hS',
    (mul_le_mul_of_nonpos_left (Real.log_le_log hZ hTrace) (neg_nonpos.2 T.property.le)).trans hF⟩

/-- A negative fugacity bounds the canonical free energy below by an
affine function of the number, even for sectors at high density. -/
theorem canonicalFreeEnergy_ge_fugacity_affine (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) :
    -(T.val * Real.log 2 * b.particles + T.val * oneParticleHeatTrace b.side T) ≤ canonicalFreeEnergy b v T := by
  have hz : 0 < (1 / 2 : ℝ) ^ b.particles := by positivity
  have hTrace : (1 / 2 : ℝ) ^ b.particles * interactionPartitionFunction b v T ≤
      Real.exp (oneParticleHeatTrace b.side T) :=
    (mul_le_mul_of_nonneg_left (interactionPartitionFunction_le_ideal b v T) hz.le).trans
      (by simpa only [show 2 * (1 / 2 : ℝ) = 1 by norm_num, one_mul] using
        idealPartitionFunction_fugacity_bound b T (z := 1 / 2) (by norm_num) le_rfl)
  have h := Real.log_le_log (mul_pos hz hZ) hTrace
  rw [Real.log_mul hz.ne' hZ.ne', Real.log_pow, Real.log_exp,
    Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0), Real.log_one, zero_sub] at h
  have hLog : Real.log (interactionPartitionFunction b v T) ≤
      (b.particles : ℝ) * Real.log 2 + oneParticleHeatTrace b.side T := by linarith only [h]
  unfold canonicalFreeEnergy
  exact (show -(T.val * Real.log 2 * b.particles + T.val * oneParticleHeatTrace b.side T) =
        -T.val * ((b.particles : ℝ) * Real.log 2 + oneParticleHeatTrace b.side T) by ring).le.trans
    (mul_le_mul_of_nonpos_left hLog (neg_nonpos.2 T.property.le))

end
end BoseEinstein
