import BoseEinstein.CuttingRetainedEntropy
import BoseEinstein.CuttingNumberLoss

/-!
# Retained trial states at the cost of the periodic spectral mixture
-/

namespace BoseEinstein

open scoped InnerProductSpace

noncomputable section

/-- A normalized finite-energy distribution over retained Dirichlet states. -/
structure CuttingRetainedTrial (b : Box) (v : Interaction) (w : ℝ) where
  weight : CuttingRetainedIndex b v w → ℝ
  nonneg : ∀ a, 0 ≤ weight a
  mass : HasSum weight 1
  summable_energy : Summable (fun a ↦ weight a * cuttingRetainedOutcomeEnergy b v w a)
  summable_entropy : Summable (fun a ↦ Real.negMulLog (weight a))

/-- Mean particle number of the Dirichlet trial. -/
def CuttingRetainedTrial.meanParticles {b : Box} {v : Interaction} {w : ℝ}
    (r : CuttingRetainedTrial b v w) : ℝ :=
  ∑' a, r.weight a * (a.1.val : ℝ)

/-- Expected energy minus temperature times Shannon entropy. -/
def CuttingRetainedTrial.freeEnergy {b : Box} {v : Interaction} {w : ℝ}
    (r : CuttingRetainedTrial b v w) (T : Temperature) : ℝ :=
  (∑' a, r.weight a * cuttingRetainedOutcomeEnergy b v w a) -
    T.val * ∑' a, Real.negMulLog (r.weight a)

private theorem one_le_cuttingHeatTrace (L : SideLength) (T : Temperature) : 1 ≤ oneParticleHeatTrace L T := by
  have h := (summable_oneParticleBoltzmannWeight L T).le_tsum 0 (fun _ _ ↦ Real.exp_nonneg _)
  have h0 : oneParticleBoltzmannWeight L T 0 = 1 := by
    simp [oneParticleBoltzmannWeight, momentumNorm]
  rw [h0] at h
  exact h

private theorem cuttingRetainedCountEnergy_summable (b : Box) (v : Interaction) (w : ℝ)
    {q : CuttingOutcome b v w → ℝ} (hq : ∀ a, 0 ≤ q a) (hQ : Summable q)
    (hE : Summable (fun a ↦ q a * cuttingOutcomeEnergy b v w a)) :
    Summable (fun a ↦ discreteMarginal (cuttingRetainedOutcome b v w) q a * cuttingRetainedOutcomeEnergy b v w a) := by
  let key := cuttingRetainedOutcome b v w
  let E := cuttingRetainedOutcomeEnergy b v w
  have h : Summable (fun a ↦ q a * E (key a)) :=
    hE.of_nonneg_of_le (fun a ↦ mul_nonneg (hq a) (cuttingDirichletEnergy_nonneg _ _ _ _)) (fun a ↦
      mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right
        (occupationKineticEnergy_nonneg _ _)).trans_eq (cuttingOutcomeEnergy_eq_parts b v w a).symm) (hq a))
  exact (hasSum_discreteMarginal_mul key hQ E h.hasSum).summable

private theorem cuttingRetainedTrial_meanParticles_add_discarded (b : Box) (v : Interaction) (w : ℝ)
    (q : CuttingOutcome b v w → ℝ) (hq : ∀ a, 0 ≤ q a) (hQ : HasSum q 1)
    (hM : Summable (fun a ↦ q a * (cuttingDiscardedCount a.1 : ℝ))) :
    (∑' a, discreteMarginal (cuttingRetainedOutcome b v w) q a * (a.1.val : ℝ)) +
      (∑' a, q a * (cuttingDiscardedCount a.1 : ℝ)) = (b.particles : ℝ) := by
  let key := cuttingRetainedOutcome b v w
  let n (a : CuttingRetainedIndex b v w) := (a.1.val : ℝ)
  have hN (a : CuttingOutcome b v w) :
      n (key a) + (cuttingDiscardedCount a.1 : ℝ) = (b.particles : ℝ) := by
    change (cuttingRetainedCount a.1 : ℝ) + _ = _
    exact_mod_cast cuttingRetainedCount_add_discardedCount a.1
  have hP := hQ.mul_right (b.particles : ℝ)
  have hW : Summable (fun a ↦ q a * n (key a)) :=
    hP.summable.of_nonneg_of_le (fun a ↦ mul_nonneg (hq a) (Nat.cast_nonneg _)) (fun a ↦
      mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (Nat.cast_nonneg (cuttingDiscardedCount a.1))).trans_eq
        (hN a)) (hq a))
  have h := hasSum_discreteMarginal_mul key hQ.summable n hW.hasSum
  change (∑' a, discreteMarginal key q a * n a) + _ = _
  rw [h.tsum_eq]
  apply (hW.hasSum.add hM.hasSum).unique
  have hi (a : CuttingOutcome b v w) :
      q a * n (key a) + q a * (cuttingDiscardedCount a.1 : ℝ) = q a * (b.particles : ℝ) := by
    rw [← mul_add, hN]
  simpa only [one_mul] using hP.congr_fun hi

set_option maxHeartbeats 850000 in
/-- Cutting a periodic spectral mixture with a suitable common translation
retains its free energy up to the seam and discarded-particle terms. -/
theorem exists_cuttingRetainedTrial_of_spectralWeights :
    ∃ C > (0 : ℝ), ∀ {I : Type*} (b : Box) (v : Interaction) (T : Temperature) (w ε penalty : ℝ),
      0 < w → 0 < ε → 0 ≤ penalty →
      ∀ (u : I → Jet b), (∀ i, u i ∈ formDomain b v) → Orthonormal ℂ (fun i ↦ (u i).1) →
      ∀ (p : I → ℝ), (∀ i, 0 ≤ p i) → HasSum p 1 →
      Summable (fun i ↦ p i * quadraticEnergy b v (u i)) →
      Summable (fun i ↦ Real.negMulLog (p i)) →
      ∃ r : CuttingRetainedTrial b v w,
        0 ≤ (b.particles : ℝ) - r.meanParticles ∧
        (b.particles : ℝ) - r.meanParticles ≤ (b.particles : ℝ) * (6 * w / b.side.val) + ε ∧
        r.freeEnergy T ≤
          ((∑' i, p i * quadraticEnergy b v (u i)) - T.val * ∑' i, Real.negMulLog (p i)) +
          C * b.particles / w ^ 2 +
          T.val * (((b.particles : ℝ) * (6 * w / b.side.val) + ε) *
            (penalty + Real.log (2 * oneParticleHeatTrace b.side T)) +
            (Real.log 2 + b.particles * Real.log (1 + Real.exp (-penalty)))) := by
  obtain ⟨C, hC, hEnergy⟩ := exists_cuttingSpectral_energy_le
  refine ⟨C, hC, fun {I} b v T w ε penalty hw hε hpen u hU hOrtho p hp hP hS hEntropy ↦ ?_⟩
  obtain ⟨z, hCountₛ, hCount⟩ := exists_cuttingSpectralTranslation_discardedCount_le b v hw hε u hU
    hOrtho.norm_eq_one p hp hP
  let t (i : I) := cuttingTranslationJet b (-z) (u i)
  let K := (b.particles : ℝ) * (6 * w / b.side.val) + ε
  let key := cuttingRetainedOutcome b v w
  let q := cuttingSpectralWeights b v hw t p
  have ht (i : I) : t i ∈ formDomain b v := cuttingTranslationJet_mem_formDomain b v (-z) (hU i)
  have htOrtho : Orthonormal ℂ (fun i ↦ (t i).1) :=
    (cuttingTranslationL2 b (-z)).orthonormal_comp_iff.mpr hOrtho
  have htE (i : I) : quadraticEnergy b v (t i) = quadraticEnergy b v (u i) :=
    quadraticEnergy_cuttingTranslationJet b v (-z) (u i)
  have htS : Summable (fun i ↦ p i * quadraticEnergy b v (t i)) := by
    simpa only [htE] using hS
  obtain ⟨hEₛ, hE⟩ := hEnergy b v w hw t ht htOrtho.norm_eq_one p hp hP htS
  simp_rw [htE] at hE
  have hq := cuttingSpectralWeights_nonneg b v hw t p hp
  have hQ := cuttingSpectralWeights_hasSum b v hw t ht htOrtho.norm_eq_one p hp hP
  obtain ⟨hQS, hRS, hF⟩ := cuttingRetained_freeEnergy_le b v w T penalty q hq hQ hEₛ
  let r : CuttingRetainedTrial b v w :=
    ⟨discreteMarginal key q, discreteMarginal_nonneg key hq, discreteMarginal_hasSum key hQ,
      cuttingRetainedCountEnergy_summable b v w hq hQ.summable hEₛ, hRS⟩
  have hMean := cuttingRetainedTrial_meanParticles_add_discarded b v w q hq hQ hCountₛ
  have hDiscard : (b.particles : ℝ) - r.meanParticles = ∑' a, q a * (cuttingDiscardedCount a.1 : ℝ) := by
    change (b.particles : ℝ) - (∑' a, discreteMarginal key q a * (a.1.val : ℝ)) = _
    linarith only [hMean]
  have hEnt := cuttingSpectralWeights_entropy_ge b v hw t ht htOrtho p hp hP hEntropy hQS
  have hLog : 0 ≤ penalty + Real.log (2 * oneParticleHeatTrace b.side T) :=
    add_nonneg hpen (Real.log_nonneg (by linarith [one_le_cuttingHeatTrace b.side T]))
  have hc : (∑' a, q a * (cuttingDiscardedCount a.1 : ℝ)) *
      (penalty + Real.log (2 * oneParticleHeatTrace b.side T)) ≤
      K * (penalty + Real.log (2 * oneParticleHeatTrace b.side T)) :=
    mul_le_mul_of_nonneg_right hCount hLog
  refine ⟨r, ?_, ?_, ?_⟩
  · rw [hDiscard]
    exact tsum_nonneg (fun a ↦ mul_nonneg (hq a) (Nat.cast_nonneg _))
  · rw [hDiscard]
    exact hCount
  · change r.freeEnergy T ≤ _ at hF
    have hEntT := mul_le_mul_of_nonneg_left hEnt T.property.le
    have hcT := mul_le_mul_of_nonneg_left hc T.property.le
    simp only [K, mul_add T.val] at hcT hF ⊢
    linarith only [hF, hE, hEntT, hcT]

end
end BoseEinstein
