import BoseEinstein.FockSpectralComparison
import BoseEinstein.FockNumberDephasing

/-!
# Plane-wave measurement of spectral trials in a particle sector
-/

namespace BoseEinstein

open MeasureTheory
open scoped InnerProductSpace ENNReal

noncomputable section

set_option maxHeartbeats 1050000 in
/-- A nonnegative basis observable has the same mean under the measured weights
as under the spectral average of its expectations in the individual states. -/
theorem hasSum_spectralBasisWeights_observable
    {I Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : HilbertBasis Ω ℂ H) (ψ : I → H) (hψ : ∀ i, ‖ψ i‖ = 1)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : HasSum p 1)
    (f : Ω → ℝ) (hf : ∀ k, 0 ≤ f k) {e : I → ℝ} {E : ℝ}
    (hRow : ∀ i, HasSum (fun k ↦ f k * ‖B.repr (ψ i) k‖ ^ 2) (e i))
    (hE : HasSum (fun i ↦ p i * e i) E) :
    HasSum (fun k ↦ spectralBasisWeights B ψ p k * f k) E := by
  let A (i : I) (k : Ω) := ‖B.repr (ψ i) k‖ ^ 2
  let F (ik : I × Ω) := p ik.1 * A ik.1 ik.2 * f ik.2
  have hA (i : I) (k : Ω) : 0 ≤ A i k := sq_nonneg _
  have hRowMass (i : I) : HasSum (A i) 1 := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr (ψ i))
    simpa only [A, ENNReal.toReal_ofNat, Real.rpow_two, B.repr.norm_map, hψ i, one_pow] using h
  have hColMass (k : Ω) : HasSum (fun i ↦ p i * A i k) (spectralBasisWeights B ψ p k) :=
    (hP.summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hp i) (hA i k))
      (fun i ↦ mul_le_of_le_one_right (hp i) (le_hasSum (hRowMass i) k (fun j _ ↦ hA i j)))).hasSum
  have hRows (i : I) : HasSum (fun k ↦ F (i, k)) (p i * e i) := by
    refine ((hRow i).mul_left (p i)).congr_fun (fun k ↦ ?_)
    dsimp only [F, A]
    ring
  have hColumns (k : Ω) : HasSum (fun i ↦ F (i, k)) (spectralBasisWeights B ψ p k * f k) :=
    (hColMass k).mul_right (f k)
  have hF : Summable F :=
    (summable_prod_of_nonneg (show 0 ≤ F from fun ik ↦ mul_nonneg (mul_nonneg (hp ik.1) (hA ik.1 ik.2)) (hf ik.2))).2
      ⟨fun i ↦ (hRows i).summable, hE.summable.congr (fun i ↦ (hRows i).tsum_eq.symm)⟩
  have hTotal : HasSum F E := ((hF.hasSum.prod_fiberwise hRows).unique hE) ▸ hF.hasSum
  have hReverse : HasSum (fun ki : Ω × I ↦ F ki.swap) E := (Equiv.prodComm Ω I).hasSum_iff.2 hTotal
  exact hReverse.prod_fiberwise hColumns

/-- Occupation probabilities of the plane-wave measurement in a sector. -/
def SectorSpectralTrial.modeProbability {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) : Occupation b.particles → ℝ :=
  spectralBasisWeights (occupationBasis b) (formEmbedding b v ∘ s.state) s.weight

theorem SectorSpectralTrial.modeProbability_nonneg {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (k : Occupation b.particles) : 0 ≤ s.modeProbability k :=
  tsum_nonneg (fun i ↦ mul_nonneg (s.weight_nonneg i) (sq_nonneg _))

theorem SectorSpectralTrial.modeProbability_hasSum {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) : HasSum s.modeProbability 1 := by
  have h := hasSum_spectralBasisWeights_observable (occupationBasis b) (formEmbedding b v ∘ s.state)
    s.orthonormal_state.norm_eq_one s.weight s.weight_nonneg s.weight_sum (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (e := fun _ ↦ 1) (E := 1)
  have hRow (i : s.Index) : HasSum
      (fun k ↦ (1 : ℝ) * ‖(occupationBasis b).repr ((formEmbedding b v ∘ s.state) i) k‖ ^ 2) 1 := by
    have hNorm := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      ((occupationBasis b).repr ((formEmbedding b v ∘ s.state) i))
    simpa only [one_mul, ENNReal.toReal_ofNat, Real.rpow_two, (occupationBasis b).repr.norm_map,
      s.orthonormal_state.norm_eq_one i, one_pow] using hNorm
  simpa only [SectorSpectralTrial.modeProbability, mul_one] using
    h hRow (s.weight_sum.congr_fun (fun _ ↦ mul_one _))

/-- The measured kinetic expectation equals the spectral mean of the
kinetic form. The full interacting quadratic energy bounds it. -/
theorem SectorSpectralTrial.modeMeanKinetic_le_energy {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) :
    Summable (fun k ↦ s.modeProbability k * occupationKineticEnergy b.side k) ∧
      (∑' k, s.modeProbability k * occupationKineticEnergy b.side k) ≤ s.energy := by
  let e (i : s.Index) := ∑ p : Direction b, ‖(hilbertJetEquiv b (s.state i).val).2 p‖ ^ 2
  have hE : Summable (fun i ↦ s.weight i * e i) := s.energy_summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (s.weight_nonneg i) (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)))
    (fun i ↦ mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (integral_nonneg (fun X ↦ mul_nonneg (v.pairEnergy_nonneg b X) (sq_nonneg _)))) (s.weight_nonneg i))
  have h := hasSum_spectralBasisWeights_observable (occupationBasis b) (formEmbedding b v ∘ s.state)
    s.orthonormal_state.norm_eq_one s.weight s.weight_nonneg s.weight_sum (occupationKineticEnergy b.side)
    (occupationKineticEnergy_nonneg b.side) (fun i ↦ formEmbedding_kinetic_hasSum b v (s.state i)) hE.hasSum
  refine ⟨h.summable, h.tsum_eq.le.trans ?_⟩
  exact hE.tsum_le_tsum (fun i ↦ mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (integral_nonneg (fun X ↦ mul_nonneg (v.pairEnergy_nonneg b X) (sq_nonneg _)))) (s.weight_nonneg i))
    s.energy_summable

theorem SectorSpectralTrial.entropy_le_modeEntropy {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (T : Temperature)
    (hS : Summable (fun k ↦ Real.negMulLog (s.modeProbability k))) :
    s.entropy ≤ ∑' k, Real.negMulLog (s.modeProbability k) := by
  have hSE := (s.canonicalFreeEnergy_le T).2.1
  have hL (i) : 0 ≤ Real.negMulLog (s.weight i) := Real.negMulLog_nonneg (s.weight_nonneg i)
    (le_hasSum s.weight_sum i (fun j _ ↦ s.weight_nonneg j))
  have hR (i) : 0 ≤ Real.negMulLog (s.modeProbability i) := Real.negMulLog_nonneg (s.modeProbability_nonneg i)
    (le_hasSum s.modeProbability_hasSum i (fun j _ ↦ s.modeProbability_nonneg j))
  have h := spectralShannonEntropy_le_basisWeights (occupationBasis b) (formEmbedding b v ∘ s.state)
    s.orthonormal_state s.weight s.weight_nonneg s.weight_sum hSE hS
  change spectralShannonEntropy s.weight ≤ spectralShannonEntropy s.modeProbability at h
  unfold spectralShannonEntropy at h
  rw [← ENNReal.ofReal_tsum_of_nonneg hL hSE, ← ENNReal.ofReal_tsum_of_nonneg hR hS] at h
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hR)).1 h

end
end BoseEinstein
