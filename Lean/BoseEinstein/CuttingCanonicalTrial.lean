import BoseEinstein.CuttingSpectralTrial
import BoseEinstein.CuttingCanonicalEigenjets

/-!
# Cutting the physical canonical Gibbs state
-/

namespace BoseEinstein

open scoped InnerProductSpace

noncomputable section

/-- The canonical Gibbs mean energy minus temperature times entropy equals
the free energy of its partition trace. -/
theorem energy_sub_entropy_gibbsEnergyWeight {I : Type*} (E : I → ℝ) (T : Temperature)
    (hE : ∀ i, 0 ≤ E i) (hZ : 0 < partitionFunction E T)
    (hS : Summable (boltzmannWeight E T))
    (hS₂ : Summable (boltzmannWeight E (doubleTemperature T))) :
    Summable (fun i ↦ Real.negMulLog (gibbsEnergyWeight E T i)) ∧
      (∑' i, gibbsEnergyWeight E T i * E i) -
        T.val * (∑' i, Real.negMulLog (gibbsEnergyWeight E T i)) =
          -T.val * Real.log (partitionFunction E T) := by
  let p := gibbsEnergyWeight E T
  let Z := partitionFunction E T
  have hP := hasSum_gibbsEnergyWeight E T hZ hS
  have hM := (summable_gibbsEnergyMoment E T hE hZ hS₂).congr (fun i ↦ mul_comm (E i) (p i))
  have hLog (i : I) : -Real.log (p i) = E i / T.val + Real.log Z := by
    unfold p gibbsEnergyWeight boltzmannWeight
    rw [Real.log_div (Real.exp_ne_zero _) hZ.ne', Real.log_exp]
    change -(-E i / T.val - Real.log Z) = _
    ring
  have hEntropy : HasSum (fun i ↦ Real.negMulLog (p i))
      ((∑' i, p i * E i) / T.val + Real.log Z) := by
    have h := (hM.hasSum.div_const T.val).add (hP.mul_right (Real.log Z))
    rw [one_mul] at h
    refine h.congr_fun (fun i ↦ ?_)
    change Real.negMulLog (p i) = (p i * E i) / T.val + p i * Real.log Z
    rw [show Real.negMulLog (p i) = p i * -Real.log (p i) by unfold Real.negMulLog; ring, hLog i]
    ring
  refine ⟨hEntropy.summable, ?_⟩
  change (∑' i, p i * E i) - T.val * ∑' i, Real.negMulLog (p i) = -T.val * Real.log Z
  rw [hEntropy.tsum_eq, mul_add, mul_div_cancel₀ _ T.property.ne']
  ring

set_option maxHeartbeats 850000 in
/-- A canonical Gibbs box gives a retained Dirichlet trial with small particle
loss and an explicit seam and entropy error, for either physical interaction. -/
theorem exists_cuttingRetainedTrial_of_canonical :
    ∃ C > (0 : ℝ), ∀ (b : Box) (v : Interaction) (T : Temperature) (w ε penalty : ℝ),
      0 < w → 0 < ε → 0 ≤ penalty → 0 < interactionPartitionFunction b v T →
      ∃ r : CuttingRetainedTrial b v w,
        0 ≤ (b.particles : ℝ) - r.meanParticles ∧
        (b.particles : ℝ) - r.meanParticles ≤ (b.particles : ℝ) * (6 * w / b.side.val) + ε ∧
        r.freeEnergy T ≤ canonicalFreeEnergy b v T + C * b.particles / w ^ 2 +
          T.val * (((b.particles : ℝ) * (6 * w / b.side.val) + ε) *
            (penalty + Real.log (2 * oneParticleHeatTrace b.side T)) +
            (Real.log 2 + b.particles * Real.log (1 + Real.exp (-penalty)))) := by
  obtain ⟨C, hC, hTrial⟩ := exists_cuttingRetainedTrial_of_spectralWeights
  refine ⟨C, hC, fun b v T w ε penalty hw hε hpen hZ ↦ ?_⟩
  have h (I : Type) (E : I → ℝ) (u : I → Jet b)
      (hForm : ∀ i, u i ∈ formDomain b v) (hOrtho : Orthonormal ℂ (fun i ↦ (u i).1))
      (hFormE : ∀ i, quadraticEnergy b v (u i) = E i)
      (hS : Summable (boltzmannWeight E T))
      (hS₂ : Summable (boltzmannWeight E (doubleTemperature T)))
      (hZeq : partitionFunction E T = interactionPartitionFunction b v T) :
      ∃ r : CuttingRetainedTrial b v w,
        0 ≤ (b.particles : ℝ) - r.meanParticles ∧
        (b.particles : ℝ) - r.meanParticles ≤ (b.particles : ℝ) * (6 * w / b.side.val) + ε ∧
        r.freeEnergy T ≤ canonicalFreeEnergy b v T + C * b.particles / w ^ 2 +
          T.val * (((b.particles : ℝ) * (6 * w / b.side.val) + ε) *
            (penalty + Real.log (2 * oneParticleHeatTrace b.side T)) +
            (Real.log 2 + b.particles * Real.log (1 + Real.exp (-penalty)))) := by
    let p := gibbsEnergyWeight E T
    have hZ₀ : 0 < partitionFunction E T := hZeq.symm ▸ hZ
    have hE (i : I) : 0 ≤ E i := hFormE i ▸ quadraticEnergy_nonneg b v (u i)
    have hp (i : I) : 0 ≤ p i := div_nonneg (boltzmannWeight_pos E T i).le hZ₀.le
    have hP := hasSum_gibbsEnergyWeight E T hZ₀ hS
    obtain ⟨hEnt, hCost⟩ := energy_sub_entropy_gibbsEnergyWeight E T hE hZ₀ hS hS₂
    have hSum : Summable (fun i ↦ p i * quadraticEnergy b v (u i)) := by
      refine (summable_gibbsEnergyMoment E T hE hZ₀ hS₂).congr (fun i ↦ ?_)
      rw [hFormE i, mul_comm]
    obtain ⟨r, hLoss₀, hLoss, hR⟩ := hTrial b v T w ε penalty hw hε hpen u hForm hOrtho p hp hP hSum hEnt
    simp_rw [hFormE] at hR
    rw [hCost, hZeq] at hR
    exact ⟨r, hLoss₀, hLoss, hR⟩
  cases v with
  | bounded v =>
    exact h (BoundedEigenIndex b v) (boundedEigenenergy b v) (boundedEigenJet b v)
      (boundedEigenJet_mem_formDomain b v) (orthonormal_boundedEigenJet_fst b v)
      (quadraticEnergy_boundedEigenJet b v) (boundedBoltzmannTrace b v T).1
      (boundedBoltzmannTrace b v (doubleTemperature T)).1 rfl
  | hardSphere a =>
    exact h (HardSphereEigenIndex b a) (hardSphereEigenenergy b a) (hardSphereEigenJet b a)
      (hardSphereEigenJet_mem_formDomain b a) (orthonormal_hardSphereEigenJet_fst b a)
      (quadraticEnergy_hardSphereEigenJet b a) (hardSphereBoltzmannTrace b a T).1
      (hardSphereBoltzmannTrace b a (doubleTemperature T)).1 rfl

end
end BoseEinstein
