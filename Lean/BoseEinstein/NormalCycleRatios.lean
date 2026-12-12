import BoseEinstein.OpenCycleRatio
import BoseEinstein.NormalMomentum
import BoseEinstein.NormalCycles
import BoseEinstein.Transition

/-!
# Normal-phase occupation counts from partition ratios

The integrated open-path estimate controls the expected occupation
of each momentum. A geometric partition-ratio bound therefore implies
the normal-phase input for Corollary 2 and the vanishing low-momentum
fraction in the normal phase.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

theorem interactionPartitionFunction_nonneg (b : Box) (v : Interaction) (T : Temperature) :
    0 ≤ interactionPartitionFunction b v T := by
  cases v <;> exact tsum_nonneg (fun j ↦ (boltzmannWeight_pos _ T j).le)

/-- The integrated bound in terms of the actual partition ratios for each length. -/
theorem modeMeanCount_le_sum_partitionRatios (b : Box) (v : Interaction) (T : Temperature)
    (hN : 0 < b.particles) (hZ : 0 < interactionPartitionFunction b v T) (q : Mode) :
    modeMeanCount (canonicalOccupationLaw v) b T q ≤
      ∑ k : Fin b.particles,
        interactionPartitionFunction (b.withParticles (b.particles - (k.val + 1))) v T /
          interactionPartitionFunction b v T := by
  let Z := interactionPartitionFunction b v T
  let W (k : Fin b.particles) :=
    interactionPartitionFunction (b.withParticles (b.particles - (k.val + 1))) v T
  let μ : Measure (Occupation b.particles) := canonicalOccupationLaw v b T
  have hcount : Integrable (fun n : Occupation b.particles ↦ (n.counts q : ℝ)) μ :=
    (integrable_const (b.particles : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall (fun n ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast count_le_particles n q))
  have hW (k : Fin b.particles) : 0 ≤ W k := interactionPartitionFunction_nonneg _ v T
  have hprod :
      ENNReal.ofReal (Z * modeMeanCount (canonicalOccupationLaw v) b T q) ≤
        ENNReal.ofReal (∑ k : Fin b.particles, W k) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hW k), ENNReal.ofReal_mul hZ.le, modeMeanCount,
      ofReal_integral_eq_lintegral_ofReal hcount (Eventually.of_forall (fun _ ↦ Nat.cast_nonneg _))]
    exact canonicalModeMean_mul_partition_le_sum_partitions b v T hZ ⟨0, hN⟩ q
  change _ ≤ ∑ k : Fin b.particles, W k / Z
  rw [← Finset.sum_div]
  exact (le_div_iff₀ hZ).mpr (by
    rw [mul_comm]
    exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg (fun k _ ↦ hW k))).mp hprod)

/-- Under geometric decay of the deletion ratios, every physical mode
has bounded mean count uniformly in the particle number. -/
theorem modeMeanCount_le_geometric_of_partitionRatios (b : Box) (v : Interaction) (T : Temperature)
    (hN : 0 < b.particles) (hZ : 0 < interactionPartitionFunction b v T)
    {C z : ℝ} (hC : 0 ≤ C) (hz : 0 ≤ z) (hz₁ : z < 1)
    (hratio : ∀ k ≤ b.particles,
      interactionPartitionFunction (b.withParticles (b.particles - k)) v T /
        interactionPartitionFunction b v T ≤ C * z ^ k) (q : Mode) :
    modeMeanCount (canonicalOccupationLaw v) b T q ≤ C * z / (1 - z) := by
  have hb : b.withParticles b.particles = b := by cases b; rfl
  apply count_le_geometric_of_cycleRatios (N := b.particles)
    (Z := fun j ↦ interactionPartitionFunction (b.withParticles j) v T) hC hz hz₁
  · rw [hb, ← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      interactionPartitionFunction (b.withParticles (b.particles - (k + 1))) v T /
        interactionPartitionFunction b v T)]
    exact modeMeanCount_le_sum_partitionRatios b v T hN hZ q
  · simpa only [hb] using hratio

private theorem particles_mul_meanFraction_zero_eq (law : OccupationLaw) (b : Box)
    (T : Temperature) (hN : 0 < b.particles) :
    (b.particles : ℝ) * meanFraction law b T 0 = modeMeanCount law b T 0 := by
  unfold meanFraction modeMeanCount
  simp only [Occupation.fraction_zero, integral_div]
  rw [← mul_div_assoc, mul_comm]
  exact mul_div_cancel_right₀ _ (show 0 < (b.particles : ℝ) from Nat.cast_pos.mpr hN).ne'

/-- A thermodynamic geometric ratio estimate implies the normal-phase count
bound used in Corollary 2. -/
theorem normalPhaseCountEstimate_of_partitionRatios (v : Interaction)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ T : Temperature,
      (1 + ε) * idealTemperature ρ ≤ T.val →
        ∃ C z : ℝ, 0 ≤ C ∧ 0 ≤ z ∧ z < 1 ∧ ∀ᶠ b in thermodynamic ρ,
          0 < interactionPartitionFunction b v T ∧ ∀ k ≤ b.particles,
            interactionPartitionFunction (b.withParticles (b.particles - k)) v T /
              interactionPartitionFunction b v T ≤ C * z ^ k) :
    NormalPhaseCountEstimate (canonicalOccupationLaw v) := by
  intro ε hε
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)), h ε hε] with ρ hρ hT
  intro T htemp
  obtain ⟨C, z, hC, hz, hz₁, hrat⟩ := hT T htemp
  refine ⟨C * z / (1 - z), ?_⟩
  filter_upwards [eventually_particles_pos (show 0 < ρ from hρ), hrat] with b hN hb
  rw [particles_mul_meanFraction_zero_eq _ b T hN]
  exact modeMeanCount_le_geometric_of_partitionRatios b v T hN hb.1 hC hz hz₁ hb.2 0

end
end BoseEinstein
