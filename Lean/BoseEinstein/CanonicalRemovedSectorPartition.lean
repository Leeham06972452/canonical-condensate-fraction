import BoseEinstein.CanonicalPhysicalRemovalSupportingLine
import BoseEinstein.CanonicalDensityDilationGeneral
import BoseEinstein.CanonicalMarkedColdPartitionInterpolation

/-! # Uniform partition comparisons for the removed sectors -/

namespace BoseEinstein

open Filter OAI.HardSphere
open scoped Topology

noncomputable section

/-- Every sector reached by removing particles from the actual canonical
box has positive partition function for all sufficiently large boxes. -/
theorem eventually_canonicalRemoved_partition_pos {ι : Type*} {F : Filter ι}
    (v : Interaction) (ρ : ι → ℝ) (T : ι → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ F (𝓝 0)) :
    ∀ᶠ i in F, ∀ᶠ b in thermodynamic (ρ i), ∀ j ≤ b.particles,
      0 < interactionPartitionFunction (b.withParticles j) v (T i) := by
  cases v with
  | bounded w =>
    exact Eventually.of_forall fun i ↦ Eventually.of_forall fun b j _ ↦ boundedPartitionFunction_pos _ w (T i)
  | hardSphere a =>
    have hSmall : ∀ᶠ i in F, 8 * (2 * ρ i) * (20 * a.val) ^ 3 ≤ 1 := by
      have h := (((hρ₀.const_mul 2).const_mul 8).mul_const ((20 * a.val) ^ 3))
      simp only [mul_zero, zero_mul] at h
      exact ((tendsto_order.1 h).2 1 zero_lt_one).mono fun _ hi ↦ hi.le
    filter_upwards [hSmall] with i hi
    have hD := (tendsto_order.1 (tendsto_density_thermodynamic (ρ i))).2 (2 * ρ i) (by linarith only [hρ i])
    filter_upwards [hD, (tendsto_side_thermodynamic (ρ i)).eventually (eventually_ge_atTop (20 * a.val))]
      with b hb hSide j hj
    apply hardSpherePartitionFunction_pos_of_dilute_density (b.withParticles j) a (T i) hi hSide
    exact (Nat.cast_le.mpr hj).trans ((div_le_iff₀ b.volume_pos).1 hb.le)

/-- In the density-scaled cold trace the interpolation factor on a removed
sector costs at most the exponential of the short duration times the
scattering-scale removal slope. This also gives positivity in both sectors. -/
theorem eventually_scaledCanonicalRemovalRatio_rpow_le {ι : Type*} {F : Filter ι}
    (v : Interaction) (ρ : ι → ℝ) (T : ι → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ F (𝓝 0)) {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hRatio : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) F (𝓝 θ)) :
    ∀ᶠ i in F, ∀ᶠ b in thermodynamic (ρ i),
      let B := scaledBox (hρ i) b
      let w := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      ∀ k ≤ B.particles, let A := B.withParticles (B.particles - k)
        0 < interactionPartitionFunction A w τ ∧ 0 < interactionPartitionFunction B w τ ∧
          ∀ s ≥ 0, (interactionPartitionFunction A w τ / interactionPartitionFunction B w τ) ^ (s / τ.val⁻¹) ≤
            Real.exp (s * ((108 / rescaledKineticCoefficient * w.scatteringLength) * k)) := by
  filter_upwards [eventually_canonicalRemoved_partition_pos v ρ T hρ hρ₀,
    eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀ hθ hθ₁ hRatio]
    with i hi hF
  filter_upwards [hi, hF] with b hZ hBound
  intro B w τ k hk A
  have hFull : 0 < interactionPartitionFunction B w τ := by
    change 0 < interactionPartitionFunction (scaledBox (hρ i) b) w τ
    rw [interactionPartitionFunction_densityDilation]
    simpa only [show b.withParticles b.particles = b by cases b; rfl] using hZ b.particles le_rfl
  have hBath : 0 < interactionPartitionFunction A w τ := by
    change 0 < interactionPartitionFunction (scaledBox (hρ i) (b.withParticles (b.particles - k))) w τ
    rw [interactionPartitionFunction_densityDilation]
    exact hZ _ (Nat.sub_le _ _)
  refine ⟨hBath, hFull, fun s hs ↦ canonicalPartitionRatio_rpow_le_of_freeEnergy_difference A B w τ hs
    hBath hFull ?_⟩
  exact sub_le_comm.mp (hBound k hk)

end
end BoseEinstein
