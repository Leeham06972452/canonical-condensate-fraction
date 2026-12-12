import BoseEinstein.NormalPhasePhysicalRatios
import BoseEinstein.NormalSpatialDecay

/-!
# Exponential decay of the physical normal-phase kernel
-/

namespace BoseEinstein

open Filter
open scoped ENNReal Topology

noncomputable section

/-- The pointwise bound on the open-path kernel of one box. -/
def OpenCycleExponentialBound (v : Interaction) (T : Temperature) (C c : ℝ) (b : Box) : Prop :=
  ∀ x y : Torus b.side,
    canonicalOpenCycleKernel b v T x y ≤ ENNReal.ofReal (C * Real.exp (-c * torusDistance b.side x y))

/-- At each fixed normal-phase temperature the physical open-path kernel
has an exponential spatial bound uniform in the thermodynamic volume. -/
theorem eventually_normalPhase_openCycleKernel_le_exp (v : Interaction) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ T : Temperature,
      (1 + ε) * idealTemperature ρ ≤ T.val →
        ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ᶠ b in thermodynamic ρ, OpenCycleExponentialBound v T C c b := by
  obtain ⟨C₀, z, hC₀, hz, hz₁, h⟩ := exists_normalPhase_partitionRatios v hε
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)), h] with ρ hρ hR
  intro T hT
  obtain ⟨C, c, hC, hc, hDecay⟩ := canonicalOpenCycleKernel_le_exp_of_partitionRatios v T hC₀ hz hz₁
  refine ⟨C, c, hC, hc, ?_⟩
  filter_upwards [tendsto_atTop.1 (tendsto_side_thermodynamic ρ) 1,
    eventually_particles_pos hρ, hR T hT] with b hL hN hb
  exact hDecay b hL hN hb.1 hb.2

end
end BoseEinstein
