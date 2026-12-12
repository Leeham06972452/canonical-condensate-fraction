import BoseEinstein.HardSphereBufferComposition
import BoseEinstein.BridgePartition

/-!
# Dropping the restrictions on the marked paths
-/

namespace BoseEinstein

open MeasureTheory Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- A labelled buffer with killing on its bath labels only. -/
def bathOnlyBridgeKernel (b : Box) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (a : {a : ℝ // 0 < a}) (h : ℝ) (p : LabelledEndpoints b) : ℝ≥0∞ :=
  hardSphereBridgeKernel (b.withParticles m) a h (restrictEndpoints b (fun i ↦ e (.inl i)) p) *
    bridgeEndpointKernel (b.withParticles k) h (fun _ ↦ 1) (restrictEndpoints b (fun j ↦ e (.inr j)) p)

theorem hardSphereBridgeKernel_le_bathOnly (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) (a : {a : ℝ // 0 < a}) {h : ℝ} (hh : 0 ≤ h) (p : LabelledEndpoints b) :
    hardSphereBridgeKernel b a h p ≤ bathOnlyBridgeKernel b e a h p :=
  bridgeEndpointKernel_interaction_le_bath_mul_free b e (.hardSphere a) hh p

set_option maxHeartbeats 1100000 in
/-- Freeing the marked paths over the central half and both buffers
gives an upper bound for the physical half-path density. -/
theorem canonicalHalfPathDensity_le_bathOnlyBuffers_ae (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) (a : {a : ℝ // 0 < a}) (T : Temperature) :
    let t := T.val⁻¹ / 2
    let h := T.val⁻¹ / 8
    let c := T.val⁻¹ / 4
    let A := b.withParticles m
    let I : Fin m ↪ Fin b.particles := ⟨fun i ↦ e (.inl i), e.injective.comp Sum.inl_injective⟩
    let K := bathOnlyBridgeKernel b e a h
    let S := symmetrizedHeatKernel b (.hardSphere a) c
    canonicalHalfPathDensity b (.hardSphere a) T ≤ᵐ[freePathLaw b.particles b.side t]
      fun ω ↦ (ENNReal.ofReal (interactionPartitionFunction b (.hardSphere a) T))⁻¹ *
        (interactionPathWeight A (.hardSphere a) t (restrictConfigurationPath b I ω) *
          ∫⁻ U, ∫⁻ V, K (ω 0, U) * (K (ω 1, V) * ENNReal.ofReal (S (U, V)))) := by
  intro t h c A I K S
  have ht : 0 ≤ t := div_nonneg (inv_nonneg.mpr T.property.le) (by norm_num)
  have hh : 0 ≤ h := div_nonneg (inv_nonneg.mpr T.property.le) (by norm_num)
  filter_upwards [canonicalHalfPathDensity_eq_twoBuffers_ae b (.hardSphere a) T] with ω hω
  rw [hω]
  refine mul_le_mul' le_rfl (mul_le_mul' (interactionPathWeight_le_restrict b (.hardSphere a) ht I ω) ?_)
  apply lintegral_mono
  intro U
  apply lintegral_mono
  intro V
  exact mul_le_mul' (hardSphereBridgeKernel_le_bathOnly b e a hh (ω 0, U))
    (mul_le_mul' (hardSphereBridgeKernel_le_bathOnly b e a hh (ω 1, V)) le_rfl)

end
end BoseEinstein
