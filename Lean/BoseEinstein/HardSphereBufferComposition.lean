import BoseEinstein.BosonicKernelBuffers
import BoseEinstein.CanonicalHalfPaths
import BoseEinstein.HalfPeriodRawKernel
import BoseEinstein.WeightedEndpointComposition

/-!
# The hard-sphere endpoint kernels on the buffered period
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The nonnegative endpoint density of killed hard-sphere paths. -/
abbrev hardSphereBridgeKernel (b : Box) (a : {a : ℝ // 0 < a}) (t : ℝ) :=
  bridgeEndpointKernel b t (interactionPathWeight b (.hardSphere a) t)

private theorem hardSpherePathWeight_splitTime (b : Box) (a : {a : ℝ // 0 < a}) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    let u := splitTime s t hs ht
    interactionPathWeight b (.hardSphere a) (s + t) = fun ω ↦
      interactionPathWeight b (.hardSphere a) s (configurationPrefix b.particles b.side u ω) *
      interactionPathWeight b (.hardSphere a) t (configurationSuffix b.particles b.side u ω) := by
  intro u
  funext ω
  classical
  let A := staysAllowed b.particles b.side a.val
  let α := configurationPrefix b.particles b.side u ω
  let β := configurationSuffix b.particles b.side u ω
  have hEq : ω ∈ A ↔ α ∈ A ∧ β ∈ A :=
    staysAllowed_split b.particles b.side a.val u (splitTime_pos s t hs ht) (splitTime_lt_one s t hs ht) ω
  change A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω =
    A.indicator (fun _ ↦ 1) α * A.indicator (fun _ ↦ 1) β
  by_cases hα : α ∈ A <;> by_cases hβ : β ∈ A <;> simp [hEq, hα, hβ]

theorem hardSphereBridgeKernel_add_ae (b : Box) (a : {a : ℝ // 0 < a}) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    ∀ᵐ p ∂EndpointVolume b, hardSphereBridgeKernel b a (s + t) p =
      ∫⁻ Y, hardSphereBridgeKernel b a s (p.1, Y) * hardSphereBridgeKernel b a t (Y, p.2) := by
  have h := bridgeEndpointKernel_splitTime_ae b hs ht
    (measurable_interactionPathWeight b (.hardSphere a) s) (measurable_interactionPathWeight b (.hardSphere a) t)
  unfold hardSphereBridgeKernel
  rw [hardSpherePathWeight_splitTime b a hs ht]
  exact h

theorem hardSphereBridgeKernel_symmetric_ae (b : Box) (a : {a : ℝ // 0 < a}) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ p ∂EndpointVolume b, hardSphereBridgeKernel b a t p = hardSphereBridgeKernel b a t (p.2, p.1) := by
  obtain ⟨C, hC, hK⟩ := bridgeEndpointKernel_bounded b ht (interactionPathWeight_le_one b (.hardSphere a) ht.le)
  have hFin (p : LabelledEndpoints b) : hardSphereBridgeKernel b a t p ≠ ∞ :=
    ((hK p).trans_lt hC.lt_top).ne
  filter_upwards [interactionKernel_symmetric_ae b (.hardSphere a) ht] with p hp
  exact (ENNReal.toReal_eq_toReal_iff' (hFin p) (hFin (p.2, p.1))).mp hp

set_option maxHeartbeats 900000 in
/-- The bath heat kernel over the buffered half is the composition of
the two buffers and the central observed time interval. -/
theorem hardSphereBridgeKernel_add_three_ae (b : Box) (a : {a : ℝ // 0 < a}) {h t : ℝ}
    (hh : 0 < h) (ht : 0 < t) :
    ∀ᵐ p ∂EndpointVolume b, hardSphereBridgeKernel b a (h + (t + h)) p =
      ∫⁻ X, ∫⁻ Y, hardSphereBridgeKernel b a h (p.1, X) *
        (hardSphereBridgeKernel b a t (X, Y) * hardSphereBridgeKernel b a h (Y, p.2)) := by
  let μ := (volume : Measure (Configuration b))
  have hMid := hardSphereBridgeKernel_add_ae b a ht hh
  have hSwap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hMid
  have hDis := Measure.ae_ae_of_ae_prod hSwap
  have hPull := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hDis
  filter_upwards [hardSphereBridgeKernel_add_ae b a hh (add_pos ht hh), hPull] with p hp hq
  rw [hp]
  apply lintegral_congr_ae
  filter_upwards [hq] with X hX
  change hardSphereBridgeKernel b a (t + h) (X, p.2) = _ at hX
  rw [hX]
  have h₁ := measurable_bridgeEndpointKernel b t (measurable_interactionPathWeight b (.hardSphere a) t)
  have h₂ := measurable_bridgeEndpointKernel b h (measurable_interactionPathWeight b (.hardSphere a) h)
  have hm : Measurable (fun Y ↦ hardSphereBridgeKernel b a t (X, Y) * hardSphereBridgeKernel b a h (Y, p.2)) :=
    (h₁.comp (measurable_const.prodMk measurable_id)).mul (h₂.comp (measurable_id.prodMk measurable_const))
  exact (lintegral_const_mul (hardSphereBridgeKernel b a h (p.1, X)) hm).symm

set_option maxHeartbeats 1050000 in
/-- The physical half-path density has a complementary quarter-period
kernel with a labelled one-eighth-period buffer at each end. -/
theorem canonicalHalfPathDensity_eq_twoBuffers_ae (b : Box) (v : Interaction) (T : Temperature) :
    let t := T.val⁻¹ / 2
    let h := T.val⁻¹ / 8
    let c := T.val⁻¹ / 4
    let K := bridgeEndpointKernel b h (interactionPathWeight b v h)
    let S := symmetrizedHeatKernel b v c
    canonicalHalfPathDensity b v T =ᵐ[freePathLaw b.particles b.side t]
      fun ω ↦ (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ *
        (interactionPathWeight b v t ω *
          ∫⁻ U, ∫⁻ V, K (ω 0, U) * (K (ω 1, V) * ENNReal.ofReal (S (U, V)))) := by
  intro t h c K S
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hh : 0 < h := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hc : 0 < c := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hTime : h + (h + c) = t := by dsimp only [t, h, c]; ring
  have hS := ofReal_symmetrizedHeatKernel_twoBuffers_ae b v hh hc
  rw [hTime] at hS
  have hEnd : (freePathLaw b.particles b.side t).map (pathEndpoints b) ≪ EndpointVolume b := by
    have he := weightedEndpointLaw_eq_withDensity b ht (w := fun _ ↦ 1) measurable_const
    rw [withDensity_const, one_smul] at he
    rw [he]
    exact withDensity_absolutelyContinuous _ _
  have hW := ae_of_ae_map (measurable_pathEndpoints b).aemeasurable (hEnd.ae_le hS)
  filter_upwards [hW] with ω hω
  change ENNReal.ofReal (symmetrizedHeatKernel b v t (pathEndpoints b ω)) =
    ∫⁻ U, ∫⁻ V, K (ω 0, U) * (K (ω 1, V) * ENNReal.ofReal (S (U, V))) at hω
  rw [canonicalHalfPathDensity, hω]

end
end BoseEinstein
