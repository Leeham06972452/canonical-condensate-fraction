import BoseEinstein.CuttingBulkLimit
import BoseEinstein.HardSphereAdjacentFreeEnergy
import BoseEinstein.SingletonThermodynamicComparison

/-!
# Differentiability and adjacent differences of the physical bulk free energy
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

private theorem continuousOn_deriv_of_convex_differentiable {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hConv : ConvexOn ℝ s f) (hDiff : ∀ x ∈ s, DifferentiableAt ℝ f x) :
    ContinuousOn (deriv f) s := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  change Tendsto (deriv f) (𝓝 x) (𝓝 (deriv f x))
  obtain ⟨hLeft, hRight⟩ := hasDerivAt_iff_tendsto_slope_left_right.1 (hDiff x hx).hasDerivAt
  have hS : ∀ᶠ y in 𝓝 x, y ∈ s := hs.mem_nhds hx
  have hSlope (y : ℝ) (hy : x ≠ y) :
      Tendsto (slope f y) (𝓝 x) (𝓝 (slope f y x)) := by
    simp only [slope_fun_def_field, slope_def_field]
    exact ((hDiff x hx).continuousAt.sub continuousAt_const).div
      (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hy)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    have hN := (tendsto_order.1 hLeft).1 a ha
    obtain ⟨y, hy, hys, hyx⟩ := (hN.and
      ((hS.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio x)))).exists
    have hL := (tendsto_order.1 (hSlope y (ne_of_gt hyx))).1 a (by rwa [slope_comm])
    filter_upwards [hS, eventually_gt_nhds hyx, hL] with z hzs hyz hz
    exact hz.trans_le (hConv.slope_le_deriv hys hzs hyz (hDiff z hzs))
  · intro a ha
    have hN := (tendsto_order.1 hRight).2 a ha
    obtain ⟨y, hy, hys, hxy⟩ := (hN.and
      ((hS.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi x)))).exists
    have hR := (tendsto_order.1 (hSlope y (ne_of_lt hxy))).2 a (by rwa [slope_comm])
    filter_upwards [hS, eventually_lt_nhds hxy, hR] with z hzs hzy hz
    rw [slope_comm f y z] at hz
    exact (hConv.deriv_le_slope hzs hys hzy (hDiff z hzs)).trans_lt hz

/-- The bounded-interaction bulk free energy is differentiable and its
derivative is the canonical adjacent free-energy limit. -/
theorem thermodynamic_bounded_bulkFreeEnergy_adjacent (w : BoundedRepulsion) (T : Temperature)
    {r D d : ℝ} (hr : confinementRange (.bounded w) < r) (hPacking : 54 * r ^ 3 * D ≤ 1)
    (hd : d ∈ Ioo 0 D) :
    HasDerivAt (canonicalBulkFreeEnergy (.bounded w) T)
      (deriv (canonicalBulkFreeEnergy (.bounded w) T) d) d ∧
      Tendsto (fun b ↦ canonicalFreeEnergy b (.bounded w) T -
        canonicalFreeEnergy (b.withParticles (b.particles - 1)) (.bounded w) T)
        (thermodynamic d) (𝓝 (deriv (canonicalBulkFreeEnergy (.bounded w) T) d)) :=
  thermodynamic_bounded_adjacentFreeEnergy w T hd (convexOn_canonicalBulkFreeEnergy _ _ hr hPacking)
    (fun _ hx ↦ tendsto_canonicalSpecificFreeEnergy _ _ hr hPacking hx)

/-- The bounded-interaction bulk free energy has continuous derivative. -/
theorem continuousOn_deriv_canonicalBulkFreeEnergy_bounded (w : BoundedRepulsion) (T : Temperature)
    {r D : ℝ} (hr : confinementRange (.bounded w) < r) (hPacking : 54 * r ^ 3 * D ≤ 1) :
    ContinuousOn (deriv (canonicalBulkFreeEnergy (.bounded w) T)) (Ioo 0 D) :=
  continuousOn_deriv_of_convex_differentiable isOpen_Ioo (convexOn_canonicalBulkFreeEnergy _ _ hr hPacking)
    (fun _ hx ↦ (thermodynamic_bounded_bulkFreeEnergy_adjacent w T hr hPacking hx).1.differentiableAt)

private theorem hardSphere_bulk_packing (a : {a : ℝ // 0 < a}) {D : ℝ}
    (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) :
    confinementRange (.hardSphere a) < 2 * a.val ∧ 54 * (2 * a.val) ^ 3 * D ≤ 1 := by
  refine ⟨?_, ?_⟩
  · change a.val < 2 * a.val
    linarith [a.property]
  · rw [show 54 * (2 * a.val) ^ 3 * D = (27 / 4000) * (8 * D * (20 * a.val) ^ 3) by ring]
    linarith

/-- The hard-sphere bulk free energy is differentiable and its derivative
is the canonical adjacent free-energy limit. -/
theorem thermodynamic_hardSphere_bulkFreeEnergy_adjacent
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D d : ℝ}
    (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) (hd : d ∈ Ioo 0 D) :
    HasDerivAt (canonicalBulkFreeEnergy (.hardSphere a) T)
      (deriv (canonicalBulkFreeEnergy (.hardSphere a) T) d) d ∧
      Tendsto (fun b ↦ canonicalFreeEnergy b (.hardSphere a) T -
        canonicalFreeEnergy (b.withParticles (b.particles - 1)) (.hardSphere a) T)
        (thermodynamic d) (𝓝 (deriv (canonicalBulkFreeEnergy (.hardSphere a) T) d)) := by
  obtain ⟨hr, hPacking⟩ := hardSphere_bulk_packing a hDilute
  exact thermodynamic_hardSphere_adjacentFreeEnergy_of_limit a T hd hDilute
    (convexOn_canonicalBulkFreeEnergy _ _ hr hPacking) (fun _ hx ↦ tendsto_canonicalSpecificFreeEnergy _ _ hr hPacking hx)

/-- The hard-sphere bulk free energy has continuous derivative. -/
theorem continuousOn_deriv_canonicalBulkFreeEnergy_hardSphere
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D : ℝ}
    (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) :
    ContinuousOn (deriv (canonicalBulkFreeEnergy (.hardSphere a) T)) (Ioo 0 D) := by
  obtain ⟨hr, hPacking⟩ := hardSphere_bulk_packing a hDilute
  exact continuousOn_deriv_of_convex_differentiable isOpen_Ioo (convexOn_canonicalBulkFreeEnergy _ _ hr hPacking)
    (fun _ hx ↦ (thermodynamic_hardSphere_bulkFreeEnergy_adjacent a T hDilute hx).1.differentiableAt)

end
end BoseEinstein
