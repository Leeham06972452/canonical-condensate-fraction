import BoseEinstein.DeletionTransportSupportedSplitObservedBath
import BoseEinstein.DeletionTransportSubperiodRouteArmBounds

/-! # The edge-deficit bound at the selected recording scale -/

namespace BoseEinstein

open Filter OpenArmFreezeContext Set
open scoped ENNReal Topology

noncomputable section

universe u

/-- At fixed upper width and duration, small regularity supplies an arbitrary
positive deficit budget on the actual common frozen reference. The bound
holds for all root endpoints, permutations, and recorded frozen histories. -/
theorem exists_eventually_subperiodSplitDeficitBoundAE_of_routeBath :
    ∃ c : ℝ, ∃ M : ℝ≥0∞, 0 < c ∧ M < ∞ ∧
      ∀ {ι : Type u} {f : Filter ι} (b : ι → Box)
        (_hSide : Tendsto (fun i ↦ (b i).side.val) f atTop) {Rmax rMax edge : ℝ},
      0 < rMax → 0 < edge →
      ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ᶠ i in f,
        ∀ (v : Interaction) (l : ℝ) {r : ℝ} (_hl : 0 < l) (hr : 0 < r), r ≤ rMax →
        ∀ (R clearance : ℝ) (anchorCap visitorCap : ℕ) {period timeScale : ℝ},
        R ≤ Rmax → SubperiodRouteBathBounds (b i) v r R u clearance visitorCap period timeScale c M →
        ∀ (baseline : OpenArmPhysicalFreezeRecord (Fin (b i).particles) (Fin (b i).particles × Fin 2) (b i).side)
          (fill : SubperiodSplitArm (b i)) (τ σ : Equiv.Perm (Fin (b i).particles))
          (F : Finset (Fin (b i).particles)) (j : Fin (b i).particles) (hj : j ∉ F) (x y : Torus (b i).side),
          SubperiodSplitDeficitBoundAE (b i) j v l hr τ σ F hj R u clearance
            anchorCap visitorCap baseline fill edge x y := by
  obtain ⟨c, M, hc, hM, hDeficit⟩ := exists_subperiodSplitDeficitBoundAE_of_observedBath
  refine ⟨c, M, hc, hM, ?_⟩
  intro ι f b hSide Rmax rMax edge hrMax hEdge
  let C := 2 * (rMax + 1) * (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3
  have hPow : Tendsto (fun u : ℝ ↦ u ^ (11 / 40 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := Real.continuousAt_rpow_const 0 (11 / 40) (Or.inr (by norm_num))
    rw [ContinuousAt, Real.zero_rpow (by norm_num : (11 / 40 : ℝ) ≠ 0)] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hCost : Tendsto (fun u : ℝ ↦ C * u ^ (11 / 40 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hPow.const_mul C
  filter_upwards [(tendsto_order.1 hCost).2 _ hEdge] with u hu
  filter_upwards [hSide.eventually_ge_atTop (4 * (31 * Rmax))] with i hBox
  intro v l r hl hr hRtime R clearance anchorCap visitorCap period timeScale hR hBath
    baseline fill τ σ F j hj x y
  have hChart : 2 * (31 * R) ≤ (b i).side.val / 2 := by linarith only [hR, hBox]
  have hSmall : (2 * (r + 1) * (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) * u ^ (11 / 40 : ℝ) ≤ edge := by
    refine (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hBath.regularity_pos.le _)).trans hu.le
    exact mul_le_mul_of_nonneg_right (by linarith only [hRtime]) (by positivity)
  exact hDeficit (b i) j v hl hr τ σ F R u clearance anchorCap visitorCap baseline fill hj x y
    hBath.timeScale_pos hBath.duration_le hBath.subperiod hBath.range_radius hChart hBath.bath_room
    hBath.regularity_pos hBath.regularity_le hBath.buffer hBath.coarse_drift hBath.fine_drift hBath.range
    hBath.pin_gap hBath.winding hSmall

end
end BoseEinstein
