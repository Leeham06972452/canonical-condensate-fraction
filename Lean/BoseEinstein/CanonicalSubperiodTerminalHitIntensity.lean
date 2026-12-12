import BoseEinstein.CanonicalSubperiodTerminalHitCount

/-! # Calibration of the terminal intensity by the physical hit count -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped Classical

noncomputable section

variable (b : Box) (j : CanonicalSubperiodPairStratum b)
  (v : Interaction) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Pos" => Torus b.side
local notation "E[" c "]" => CanonicalSubperiodPairCellFibre b j c
local notation "hits" => canonicalSubperiodPairCellHitCount b j
local notation "intensity" => canonicalSubperiodTerminalCellIntensity v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "raw" => canonicalSubperiodPairCellEndpointUnary b j v hr radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 900000 in
/-- The intensity on one cell inherits the physical hit-count deviation, with
one finite additive error per home label for replacing its conditional marginal. -/
theorem integral_abs_canonicalSubperiodTerminalCellIntensity_sub_le
    {m : ℕ} (hm : 0 < m) (c : CanonicalSubperiodPairCellCode b j m) (site : Child m)
    {Q : Set Pos} (hQ : MeasurableSet Q) {denom : ℝ} (hD : 0 < denom) (target : ℝ)
    (ν : Measure E[c]) [IsFiniteMeasure ν] (κ : Kernel E[c] (c.1 → Pos)) [IsMarkovKernel κ]
    {ε : ℝ}
    (hReplace : ∀ᵐ e ∂ν, ∀ a : c.1,
      torusRouteHome b.side hm (canonicalSubperiodPhysicalPairAnchor b j e.1 a.val 0) = site →
      |(∫ x in Q, deletionNormalizedDensity volume (raw c e a) x) - (κ e).real {u | u a ∈ Q}| ≤ ε) :
    (∫ e, |intensity hm ⟨j, c⟩ site denom Q e - target| ∂ν) ≤
      (∫ p, |hits hm c site Q p / denom - target| ∂(ν ⊗ₘ κ)) +
        ε / denom * (∫ e, ∑ a : c.1,
          if torusRouteHome b.side hm (canonicalSubperiodPhysicalPairAnchor b j e.1 a.val 0) = site
            then (1 : ℝ) else 0 ∂ν) := by
  let home (e : E[c]) (a : c.1) :=
    torusRouteHome b.side hm (canonicalSubperiodPhysicalPairAnchor b j e.1 a.val 0) = site
  let count (e : E[c]) : ℝ := ∑ a : c.1, if home e a then 1 else 0
  let L := intensity hm ⟨j, c⟩ site denom Q
  let f (p : E[c] × (c.1 → Pos)) := hits hm c site Q p / denom - target
  let avg (e : E[c]) := ∫ u, f (e, u) ∂κ e
  have hf : Measurable f := ((measurable_canonicalSubperiodPairCellHitCount b j hm c site hQ).div_const _).sub_const _
  have hfI : Integrable f (ν ⊗ₘ κ) := by
    apply Integrable.of_bound hf.aestronglyMeasurable (c.1.card / denom + |target|)
    filter_upwards with p
    obtain ⟨h₀, h₁⟩ := canonicalSubperiodPairCellHitCount_mem_Icc b j hm c site Q p
    change |hits hm c site Q p / denom - target| ≤ _
    calc
      _ ≤ |hits hm c site Q p / denom| + |target| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (div_nonneg h₀ hD.le)]
        exact add_le_add_left (div_le_div_of_nonneg_right h₁ hD.le) _
  let F (e : E[c]) (u : c.1 → Pos) := f (e, u)
  have hF : StronglyMeasurable (Function.uncurry F) := hf.stronglyMeasurable
  have hAvgMeas : StronglyMeasurable avg := hF.integral_kernel_prod_right
  have hAvgI : Integrable avg ν :=
    ((Measure.integrable_compProd_iff hf.aestronglyMeasurable).mp hfI).2.mono' hAvgMeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun e ↦ norm_integral_le_integral_norm (μ := κ e) (F e))
  have hCountMeas : Measurable count := by
    refine Finset.measurable_sum _ fun a _ ↦ ?_
    have ha := (measurable_torusRouteHome b.side hm).comp
      ((measurable_canonicalSubperiodPhysicalPairAnchor b j a.val 0).comp (measurable_fst : Measurable (Prod.fst : E[c] → _)))
    exact measurable_const.ite (measurableSet_eq_fun ha measurable_const) measurable_const
  have hCountI : Integrable count ν := by
    apply Integrable.of_bound hCountMeas.aestronglyMeasurable c.1.card
    filter_upwards with e
    have h := canonicalSubperiodPairCellHitCount_mem_Icc b j hm c site Set.univ (e, fun _ : c.1 ↦ 0)
    have hc : count e ∈ Icc (0 : ℝ) c.1.card := by
      simpa only [count, home, canonicalSubperiodPairCellHitCount, mem_univ, and_true] using h
    simpa only [Real.norm_of_nonneg hc.1] using hc.2
  have hLI : Integrable L ν := by
    apply Integrable.of_bound (measurable_canonicalSubperiodTerminalCellIntensity v hr radius regularity clearance
      anchorCap visitorCap baseline fill hm ⟨j, c⟩ site denom Q).aestronglyMeasurable (c.1.card / denom)
    filter_upwards with e
    have h := canonicalSubperiodTerminalCellIntensity_mem_Icc v hr radius regularity clearance anchorCap visitorCap
      baseline fill hm ⟨j, c⟩ site hD Q e
    simpa only [Real.norm_of_nonneg h.1] using h.2
  have hPoint : ∀ᵐ e ∂ν, |L e - target| ≤ |avg e| + ε / denom * count e := by
    filter_upwards [hReplace] with e he
    have hHitI : Integrable (fun u ↦ hits hm c site Q (e, u)) (κ e) := by
      apply Integrable.of_bound ((measurable_canonicalSubperiodPairCellHitCount b j hm c site hQ).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable c.1.card
      filter_upwards with u
      have h := canonicalSubperiodPairCellHitCount_mem_Icc b j hm c site Q (e, u)
      change ‖hits hm c site Q (e, u)‖ ≤ _
      simpa only [Real.norm_of_nonneg h.1] using h.2
    have hAvg : avg e = (∑ a : c.1, if home e a then (κ e).real {u | u a ∈ Q} else 0) / denom - target := by
      unfold avg f
      rw [integral_sub (hHitI.div_const _) (integrable_const _), integral_div,
        integral_canonicalSubperiodPairCellHitCount b j hm c site hQ, integral_const]
      simp [home]
    let g (a : c.1) := if home e a then (∫ x in Q, deletionNormalizedDensity volume (raw c e a) x) else 0
    let q (a : c.1) := if home e a then (κ e).real {u | u a ∈ Q} else 0
    have hL : L e = (∑ a : c.1, g a) / denom := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : home e a <;>
        simp [canonicalSubperiodPairCellEndpointWeight, g, home] at h ⊢ <;> simp [h]
    have hDiff : |L e - target - avg e| ≤ ε / denom * count e := by
      rw [hL, hAvg]
      change |(∑ a, g a) / denom - target - ((∑ a, q a) / denom - target)| ≤ _
      rw [sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos hD, ← Finset.sum_sub_distrib]
      calc
        _ ≤ (∑ a, |g a - q a|) / denom := div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hD.le
        _ ≤ (∑ a : c.1, if home e a then ε else 0) / denom := by
          apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ ↦ ?_) hD.le
          by_cases h : home e a
          · simpa [g, q, h] using he a h
          · simp [g, q, h]
        _ = _ := by
          have hSum : (∑ a : c.1, if home e a then ε else 0) = ε * count e := by
            dsimp only [count]
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by by_cases h : home e a <;> simp [h]
          rw [hSum, mul_div_right_comm]
    calc
      _ ≤ |L e - target - avg e| + |avg e| := by
        simpa only [sub_zero] using abs_sub_le (L e - target) (avg e) 0
      _ ≤ _ := (add_le_add_left hDiff _).trans_eq (add_comm _ _)
  have hIntegrated : (∫ e, |L e - target| ∂ν) ≤ ∫ e, |avg e| + ε / denom * count e ∂ν :=
    integral_mono_ae (hLI.sub (integrable_const target)).abs (hAvgI.abs.add (hCountI.const_mul _)) hPoint
  rw [integral_add hAvgI.abs (hCountI.const_mul _), integral_const_mul] at hIntegrated
  exact hIntegrated.trans (add_le_add_left (integral_abs_kernelMean_le ν κ hf.stronglyMeasurable hfI) _)

end
end BoseEinstein
