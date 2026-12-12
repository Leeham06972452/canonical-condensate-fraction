import BoseEinstein.DeletionTransportSupportedSplitPairMeans

/-! # Uniform small-regularity budgets for supported split comparisons -/

namespace BoseEinstein

open Filter

noncomputable section

/-- One positive regularity threshold handles both crossings and all
durations in a fixed positive interval. The interaction range may vary
with regularity, subject to its separate dilute bound. -/
theorem exists_subperiodPairMean_regularSmall {rMin rMax clearance ε : ℝ}
    (hrMin : 0 < rMin) (hClear : 0 < clearance) (hε : 0 < ε) :
    ∃ u₀ > (0 : ℝ), ∀ u, 0 < u → u ≤ u₀ →
      u ≤ 1 ∧
      ∀ r, rMin ≤ r → r ≤ rMax →
        2 * u ^ (1 / 4 : ℝ) < r ∧
        u ^ (4 / 5 : ℝ) + 2 * (u ^ (1 / 16 : ℝ) / 10) < clearance ∧
        (2 * (r + 1) * (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) * u ^ (11 / 40 : ℝ) ≤ ε := by
  let A := (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3
  let C := 2 * (rMax + 1) * A
  have h₁ : Tendsto (fun u : ℝ ↦ 2 * u ^ (1 / 4 : ℝ)) (nhds 0) (nhds 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 4 : ℝ) (Or.inr (by norm_num))).tendsto.const_mul 2
    simpa only [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), mul_zero] using h
  have h₂ : Tendsto (fun u : ℝ ↦ u ^ (4 / 5 : ℝ) + 2 * (u ^ (1 / 16 : ℝ) / 10)) (nhds 0) (nhds 0) := by
    have hₐ := (Real.continuousAt_rpow_const 0 (4 / 5 : ℝ) (Or.inr (by norm_num))).tendsto
    have hᵦ := ((Real.continuousAt_rpow_const 0 (1 / 16 : ℝ) (Or.inr (by norm_num))).tendsto.div_const 10).const_mul 2
    simpa only [Real.zero_rpow (by norm_num : (4 / 5 : ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (1 / 16 : ℝ) ≠ 0), zero_div, mul_zero, add_zero] using hₐ.add hᵦ
  have h₃ : Tendsto (fun u : ℝ ↦ C * u ^ (11 / 40 : ℝ)) (nhds 0) (nhds 0) := by
    have h := ((Real.continuousAt_rpow_const 0 (11 / 40 : ℝ) (Or.inr (by norm_num))).tendsto.const_mul C)
    simpa only [Real.zero_rpow (by norm_num : (11 / 40 : ℝ) ≠ 0), mul_zero] using h
  obtain ⟨δ, hδ, hSmall⟩ := Metric.eventually_nhds_iff.mp
    ((h₁.eventually_lt_const hrMin).and ((h₂.eventually_lt_const hClear).and (h₃.eventually_lt_const hε)))
  refine ⟨min 1 (δ / 2), lt_min zero_lt_one (by positivity), ?_⟩
  intro u hu hu₀
  have hDist : dist u (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hu]
    exact (hu₀.trans (min_le_right _ _)).trans_lt (by linarith)
  obtain ⟨hBuffer, hSep, hCost⟩ := hSmall hDist
  refine ⟨hu₀.trans (min_le_left _ _), ?_⟩
  intro r hrLo hrHi
  exact ⟨hBuffer.trans_le hrLo, hSep,
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hrHi] : 2 * (r + 1) ≤ 2 * (rMax + 1))
        (show 0 ≤ A by dsimp only [A]; positivity))
      (Real.rpow_nonneg hu.le _)).trans hCost.le⟩



section PositiveBranch

open MeasureTheory Set OpenArmFreezeContext CanonicalSubperiodPair
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

variable (b : Box) (root : Fin b.particles) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "X" => Torus b.side
local notation "Z" => SubperiodSplitFrozenArray b root F
local notation "base" => subperiodSplitPositiveBranchBase b root v l hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "geom" => fun x y ↦ subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
local notation "cut" => subperiodSplitObservedCutoff b root (r := r) τ σ F radius regularity clearance anchorCap visitorCap

set_option maxHeartbeats 1200000 in
/-- Local bath certificates on nonzero measured fibres suffice for the
positive selection law to project to the actual split slice. -/
theorem map_forget_subperiodSplitPositiveBranchMeasure_of_localBath (hl : 0 < l) (hRoot : root ∉ F)
    (x y : X) (hRangeChart : confinementRange v ≤ radius)
    (hSide : 2 * (31 * radius) ≤ b.side.val / 2) (hu : 0 < regularity) (hu₁ : regularity ≤ 1)
    (hBuffer : 2 * regularity ^ (1 / 4 : ℝ) < r)
    (hRange : confinementRange v ≤ regularity ^ (4 / 5 : ℝ))
    (hSep : regularity ^ (4 / 5 : ℝ) + 2 * (regularity ^ (1 / 16 : ℝ) / 10) < clearance)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hSmall : (2 * (r + 1) * (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) * regularity ^ (11 / 40 : ℝ) ≤ ε)
    {I : Z → RemainingArm F → Type*} [∀ z i, Fintype (I z i)] :
    let D := (geom) x y
    let pin (z : Z) (i : RemainingArm F) := subperiodSplitArmPins b root τ σ x y i.val z.1
    let H (z : Z) (i : RemainingArm F) := subperiodLocalFrozenBath F r z.2 i ((pin z i).1 0) radius
    (∀ (z : Z), base hRoot x y z ≠ 0 → ∀ e ∈ cut z, ∀ i : ends τ σ F e,
      ∃ (G : DeletionArmBathGeometry (H z i) (I z i)) (T period C gap frozenBound : ℝ)
        (allowed : Set X) (qualityLoss fraction : ℝ≥0∞),
      SubperiodLocalArmBathCertificate D v τ σ F baseline fill z i (pin z i) G T period C gap frozenBound
        allowed qualityLoss ∧
      (pin z i).2 0 ∈ allowed ∧ torusDistance b.side ((pin z i).1 0) ((pin z i).2 0) ≤ 4 * radius ∧
      fraction ≤ 1 - (qualityLoss + DeletionArmBathGeometry.bathLoss T C regularity) ∧
      ENNReal.ofReal ((1 + deletionTerminalWindingRemainder b.side r) ^ 3) * (2 : ℝ≥0∞)⁻¹ ≤ fraction) →
    (subperiodSplitPositiveBranchMeasure b root v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill hRoot q x y).map Prod.snd =
      (subperiodSplitSliceLaw b v l hr root τ σ x y (D.dynamicGeometry baseline)
        Finset.univ F fill).map Prod.fst := by
  intro D pin H hBath
  have hRad : 0 ≤ radius := (confinementRange_pos v).le.trans hRangeChart
  have hSep' : confinementRange v + 2 * (regularity ^ (1 / 16 : ℝ) / 10) < clearance :=
    by linarith only [hRange, hSep]
  refine map_forget_subperiodSplitPositiveBranchMeasure b root v l hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill hl hRoot x y hRangeChart hRad hε hq hq₁ hScale hqSmall ?_
  intro z hNonzero e he
  exact subperiodSplitSupportedPairMean_le_of_localBath b root v l hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill hRoot x y z hNonzero hSide hu hu₁ hBuffer hRange hRangeChart
    hSep' e he hSmall (hBath z hNonzero e he)

end PositiveBranch

end
end BoseEinstein
