import BoseEinstein.OpenArmCanonicalSubperiodSelectionLoss

/-! # A uniform regional upper bound for the grouped diagonal -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical

noncomputable section

open private localNumber_relabelConfiguration phaseZeroCount phaseZeroCount_eq
  from BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower
open private canonicalSubperiodLiftedBranchMeasure_isFinite from BoseEinstein.OpenArmCanonicalSubperiodFreezeLoss

variable (b : Box) (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "X" => Torus b.side
local notation "P" => Equiv.Perm (Fin b.particles)
local notation "affinity" => canonicalSubperiodRecordedAffinity b v l hr radius regularity clearance
  anchorCap visitorCap baseline fill T
local notation "survivor" => fun x ↦ canonicalSubperiodSurvivingRootKernel b v T l hr x x radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 1400000 in
/-- The exact grouped diagonal is bounded by the corresponding surviving
root kernel after the positive branch selection. -/
theorem canonicalSubperiodRecordedAffinity_diag_le_survivor_of_marginals
    (hl : 0 < l) (q : ℝ) (x : X)
    (hMarginal : ∀ (i : Fin b.particles) (F : Finset (Fin b.particles)) (hF : i ∉ F) (τ σ : P),
      SubperiodSplitPositiveBranchProjects b i v l hr τ σ F hF radius regularity clearance
        anchorCap visitorCap baseline fill q x x) :
    affinity q x x ≤ survivor x := by
  let M (i : Fin b.particles) (F : Finset (Fin b.particles)) (τ σ : P) :=
    let D := subperiodSplitFreezeData b i x x r radius regularity clearance anchorCap visitorCap
    subperiodSplitSliceLaw b v l hr i τ σ x x (D.dynamicGeometry baseline) Finset.univ F fill univ
  let S (i : Fin b.particles) := survivingSubperiodFrozenSets b i
  unfold canonicalSubperiodRecordedAffinity canonicalSubperiodSurvivingRootKernel
  dsimp only
  apply mul_le_mul' le_rfl
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ∑ F : S i, ∑ τ, ∑ σ, M i F.val.val τ σ := by
      apply Finset.sum_le_sum
      intro F _
      have hF : i ∉ F.val.val := (Finset.mem_filter.mp F.property).2
      have h := sum_subperiodSplitRecordedAffinity_le_sliceMass_of_marginals b i v l hr F.val.val hF
        radius regularity clearance anchorCap visitorCap baseline fill hl x x q
        (fun τ σ u w hw ↦ by
          rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          all_goals exact hMarginal i F.val.val hF τ σ)
      dsimp only at h
      rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul] at h
      exact h
    _ = ∑ τ, ∑ σ, ∑ F ∈ S i, M i F.val τ σ := by
      rw [← Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro τ _
      rw [← Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      exact Finset.sum_coe_sort (S i) (fun F ↦ M i F.val τ σ)

set_option maxHeartbeats 1400000 in
/-- The actual surviving diagonal is bounded by the full canonical
phase-zero count, whose spatial intensity is the particle density. -/
theorem lintegral_canonicalSubperiodSurvivingRootKernel_diag_le_density
    (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T) (A : Set X) (hA : MeasurableSet A) :
    (∫⁻ x in A, survivor x) ≤
      ENNReal.ofReal ((b.particles : ℝ) / b.side.val ^ 3 * (volume : Measure X).real A) := by
  let μ := canonicalSubperiodLiftedMeasure b v T l hr
  let n (p : CanonicalSubperiodArmArray b) := (localNumber A p.1.1.2 : ℝ)
  let f (p : P × Configuration b) := (localNumber A p.2 : ℝ)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalSubperiodLiftedMeasure b v T hl hr ht hZ
  have hf : Measurable f :=
    (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp ((measurable_localNumber hA).comp measurable_snd)
  have hn : Measurable n :=
    (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp ((measurable_localNumber hA).comp measurable_fst.fst.snd)
  have hBound (u : Configuration b) : ‖(localNumber A u : ℝ)‖ ≤ b.particles := by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (localNumber_le_card A u).trans_eq (Fintype.card_fin b.particles)
  have hnInt : Integrable n μ :=
    Integrable.of_bound hn.aestronglyMeasurable b.particles (Filter.Eventually.of_forall fun p ↦ hBound p.1.1.2)
  have hnBranch (τ σ : P) : Integrable n (canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) := by
    let _ := canonicalSubperiodLiftedBranchMeasure_isFinite b v hl hr τ σ
    exact Integrable.of_bound hn.aestronglyMeasurable b.particles (Filter.Eventually.of_forall fun p ↦ hBound p.1.1.2)
  have hBranch := canonicalSubperiodBranchAverage_markConfiguration b v T hl hr ht f hf b.particles
    (fun p ↦ hBound p.2)
  have hB : (fun τ σ (p : CanonicalSubperiodArmArray b) ↦ f (τ.symm * σ, relabelConfiguration b τ p.1.1.2)) =
      fun (_ _ : P) p ↦ n p := by
    funext τ σ p
    exact congrArg (fun k : ℕ ↦ (k : ℝ)) (localNumber_relabelConfiguration b A τ p.1.1.2)
  rw [hB, canonicalSubperiodBranchAverage_eq_integral b v T hr n hnBranch] at hBranch
  have hTotal (p : CanonicalLoopSample b) : f (p.1, p.2.1.2) =
      canonicalTerminalCount b A (fun _ ↦ univ) p := by
    simpa only [f, phaseZeroCount, mem_univ, Finset.filter_true, localNumber] using
      phaseZeroCount_eq b A (fun _ ↦ univ) p
  simp_rw [hTotal] at hBranch
  rw [integral_canonicalTerminalTotalCount b v T hZ hA] at hBranch
  rw [lintegral_canonicalSubperiodSurvivingRootKernel_diag b v l hr radius regularity clearance anchorCap
    visitorCap baseline fill T hl hA]
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal (n p) ∂μ := by
      apply lintegral_mono
      intro p
      change (canonicalSubperiodSurvivingCount b r radius regularity clearance anchorCap visitorCap baseline
        Finset.univ A p : ℝ≥0∞) ≤ ENNReal.ofReal (n p)
      rw [show ENNReal.ofReal (n p) = (localNumber A p.1.1.2 : ℝ≥0∞) from ENNReal.ofReal_natCast _]
      apply Nat.cast_le.mpr
      unfold canonicalSubperiodSurvivingCount localNumber localCellLabels
      exact Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hnInt (Filter.Eventually.of_forall fun p ↦ Nat.cast_nonneg _),
        hBranch]

end
end BoseEinstein
