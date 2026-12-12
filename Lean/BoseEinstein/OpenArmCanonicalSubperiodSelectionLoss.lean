import BoseEinstein.OpenArmCanonicalSubperiodAffinity
import BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower
import BoseEinstein.OpenArmSubperiodDiagonalMeasurable
import BoseEinstein.DeletionTransportSupportedSplitAlmostSure

/-! # Loss of a surviving root to positive arm selection -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open private sum_subperiodSplitFibreMass_eq_fullSum
  from BoseEinstein.OpenArmCanonicalSubperiodAffinity
open private splitDeficitBoundAt from BoseEinstein.OpenArmSplitSubperiodAssignmentMass
open scoped ENNReal Classical

noncomputable section

set_option synthInstance.maxSize 512

variable (b : Box) (root : Fin b.particles) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
variable (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles)) (hRoot : root ∉ F)
variable (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable (fill : SubperiodSplitArm b)

local notation "X" => Torus b.side
local notation "Z" => SubperiodSplitFrozenArray b root F
local notation "V" => RemainingArm F
local notation "ν" => subperiodSplitFrozenReference b root l hr τ σ F 0 0
local notation "ω" => subperiodSplitPositiveBranchWeight b root v l hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill hRoot
local notation "model" => subperiodSplitCutoffModel b root v hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "base" => subperiodSplitPositiveBranchBase b root v l hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill hRoot
local notation "boundAt" => splitDeficitBoundAt b root v l hr τ σ F hRoot radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "boundAE" => SubperiodSplitDeficitBoundAE b root v l hr τ σ F hRoot radius regularity clearance
  anchorCap visitorCap baseline fill

private abbrev rootSurvivingFrozenSets (b : Box) (i : Fin b.particles) :
    Finset ((Finset.univ : Finset (Fin b.particles)).powerset) :=
  Finset.univ.filter fun F' ↦ i ∉ F'.val

/-- Recording a surviving root means that at least one of its own two
arms was selected. The two arms keep their original root and side indices. -/
theorem mem_subperiodSplitRecordedMarkSet_iff_rootSide (s : V → Bool) :
    root ∈ subperiodSplitRecordedMarkSet b F s ↔
      s (subperiodSplitRootArm hRoot 0) = true ∨ s (subperiodSplitRootArm hRoot 1) = true := by
  constructor
  · intro h
    have h' := (Finset.mem_union.mp h).resolve_left hRoot
    obtain ⟨j, hj, hjRoot⟩ := Finset.mem_image.mp h'
    have hTrue := (Finset.mem_filter.mp hj).2
    have hjEq : j = subperiodSplitRootArm hRoot j.val.2 :=
      Subtype.ext (Prod.ext hjRoot rfl)
    rw [hjEq] at hTrue
    have hSides : ∀ d : Fin 2, d = 0 ∨ d = 1 := by decide
    rcases hSides j.val.2 with hSide | hSide
    · exact Or.inl (hSide ▸ hTrue)
    · exact Or.inr (hSide ▸ hTrue)
  · rintro (h | h)
    · exact mem_subperiodSplitRecordedMarkSet_of_selected b F s (subperiodSplitRootArm hRoot 0) h
    · exact mem_subperiodSplitRecordedMarkSet_of_selected b F s (subperiodSplitRootArm hRoot 1) h

private theorem sum_selected_root_weights {W : (V → Bool) → ℝ} (hW : ∀ s, 0 ≤ W s) {q : ℝ}
    (hSingle : ∀ s : Fin 2, (∑ a : V → Bool with a (subperiodSplitRootArm hRoot s) = true, W a) ≤
      3 * q * ∑ a : V → Bool, W a) :
    (∑ a : V → Bool with root ∈ subperiodSplitRecordedMarkSet b F a, W a) ≤
      6 * q * ∑ a : V → Bool, W a := by
  calc
    _ ≤ (∑ a : V → Bool with a (subperiodSplitRootArm hRoot 0) = true, W a) +
        (∑ a : V → Bool with a (subperiodSplitRootArm hRoot 1) = true, W a) := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro s _
      simp only [mem_subperiodSplitRecordedMarkSet_iff_rootSide b root F hRoot]
      split_ifs <;> first | linarith [hW s] | tauto
    _ ≤ _ := by linarith [hSingle 0, hSingle 1]

private theorem sum_subperiodSplitRootSelectionWeight_bounds (x y : X) (z : Z) (hRad : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : boundAt ε x y z) (hBase : base x y z ≠ 0) :
    let W := fun s ↦ (model z).selectionWeight q s (subperiodSplitObservedEndpoints b root F x y z)
    (∀ s, 0 ≤ W s) ∧
      (∑ s : V → Bool with root ∈ subperiodSplitRecordedMarkSet b F s, W s) ≤ 6 * q * ∑ s : V → Bool, W s := by
  intro W
  let m := model z
  let u := subperiodSplitObservedEndpoints b root F x y z
  let E := subperiodSplitFreezeData b root 0 0 r radius regularity clearance anchorCap visitorCap
  have hDegree (j : V) : (m.edges.filter fun e ↦ j ∈ m.ends e).card ≤ anchorCap :=
    CanonicalSubperiodPair.cutoffEdges_degree_le E τ σ F z.1 hRad j
  let _ : IsProbabilityMeasure (m.sample u) := m.markov.isProbabilityMeasure u
  let read (j : V) (a : V → SubperiodSplitArm b) := a j
  have h₀ (e : CanonicalSubperiodPair.Edge τ σ F) (a : V → SubperiodSplitArm b) :
      0 ≤ armDeficit m.ends m.deficit read e a := m.deficit_nonneg e _
  have h₁ (e : CanonicalSubperiodPair.Edge τ σ F) (a : V → SubperiodSplitArm b) :
      armDeficit m.ends m.deficit read e a ≤ 1 := m.deficit_le_one e _
  have hMean' : ∀ e ∈ m.edges, (∫ a, armDeficit m.ends m.deficit read e a ∂m.sample u) ≤ ε :=
    hMean hBase
  have h := openArmInteractionExpansion_positive_and_joint_inclusion (μ := m.sample u) m.ends m.edges
    (fun e _ ↦ CanonicalSubperiodPair.ends_card τ σ F e) anchorCap hDegree m.deficit m.measurable_deficit
    read (fun j ↦ measurable_pi_apply j) (m.independent u) h₀ h₁ hε hq hq₁ hScale hqSmall hMean'
  have hW (s : V → Bool) : 0 < W s := by
    change 0 < m.selectionWeight q s u
    unfold OpenArmEndpointModel.selectionWeight cuttingLabelProbability
    apply mul_pos (Finset.prod_pos fun j _ ↦ ?_) (h.2.1 s)
    split_ifs
    · exact hq
    · linarith
  have hTotal : 0 < ∑ s, W s := Finset.sum_pos (fun s _ ↦ hW s) Finset.univ_nonempty
  refine ⟨fun s ↦ (hW s).le, sum_selected_root_weights b root F hRoot (fun s ↦ (hW s).le) ?_⟩
  intro side
  have hSingle := (div_le_iff₀ hTotal).mp (h.2.2 {subperiodSplitRootArm hRoot side})
  change (∑ s : V → Bool, if ∀ j ∈ ({subperiodSplitRootArm hRoot side} : Finset V), s j = true then W s else 0) ≤
    (3 * q) ^ ({subperiodSplitRootArm hRoot side} : Finset V).card * ∑ s, W s at hSingle
  simpa only [Finset.sum_filter, Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] using hSingle

private theorem sum_subperiodSplitRootPositiveWeight_bounds (x y : X) (z : Z) (hRad : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : boundAt ε x y z) :
    ((∑ s : V → Bool with root ∈ subperiodSplitRecordedMarkSet b F s, ω q s x y z) ≤
      ENNReal.ofReal (6 * q) * ∑ s : V → Bool, ω q s x y z) ∧
    (ENNReal.ofReal (1 - 6 * q) * (∑ s : V → Bool, ω q s x y z) ≤
      ∑ s : V → Bool with root ∉ subperiodSplitRecordedMarkSet b F s, ω q s x y z) := by
  by_cases hBase : base x y z = 0
  · simp only [subperiodSplitPositiveBranchWeight, hBase, zero_mul, Finset.sum_const_zero, mul_zero, le_rfl, and_self]
  let W := fun s ↦ (model z).selectionWeight q s (subperiodSplitObservedEndpoints b root F x y z)
  have h := sum_subperiodSplitRootSelectionWeight_bounds b root v l hr τ σ F hRoot radius regularity
    clearance anchorCap visitorCap baseline fill x y z hRad hε hq hq₁ hScale hqSmall hMean hBase
  have hBad : ENNReal.ofReal (∑ s : V → Bool with root ∈ subperiodSplitRecordedMarkSet b F s, W s) ≤
      ENNReal.ofReal (6 * q) * ENNReal.ofReal (∑ s : V → Bool, W s) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h.2
  have hGood : ENNReal.ofReal (1 - 6 * q) * ENNReal.ofReal (∑ s : V → Bool, W s) ≤
      ENNReal.ofReal (∑ s : V → Bool with root ∉ subperiodSplitRecordedMarkSet b F s, W s) := by
    by_cases hq' : 0 ≤ 1 - 6 * q
    · rw [← ENNReal.ofReal_mul hq']
      apply ENNReal.ofReal_le_ofReal
      have hPartition := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (V → Bool)))
        (fun s ↦ root ∈ subperiodSplitRecordedMarkSet b F s) W
      linarith [h.2]
    · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hq')]
  have hSum (S : Finset (V → Bool)) : (∑ s ∈ S, ω q s x y z) =
      base x y z * ENNReal.ofReal (∑ s ∈ S, W s) := by
    simp only [subperiodSplitPositiveBranchWeight, ← Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ h.1 s), W]
  rw [hSum, hSum, hSum]
  exact ⟨(mul_le_mul' le_rfl hBad).trans_eq (by ac_rfl),
    (by ac_rfl : _ = base x y z * (ENNReal.ofReal (1 - 6 * q) * ENNReal.ofReal (∑ s, W s))).trans_le
      (mul_le_mul' le_rfl hGood)⟩

/-- The actual split slice loses at most `6q` of its mass by recording a
surviving root. The complement retains at least the stated fraction. -/
theorem sum_lintegral_subperiodSplitRootSelectionLoss_bounds_ae (hl : 0 < l) (x y : X)
    (hRange : confinementRange v ≤ radius) (hRad : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : boundAE ε x y) :
    let G := (subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap).dynamicGeometry baseline
    let mass := subperiodSplitSliceLaw b v l hr root τ σ x y G Finset.univ F fill univ
    ((∑ s : V → Bool with root ∈ subperiodSplitRecordedMarkSet b F s, ∫⁻ z, ω q s x y z ∂ν) ≤
      ENNReal.ofReal (6 * q) * mass) ∧
    (ENNReal.ofReal (1 - 6 * q) * mass ≤
      ∑ s : V → Bool with root ∉ subperiodSplitRecordedMarkSet b F s, ∫⁻ z, ω q s x y z ∂ν) := by
  intro G mass
  have hMass : (∑ s : V → Bool, ∫⁻ z, ω q s x y z ∂ν) = mass :=
    sum_lintegral_subperiodSplitPositiveBranchWeight_eq_sliceMass_of_marginal b root v l hr τ σ F hRoot
      radius regularity clearance anchorCap visitorCap baseline fill q x y
      (SubperiodSplitDeficitBoundAE.projects b root v l hr τ σ F radius regularity clearance
        anchorCap visitorCap baseline fill hl hRoot x y hRange hRad hε hq hq₁ hScale hqSmall hMean)
  have hMeas (s : V → Bool) : Measurable (ω q s x y) :=
    measurable_subperiodSplitPositiveBranchWeight b root v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill hRoot q s x y
  have hMean' : ∀ᵐ z ∂ν, boundAt ε x y z := hMean
  have hPoint := hMean'.mono fun z hz ↦ sum_subperiodSplitRootPositiveWeight_bounds
    b root v l hr τ σ F hRoot radius regularity clearance anchorCap visitorCap baseline fill
    x y z hRad hε hq hq₁ hScale hqSmall hz
  rw [← hMass]
  simp_rw [← lintegral_finsetSum _ (fun s _ ↦ hMeas s)]
  simp_rw [← lintegral_const_mul _ (Finset.measurable_sum _ fun s _ ↦ hMeas s)]
  exact ⟨lintegral_mono_ae (hPoint.mono fun _ h ↦ h.1), lintegral_mono_ae (hPoint.mono fun _ h ↦ h.2)⟩

omit F hRoot in
/-- The surviving diagonal mass for one root and original pair of
permutations after omitting all selections incident to that root. -/
def subperiodSplitRootFreeDiagonalMass (q : ℝ) (x : X) : ℝ≥0∞ :=
  ∑ F' : rootSurvivingFrozenSets b root,
    let hF' := (Finset.mem_filter.mp F'.property).2
    ∑ s : RemainingArm F'.val.val → Bool with root ∉ subperiodSplitRecordedMarkSet b F'.val.val s,
      ∫⁻ z, subperiodSplitPositiveBranchWeight b root v l hr τ σ F'.val.val radius regularity clearance
        anchorCap visitorCap baseline fill hF' q s x x z
        ∂subperiodSplitFrozenReference b root l hr τ σ F'.val.val 0 0

omit F hRoot in
/-- Sum the exact (6q) loss over all originally surviving frozen sets. -/
theorem subperiodSplitRootFreeDiagonalMass_ge_ae (hl : 0 < l) (x : X)
    (hRange : confinementRange v ≤ radius) (hRad : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : ∀ F' (hF' : root ∉ F'), SubperiodSplitDeficitBoundAE b root v l hr τ σ F' hF'
      radius regularity clearance anchorCap visitorCap baseline fill ε x x) :
    ENNReal.ofReal (1 - 6 * q) *
        canonicalSubperiodSurvivingSplitDiagonalMass b r radius regularity clearance anchorCap visitorCap
          v l hr root τ σ baseline Finset.univ fill x ≤
      subperiodSplitRootFreeDiagonalMass b root v l hr τ σ radius regularity clearance anchorCap visitorCap baseline fill q x := by
  let S : Finset (Fin b.particles) := Finset.univ
  let P := rootSurvivingFrozenSets b root
  let G := (subperiodSplitFreezeData b root x x r radius regularity clearance anchorCap visitorCap).dynamicGeometry baseline
  let mass (F' : S.powerset) := subperiodSplitSliceLaw b v l hr root τ σ x x G S F'.val fill univ
  have hSum : canonicalSubperiodSurvivingSplitDiagonalMass b r radius regularity clearance anchorCap visitorCap
      v l hr root τ σ baseline S fill x = ∑ F' : P, mass F'.val := by
    change (∑ F' : S.powerset, if root ∉ F'.val then mass F' else 0) = _
    rw [← Finset.sum_filter]
    exact (Finset.sum_coe_sort P mass).symm
  rw [hSum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro F' _
  let hF' := (Finset.mem_filter.mp F'.property).2
  exact (sum_lintegral_subperiodSplitRootSelectionLoss_bounds_ae b root v l hr τ σ F'.val.val hF'
    radius regularity clearance anchorCap visitorCap baseline fill hl x x hRange hRad hε hq hq₁
    hScale hqSmall (hMean F'.val.val hF')).2

private theorem subperiodSplitRecordedAffinity_diag (hl : 0 < l) (q : ℝ)
    (s : V → Bool) (x : X) :
    subperiodSplitRecordedAffinity b root v l hr F hRoot radius regularity clearance anchorCap visitorCap
      baseline fill q s x x =
    ∑ a : Equiv.Perm (Fin b.particles), ∑ c : Equiv.Perm (Fin b.particles),
      ∫⁻ z, subperiodSplitPositiveBranchWeight b root v l hr a c F radius regularity clearance
        anchorCap visitorCap baseline fill hRoot q s x x z ∂subperiodSplitFrozenReference b root l hr a c F 0 0 := by
  have hPow (t : ℝ≥0∞) : (t * t) ^ (1 / 2 : ℝ) = t := by
    rw [← pow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.rpow_one]
  unfold subperiodSplitRecordedAffinity
  simp only [hPow]
  exact sum_subperiodSplitFibreMass_eq_fullSum b root v l hr F hRoot radius regularity clearance
    anchorCap visitorCap baseline fill hl (subperiodSplitRecordedMarkSet b F s)
    (subset_subperiodSplitRecordedMarkSet b F s) q s x x

omit root τ σ F hRoot in
/-- On the diagonal the recorded-fibre affinity agrees exactly with the
root-free positive mass, using the same canonical factors as the closed law. -/
theorem canonicalSubperiodRecordedAffinity_diag_eq_rootFreeMass (T : Temperature) (hl : 0 < l) (q : ℝ) (x : X) :
    canonicalSubperiodRecordedAffinity b v l hr radius regularity clearance anchorCap visitorCap baseline fill T q x x =
      canonicalSubperiodLiftedNormalization b v T *
        ∑ root : Fin b.particles, ∑ τ : Equiv.Perm (Fin b.particles), ∑ σ : Equiv.Perm (Fin b.particles),
          subperiodSplitRootFreeDiagonalMass b root v l hr τ σ radius regularity clearance anchorCap visitorCap
            baseline fill q x := by
  unfold canonicalSubperiodRecordedAffinity canonicalSubperiodLiftedNormalization
  dsimp only
  rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.factorial_pos b.particles), ENNReal.ofReal_natCast, pow_two, ← mul_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro root _
  let P := rootSurvivingFrozenSets b root
  let M (F' : P) (s : RemainingArm F'.val.val → Bool) (a c : Equiv.Perm (Fin b.particles)) :=
    let hF' := (Finset.mem_filter.mp F'.property).2
    ∫⁻ z, subperiodSplitPositiveBranchWeight b root v l hr a c F'.val.val radius regularity clearance
      anchorCap visitorCap baseline fill hF' q s x x z ∂subperiodSplitFrozenReference b root l hr a c F'.val.val 0 0
  let U (F' : P) := (Finset.univ : Finset (RemainingArm F'.val.val → Bool)).filter
    (fun s ↦ root ∉ subperiodSplitRecordedMarkSet b F'.val.val s)
  have hPerm (F' : P) : (∑ s ∈ U F', ∑ a, ∑ c, M F' s a c) = ∑ a, ∑ c, ∑ s ∈ U F', M F' s a c := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_comm
  calc
    _ = ∑ F' : P, ∑ s ∈ U F', ∑ a, ∑ c, M F' s a c := by
      apply Finset.sum_congr rfl
      intro F' _
      apply Finset.sum_congr rfl
      intro s _
      exact subperiodSplitRecordedAffinity_diag b root v l hr F'.val.val (Finset.mem_filter.mp F'.property).2
        radius regularity clearance anchorCap visitorCap baseline fill hl q s x
    _ = ∑ F' : P, ∑ a, ∑ c, ∑ s ∈ U F', M F' s a c := Finset.sum_congr rfl fun F' _ ↦ hPerm F'
    _ = _ := by
      change _ = ∑ a, ∑ c, ∑ F' : P, ∑ s ∈ U F', M F' s a c
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm

omit root τ σ F hRoot in
/-- With the exact canonical normalization, the diagonal on the surviving
recorded/free fibres loses at most (6q) of the original surviving-root mass. -/
theorem canonicalSubperiodRecordedAffinity_diag_ge_ae (T : Temperature) (hl : 0 < l) (x : X)
    (hRange : confinementRange v ≤ radius) (hRad : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : ∀ (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles)) F' (hF' : root ∉ F'),
      SubperiodSplitDeficitBoundAE b root v l hr τ σ F' hF'
        radius regularity clearance anchorCap visitorCap baseline fill ε x x) :
    ENNReal.ofReal (1 - 6 * q) * canonicalSubperiodSurvivingRootKernel b v T l hr x x radius regularity clearance
      anchorCap visitorCap baseline fill ≤
      canonicalSubperiodRecordedAffinity b v l hr radius regularity clearance anchorCap visitorCap baseline fill T q x x := by
  rw [canonicalSubperiodRecordedAffinity_diag_eq_rootFreeMass b v l hr radius regularity clearance anchorCap visitorCap
    baseline fill T hl q x]
  unfold canonicalSubperiodSurvivingRootKernel
  dsimp only
  have hN : canonicalSubperiodLiftedNormalization b v T =
      (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ * (b.particles.factorial : ℝ≥0∞)⁻¹ *
        (b.particles.factorial : ℝ≥0∞)⁻¹ := by
    unfold canonicalSubperiodLiftedNormalization
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.factorial_pos b.particles), ENNReal.ofReal_natCast,
      pow_two, ← mul_assoc]
  rw [← hN, mul_left_comm, Finset.mul_sum]
  refine mul_le_mul' le_rfl (Finset.sum_le_sum fun root _ ↦ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have h := subperiodSplitRootFreeDiagonalMass_ge_ae b root v l hr a c radius regularity clearance anchorCap visitorCap
    baseline fill hl x hRange hRad hε hq hq₁ hScale hqSmall (hMean root a c)
  simpa only [canonicalSubperiodSurvivingSplitDiagonalMass, Finset.sum_filter] using h

omit root τ σ F hRoot in
/-- Integrate each root-free diagonal branch over the physical region
with the same permutation and partition normalization as the closed law. -/
theorem canonicalSubperiodRootFreeIntegratedMass_ge_ae (T : Temperature) (hl : 0 < l)
    {Q : Set X} (hQ : MeasurableSet Q) (hRange : confinementRange v ≤ radius) (hRad : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : ∀ (x : X), x ∈ Q → ∀ (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles)) F'
      (hF' : root ∉ F'), SubperiodSplitDeficitBoundAE b root v l hr τ σ F' hF'
        radius regularity clearance anchorCap visitorCap baseline fill ε x x) :
    ENNReal.ofReal (1 - 6 * q) *
        (∫⁻ p, (canonicalSubperiodSurvivingCount b r radius regularity clearance anchorCap visitorCap baseline
          Finset.univ Q p : ℝ≥0∞) ∂canonicalSubperiodLiftedMeasure b v T l hr) ≤
      canonicalSubperiodLiftedNormalization b v T *
        ∑ τ : Equiv.Perm (Fin b.particles), ∑ σ : Equiv.Perm (Fin b.particles), ∑ root : Fin b.particles,
          ∫⁻ x in Q, subperiodSplitRootFreeDiagonalMass b root v l hr τ σ radius regularity clearance anchorCap
            visitorCap baseline fill q x ∂volume := by
  rw [lintegral_canonicalSubperiodSurvivingCount_eq_diagonal b r radius regularity clearance anchorCap visitorCap
    v T hl hr baseline fill Q hQ, mul_left_comm, Finset.mul_sum]
  refine mul_le_mul' le_rfl (Finset.sum_le_sum fun τ _ ↦ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun root _ ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' hQ fun x hx ↦ subperiodSplitRootFreeDiagonalMass_ge_ae b root v l hr τ σ radius
    regularity clearance anchorCap visitorCap baseline fill hl x hRange hRad hε hq hq₁ hScale hqSmall (hMean x hx root τ σ)

omit root τ σ F hRoot in
/-- With the root position varying, the physical surviving-root diagonal
integrates to the exact closed canonical unfrozen count. -/
theorem lintegral_canonicalSubperiodSurvivingRootKernel_diag (T : Temperature) (hl : 0 < l)
    {Q : Set X} (hQ : MeasurableSet Q) :
    (∫⁻ x in Q, canonicalSubperiodSurvivingRootKernel b v T l hr x x radius regularity clearance
      anchorCap visitorCap baseline fill ∂volume) =
      ∫⁻ p, (canonicalSubperiodSurvivingCount b r radius regularity clearance anchorCap visitorCap baseline
        Finset.univ Q p : ℝ≥0∞) ∂canonicalSubperiodLiftedMeasure b v T l hr := by
  let M (a c : Equiv.Perm (Fin b.particles)) (i : Fin b.particles) :=
    canonicalSubperiodSurvivingSplitDiagonalMass b r radius regularity clearance anchorCap visitorCap
      v l hr i a c baseline Finset.univ fill
  let N := canonicalSubperiodLiftedNormalization b v T
  have hM (a c : Equiv.Perm (Fin b.particles)) (i : Fin b.particles) : Measurable (M a c i) :=
    measurable_canonicalSubperiodSurvivingSplitDiagonalMass b v i hl hr a c radius regularity clearance
      anchorCap visitorCap baseline Finset.univ fill
  have hEq (x : X) : canonicalSubperiodSurvivingRootKernel b v T l hr x x radius regularity clearance
      anchorCap visitorCap baseline fill = N * ∑ a, ∑ c, ∑ i, M a c i x := by
    have hN : N = (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ *
        (b.particles.factorial : ℝ≥0∞)⁻¹ * (b.particles.factorial : ℝ≥0∞)⁻¹ := by
      unfold N canonicalSubperiodLiftedNormalization
      rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.factorial_pos b.particles), ENNReal.ofReal_natCast,
        pow_two, ← mul_assoc]
    unfold canonicalSubperiodSurvivingRootKernel
    dsimp only
    rw [hN]
    congr 1
    calc
      _ = ∑ i, ∑ a, ∑ c, M a c i x := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro c _
        simp only [M, canonicalSubperiodSurvivingSplitDiagonalMass, Finset.sum_filter]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
  have hSum : Measurable (fun x : X ↦ ∑ a, ∑ c, ∑ i, M a c i x) :=
    Finset.measurable_fun_sum _ fun a _ ↦ Finset.measurable_fun_sum _ fun c _ ↦ Finset.measurable_fun_sum _ fun i _ ↦ hM a c i
  simp_rw [hEq]
  rw [lintegral_const_mul N hSum, lintegral_canonicalSubperiodSurvivingCount_eq_diagonal b r radius regularity
    clearance anchorCap visitorCap v T hl hr baseline fill Q hQ]
  apply congrArg (N * ·)
  rw [lintegral_finsetSum _ (fun a _ ↦ Finset.measurable_fun_sum _ fun c _ ↦ Finset.measurable_fun_sum _ fun i _ ↦ hM a c i)]
  apply Finset.sum_congr rfl
  intro a _
  rw [lintegral_finsetSum _ (fun c _ ↦ Finset.measurable_fun_sum _ fun i _ ↦ hM a c i)]
  apply Finset.sum_congr rfl
  intro c _
  exact lintegral_finsetSum _ (fun i _ ↦ hM a c i)

omit root τ σ F hRoot in
/-- The normalized physical diagonal affinity of the retained roots has
at least (1-6q) of the mean surviving count in every measurable region. -/
theorem lintegral_canonicalSubperiodRecordedAffinity_diag_ge_ae (T : Temperature) (hl : 0 < l)
    {Q : Set X} (hQ : MeasurableSet Q) (hRange : confinementRange v ≤ radius) (hRad : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : ∀ (x : X), x ∈ Q → ∀ (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles)) F'
      (hF' : root ∉ F'), SubperiodSplitDeficitBoundAE b root v l hr τ σ F' hF'
        radius regularity clearance anchorCap visitorCap baseline fill ε x x) :
    ENNReal.ofReal (1 - 6 * q) *
        (∫⁻ p, (canonicalSubperiodSurvivingCount b r radius regularity clearance anchorCap visitorCap baseline
          Finset.univ Q p : ℝ≥0∞) ∂canonicalSubperiodLiftedMeasure b v T l hr) ≤
      ∫⁻ x in Q, canonicalSubperiodRecordedAffinity b v l hr radius regularity clearance anchorCap visitorCap
        baseline fill T q x x ∂volume := by
  rw [← lintegral_canonicalSubperiodSurvivingRootKernel_diag b v l hr radius regularity clearance anchorCap
    visitorCap baseline fill T hl hQ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' hQ fun x hx ↦ canonicalSubperiodRecordedAffinity_diag_ge_ae b v l hr radius regularity
    clearance anchorCap visitorCap baseline fill T hl x hRange hRad hε hq hq₁ hScale hqSmall (hMean x hx)

theorem sum_lintegral_subperiodSplitRootSelectionLoss_bounds (hl : 0 < l) (x y : X)
    (hRange : confinementRange v ≤ radius) (hRad : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : SubperiodSplitDeficitBound b root v l hr τ σ F hRoot radius regularity clearance
      anchorCap visitorCap baseline fill ε x y) :
    let G := (subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap).dynamicGeometry baseline
    let mass := subperiodSplitSliceLaw b v l hr root τ σ x y G Finset.univ F fill univ
    ((∑ s : V → Bool with root ∈ subperiodSplitRecordedMarkSet b F s, ∫⁻ z, ω q s x y z ∂ν) ≤
      ENNReal.ofReal (6 * q) * mass) ∧
    (ENNReal.ofReal (1 - 6 * q) * mass ≤
      ∑ s : V → Bool with root ∉ subperiodSplitRecordedMarkSet b F s, ∫⁻ z, ω q s x y z ∂ν) :=
  sum_lintegral_subperiodSplitRootSelectionLoss_bounds_ae b root v l hr τ σ F hRoot radius regularity clearance
    anchorCap visitorCap baseline fill hl x y hRange hRad hε hq hq₁ hScale hqSmall
    (Filter.Eventually.of_forall hMean)

omit F hRoot in
theorem subperiodSplitRootFreeDiagonalMass_ge (hl : 0 < l) (x : X)
    (hRange : confinementRange v ≤ radius) (hRad : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : ∀ F' (hF' : root ∉ F'), SubperiodSplitDeficitBound b root v l hr τ σ F' hF'
      radius regularity clearance anchorCap visitorCap baseline fill ε x x) :
    ENNReal.ofReal (1 - 6 * q) *
        canonicalSubperiodSurvivingSplitDiagonalMass b r radius regularity clearance anchorCap visitorCap
          v l hr root τ σ baseline Finset.univ fill x ≤
      subperiodSplitRootFreeDiagonalMass b root v l hr τ σ radius regularity clearance anchorCap visitorCap baseline fill q x :=
  subperiodSplitRootFreeDiagonalMass_ge_ae b root v l hr τ σ radius regularity clearance
    anchorCap visitorCap baseline fill hl x hRange hRad hε hq hq₁ hScale hqSmall
    (fun F' hF' ↦ Filter.Eventually.of_forall (hMean F' hF'))

omit root τ σ F hRoot in
theorem canonicalSubperiodRecordedAffinity_diag_ge (T : Temperature) (hl : 0 < l) (x : X)
    (hRange : confinementRange v ≤ radius) (hRad : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : ∀ (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles)) F' (hF' : root ∉ F'),
      SubperiodSplitDeficitBound b root v l hr τ σ F' hF'
        radius regularity clearance anchorCap visitorCap baseline fill ε x x) :
    ENNReal.ofReal (1 - 6 * q) * canonicalSubperiodSurvivingRootKernel b v T l hr x x radius regularity clearance
      anchorCap visitorCap baseline fill ≤
      canonicalSubperiodRecordedAffinity b v l hr radius regularity clearance anchorCap visitorCap baseline fill T q x x :=
  canonicalSubperiodRecordedAffinity_diag_ge_ae b v l hr radius regularity clearance anchorCap visitorCap
    baseline fill T hl x hRange hRad hε hq hq₁ hScale hqSmall
    (fun root τ σ F' hF' ↦ Filter.Eventually.of_forall (hMean root τ σ F' hF'))

omit root τ σ F hRoot in
theorem canonicalSubperiodRootFreeIntegratedMass_ge (T : Temperature) (hl : 0 < l)
    {Q : Set X} (hQ : MeasurableSet Q) (hRange : confinementRange v ≤ radius) (hRad : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : ∀ (x : X), x ∈ Q → ∀ (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles)) F'
      (hF' : root ∉ F'), SubperiodSplitDeficitBound b root v l hr τ σ F' hF'
        radius regularity clearance anchorCap visitorCap baseline fill ε x x) :
    ENNReal.ofReal (1 - 6 * q) *
        (∫⁻ p, (canonicalSubperiodSurvivingCount b r radius regularity clearance anchorCap visitorCap baseline
          Finset.univ Q p : ℝ≥0∞) ∂canonicalSubperiodLiftedMeasure b v T l hr) ≤
      canonicalSubperiodLiftedNormalization b v T *
        ∑ τ : Equiv.Perm (Fin b.particles), ∑ σ : Equiv.Perm (Fin b.particles), ∑ root : Fin b.particles,
          ∫⁻ x in Q, subperiodSplitRootFreeDiagonalMass b root v l hr τ σ radius regularity clearance anchorCap
            visitorCap baseline fill q x ∂volume :=
  canonicalSubperiodRootFreeIntegratedMass_ge_ae b v l hr radius regularity clearance anchorCap visitorCap
    baseline fill T hl hQ hRange hRad hε hq hq₁ hScale hqSmall
    (fun x hx root τ σ F' hF' ↦ Filter.Eventually.of_forall (hMean x hx root τ σ F' hF'))

omit root τ σ F hRoot in
theorem lintegral_canonicalSubperiodRecordedAffinity_diag_ge (T : Temperature) (hl : 0 < l)
    {Q : Set X} (hQ : MeasurableSet Q) (hRange : confinementRange v ≤ radius) (hRad : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : ∀ (x : X), x ∈ Q → ∀ (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles)) F'
      (hF' : root ∉ F'), SubperiodSplitDeficitBound b root v l hr τ σ F' hF'
        radius regularity clearance anchorCap visitorCap baseline fill ε x x) :
    ENNReal.ofReal (1 - 6 * q) *
        (∫⁻ p, (canonicalSubperiodSurvivingCount b r radius regularity clearance anchorCap visitorCap baseline
          Finset.univ Q p : ℝ≥0∞) ∂canonicalSubperiodLiftedMeasure b v T l hr) ≤
      ∫⁻ x in Q, canonicalSubperiodRecordedAffinity b v l hr radius regularity clearance anchorCap visitorCap
        baseline fill T q x x ∂volume :=
  lintegral_canonicalSubperiodRecordedAffinity_diag_ge_ae b v l hr radius regularity clearance anchorCap visitorCap
    baseline fill T hl hQ hRange hRad hε hq hq₁ hScale hqSmall
    (fun x hx root τ σ F' hF' ↦ Filter.Eventually.of_forall (hMean x hx root τ σ F' hF'))

end
end BoseEinstein
