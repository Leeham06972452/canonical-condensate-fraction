import BoseEinstein.OpenArmSplitSubperiodAssignmentMass
import BoseEinstein.CanonicalOpenCycleSymmetry

/-! # The physical open kernel dominates the positive diagonal affinities -/

namespace BoseEinstein

open MeasureTheory OpenArmFreezeContext Set
open OAI.HardSphere
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (root : Fin b.particles) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
variable (F : Finset (Fin b.particles)) (hRoot : root ∉ F)
variable (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable (fill : SubperiodSplitArm b)

local notation "V" => RemainingArm F
local notation "X" => Torus b.side
local notation "ν" => fun a c ↦ subperiodSplitFrozenReference b root l hr a c F 0 0
local notation "ω" => fun a c ↦ subperiodSplitPositiveBranchWeight b root v l hr a c F radius regularity
  clearance anchorCap visitorCap baseline fill hRoot
local notation "fibre" => fun a c ↦ subperiodSplitPositiveFibreWeight b root v l hr a c F hRoot
  radius regularity clearance anchorCap visitorCap baseline fill

/-- All frozen labels and the surviving labels incident to a selected arm. -/
def subperiodSplitRecordedMarkSet (s : V → Bool) : Finset (Fin b.particles) :=
  F ∪ (Finset.univ.filter (fun j : V ↦ s j = true)).image (fun j ↦ j.val.1)

theorem subset_subperiodSplitRecordedMarkSet (s : V → Bool) : F ⊆ subperiodSplitRecordedMarkSet b F s :=
  Finset.subset_union_left

theorem mem_subperiodSplitRecordedMarkSet_of_selected (s : V → Bool) (j : V) (hj : s j = true) :
    j.val.1 ∈ subperiodSplitRecordedMarkSet b F s :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩)

local notation "recorded" => subperiodSplitRecordedMarkSet b F

/-- The exact sum of physical affinity on the common-record fibres for
one fixed selection, with the two original canonical anchor lists. -/
def subperiodSplitRecordedAffinity (q : ℝ) (s : V → Bool) (x y : X) : ℝ≥0∞ :=
  ∑ k : CanonicalRecordedAnchors (recorded s), ∑ m : CanonicalRecordedAnchors (recorded s),
    let a := canonicalRecordedAnchorRepresentative (recorded s) k
    let c := canonicalRecordedAnchorRepresentative (recorded s) m
    ∫⁻ z, ((fibre a c) (recorded s) q s x x z * (fibre a c) (recorded s) q s y y z) ^
      (1 / 2 : ℝ) ∂(ν a c)

local notation "affinity" => subperiodSplitRecordedAffinity b root v l hr F hRoot radius regularity
  clearance anchorCap visitorCap baseline fill

private theorem sum_subperiodSplitFibreMass_eq_fullSum (hl : 0 < l)
    (D : Finset (Fin b.particles)) (hFD : F ⊆ D) (q : ℝ) (s : V → Bool) (x y : X) :
    (∑ k : CanonicalRecordedAnchors D, ∑ m : CanonicalRecordedAnchors D,
      let a := canonicalRecordedAnchorRepresentative D k
      let c := canonicalRecordedAnchorRepresentative D m
      ∫⁻ z, (fibre a c) D q s x y z ∂(ν a c)) =
      ∑ a : Equiv.Perm (Fin b.particles), ∑ c : Equiv.Perm (Fin b.particles),
        ∫⁻ z, (ω a c) q s x y z ∂(ν a c) := by
  let f (a c : Equiv.Perm (Fin b.particles)) := ∫⁻ z, (ω a c) q s x y z ∂(ν a c)
  rw [sum_canonicalAssignments_by_recorded_free D f]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro m _
  let a := canonicalRecordedAnchorRepresentative D k
  let c := canonicalRecordedAnchorRepresentative D m
  calc
    _ = ∑ a' : CanonicalAssignmentFibre D a, ∑ c' : CanonicalAssignmentFibre D c, f a'.val c'.val :=
      lintegral_subperiodSplitPositiveFibreWeight_eq_sum b root v l hr a c F hRoot radius regularity clearance
        anchorCap visitorCap baseline fill hl D hFD q s x y
    _ = _ := sum_canonicalAssignmentFibres D a c (fun a' c' ↦ f a'.val c'.val)

/-- Summing over the recorded anchor lists counts each original
assignment once. The diagonal affinity is at most the mean of the
canonical crossed masses before the selection is forgotten. -/
theorem subperiodSplitRecordedAffinity_le (hl : 0 < l) (q : ℝ) (s : V → Bool)
    (hFree : root ∉ recorded s) (x y : X) :
    affinity q s x y ≤ (2 : ℝ≥0∞)⁻¹ *
      ((∑ a : Equiv.Perm (Fin b.particles), ∑ c : Equiv.Perm (Fin b.particles),
        ∫⁻ z, (ω a c) q s x y z ∂(ν a c)) +
        ∑ a : Equiv.Perm (Fin b.particles), ∑ c : Equiv.Perm (Fin b.particles),
          ∫⁻ z, (ω a c) q s y x z ∂(ν a c)) := by
  let D := recorded s
  let M (t t' : X) (k m : CanonicalRecordedAnchors D) :=
    let a := canonicalRecordedAnchorRepresentative D k
    let c := canonicalRecordedAnchorRepresentative D m
    ∫⁻ z, (fibre a c) D q s t t' z ∂(ν a c)
  have hFD : F ⊆ D := subset_subperiodSplitRecordedMarkSet b F s
  have hIn (j : V) (hj : s j = true) : j.val.1 ∈ D := mem_subperiodSplitRecordedMarkSet_of_selected b F s j hj
  calc
    _ ≤ ∑ k, ∑ m, (2 : ℝ≥0∞)⁻¹ * (M x y k m + M y x k m) := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro m _
      exact lintegral_subperiodSplitPositiveFibreWeight_affinity_le b root v l hr
        (canonicalRecordedAnchorRepresentative D k) (canonicalRecordedAnchorRepresentative D m) F hRoot
        radius regularity clearance anchorCap visitorCap baseline fill D hFD hFree q s hIn x y
    _ = (2 : ℝ≥0∞)⁻¹ * ((∑ k, ∑ m, M x y k m) + ∑ k, ∑ m, M y x k m) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = _ := by
      rw [show (∑ k, ∑ m, M x y k m) = _ from
        sum_subperiodSplitFibreMass_eq_fullSum b root v l hr F hRoot radius regularity clearance
          anchorCap visitorCap baseline fill hl D hFD q s x y,
        show (∑ k, ∑ m, M y x k m) = _ from
        sum_subperiodSplitFibreMass_eq_fullSum b root v l hr F hRoot radius regularity clearance
          anchorCap visitorCap baseline fill hl D hFD q s y x]

/-- Sum the affinities over all positive selections leaving the root free.
The result is bounded by the mean of the two crossed physical slice sums. -/
theorem sum_subperiodSplitRecordedAffinity_le_sliceMass_of_marginals
    (hl : 0 < l) (x y : X) (q : ℝ)
    (hMarginal : ∀ (a c : Equiv.Perm (Fin b.particles)) (t t' : X), (t = x ∧ t' = y ∨ t = y ∧ t' = x) →
      SubperiodSplitPositiveBranchProjects b root v l hr a c F hRoot radius regularity clearance
        anchorCap visitorCap baseline fill q t t') :
    let mass (t t' : X) :=
      let G := (subperiodSplitFreezeData b root t t' r radius regularity clearance anchorCap visitorCap).dynamicGeometry baseline
      ∑ a : Equiv.Perm (Fin b.particles), ∑ c : Equiv.Perm (Fin b.particles),
        subperiodSplitSliceLaw b v l hr root a c t t' G Finset.univ F fill univ
    (∑ s : V → Bool with root ∉ recorded s, affinity q s x y) ≤
      (2 : ℝ≥0∞)⁻¹ * (mass x y + mass y x) := by
  intro mass
  let M (a c : Equiv.Perm (Fin b.particles)) (s : V → Bool) (t t' : X) :=
    ∫⁻ z, (ω a c) q s t t' z ∂(ν a c)
  let U (t t' : X) (s : V → Bool) := ∑ a, ∑ c, M a c s t t'
  let R := (Finset.univ : Finset (V → Bool)).filter fun s ↦ root ∉ recorded s
  have hBound (t t' : X) (h : (t = x ∧ t' = y) ∨ (t = y ∧ t' = x)) :
      (∑ s ∈ R, U t t' s) ≤ mass t t' := by
    calc
      _ ≤ ∑ s : V → Bool, U t t' s :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ bot_le)
      _ = ∑ a, ∑ c, ∑ s, M a c s t t' := by
        unfold U
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro c _
        exact sum_lintegral_subperiodSplitPositiveBranchWeight_eq_sliceMass_of_marginal b root v l hr a c F hRoot
          radius regularity clearance anchorCap visitorCap baseline fill q t t' (hMarginal a c t t' h)
  calc
    _ ≤ ∑ s ∈ R, (2 : ℝ≥0∞)⁻¹ * (U x y s + U y x s) := by
      apply Finset.sum_le_sum
      intro s hs
      exact subperiodSplitRecordedAffinity_le b root v l hr F hRoot radius regularity clearance
        anchorCap visitorCap baseline fill hl q s (Finset.mem_filter.mp hs).2 x y
    _ = (2 : ℝ≥0∞)⁻¹ * ((∑ s ∈ R, U x y s) + ∑ s ∈ R, U y x s) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := mul_le_mul' le_rfl (add_le_add (hBound x y (Or.inl ⟨rfl, rfl⟩))
      (hBound y x (Or.inr ⟨rfl, rfl⟩)))

/-- The supported pointwise pair-mean estimate supplies both physical
crossed marginals. -/
theorem sum_subperiodSplitRecordedAffinity_le_sliceMass
    (hl : 0 < l) (x y : X) (hRange : confinementRange v ≤ radius) (hRad : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : ∀ (a c : Equiv.Perm (Fin b.particles)) (t t' : X), (t = x ∧ t' = y ∨ t = y ∧ t' = x) →
      SubperiodSplitDeficitBound b root v l hr a c F hRoot radius regularity clearance
        anchorCap visitorCap baseline fill ε t t') :
    let mass (t t' : X) :=
      let G := (subperiodSplitFreezeData b root t t' r radius regularity clearance anchorCap visitorCap).dynamicGeometry baseline
      ∑ a : Equiv.Perm (Fin b.particles), ∑ c : Equiv.Perm (Fin b.particles),
        subperiodSplitSliceLaw b v l hr root a c t t' G Finset.univ F fill univ
    (∑ s : V → Bool with root ∉ recorded s, affinity q s x y) ≤
      (2 : ℝ≥0∞)⁻¹ * (mass x y + mass y x) :=
  sum_subperiodSplitRecordedAffinity_le_sliceMass_of_marginals b root v l hr F hRoot radius regularity clearance
    anchorCap visitorCap baseline fill hl x y q fun a c t t' h ↦
      map_forget_subperiodSplitPositiveBranchMeasure b root v l hr a c F radius regularity clearance
        anchorCap visitorCap baseline fill hl hRoot t t' hRange hRad hε hq hq₁ hScale hqSmall
        (hMean a c t t' h)

/-- Terminal frozen sets on which the distinguished mark has survived. -/
def survivingSubperiodFrozenSets (b : Box) (root : Fin b.particles) :
    Finset ((Finset.univ : Finset (Fin b.particles)).powerset) :=
  Finset.univ.filter fun F ↦ root ∉ F.val

omit F hRoot in
/-- All surviving-root affinities with the canonical partition and the
two permutation factorials. The frozen and selection tags are retained. -/
def canonicalSubperiodRecordedAffinity (T : Temperature) (q : ℝ) (x y : X) : ℝ≥0∞ :=
  let Z := ENNReal.ofReal (interactionPartitionFunction b v T)
  let Nf := (b.particles.factorial : ℝ≥0∞)
  Z⁻¹ * Nf⁻¹ * Nf⁻¹ * ∑ i : Fin b.particles, ∑ F' : survivingSubperiodFrozenSets b i,
    let hF' := (Finset.mem_filter.mp F'.property).2
    ∑ s : RemainingArm F'.val.val → Bool with i ∉ subperiodSplitRecordedMarkSet b F'.val.val s,
      subperiodSplitRecordedAffinity b i v l hr F'.val.val hF' radius regularity
        clearance anchorCap visitorCap baseline fill q s x y

omit F hRoot in
/-- Pointwise, the actual canonical open-cycle kernel dominates the sum
of the physical closed diagonal affinities on the common recorded fibres.
Only the two crossed measured marginals enter. -/
theorem canonicalSubperiodRecordedAffinity_le_openCycleKernel_of_marginals (T : Temperature)
    (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2) (x y : X) (q : ℝ)
    (hMarginal : ∀ (i : Fin b.particles) (F' : Finset (Fin b.particles)) (hF' : i ∉ F')
      (a c : Equiv.Perm (Fin b.particles)) (t t' : X), (t = x ∧ t' = y ∨ t = y ∧ t' = x) →
      SubperiodSplitPositiveBranchProjects b i v l hr a c F' hF' radius regularity clearance
        anchorCap visitorCap baseline fill q t t') :
    canonicalSubperiodRecordedAffinity b v l hr radius regularity clearance anchorCap visitorCap baseline fill
      T q x y ≤ canonicalOpenCycleKernel b v T x y := by
  let Z := ENNReal.ofReal (interactionPartitionFunction b v T)
  let Nf := (b.particles.factorial : ℝ≥0∞)
  let factor := Z⁻¹ * Nf⁻¹ * Nf⁻¹
  let M (t t' : X) (i : Fin b.particles) (F' : survivingSubperiodFrozenSets b i) :=
    let G := (subperiodSplitFreezeData b i t t' r radius regularity clearance anchorCap visitorCap).dynamicGeometry baseline
    ∑ a : Equiv.Perm (Fin b.particles), ∑ c : Equiv.Perm (Fin b.particles),
      subperiodSplitSliceLaw b v l hr i a c t t' G Finset.univ F'.val.val fill univ
  let U (t t' : X) := ∑ i : Fin b.particles, ∑ F' : survivingSubperiodFrozenSets b i, M t t' i F'
  have hU (t t' : X) : factor * U t t' =
      canonicalSubperiodSurvivingRootKernel b v T l hr t t' radius regularity clearance anchorCap visitorCap
        baseline fill := by
    unfold canonicalSubperiodSurvivingRootKernel U
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    let R := survivingSubperiodFrozenSets b i
    let f (F' : (Finset.univ : Finset (Fin b.particles)).powerset) (a c : Equiv.Perm (Fin b.particles)) :=
      let G := (subperiodSplitFreezeData b i t t' r radius regularity clearance anchorCap visitorCap).dynamicGeometry baseline
      subperiodSplitSliceLaw b v l hr i a c t t' G Finset.univ F'.val fill univ
    change (∑ F' : R, ∑ a, ∑ c, f F'.val a c) = ∑ a, ∑ c, ∑ F' ∈ R, f F' a c
    calc
      _ = ∑ F' ∈ R, ∑ a, ∑ c, f F' a c := Finset.sum_coe_sort R _
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
  have hKernel (t t' : X) : factor * U t t' ≤ canonicalOpenCycleKernel b v T t t' := by
    rw [hU t t']
    exact canonicalSubperiodSurvivingRootKernel_le b v T hl hr ht t t' radius regularity clearance
      anchorCap visitorCap baseline fill
  calc
    _ ≤ factor * ∑ i : Fin b.particles, ∑ F' : survivingSubperiodFrozenSets b i,
        (2 : ℝ≥0∞)⁻¹ * (M x y i F' + M y x i F') := by
      apply mul_le_mul' le_rfl
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro F' _
      exact sum_subperiodSplitRecordedAffinity_le_sliceMass_of_marginals b i v l hr F'.val.val
        (Finset.mem_filter.mp F'.property).2 radius regularity clearance anchorCap visitorCap baseline fill hl x y q
        (hMarginal i F'.val.val (Finset.mem_filter.mp F'.property).2)
    _ = (2 : ℝ≥0∞)⁻¹ * (factor * U x y + factor * U y x) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, U]
      rw [← mul_add]
      ac_rfl
    _ ≤ (2 : ℝ≥0∞)⁻¹ * (canonicalOpenCycleKernel b v T x y + canonicalOpenCycleKernel b v T y x) :=
      mul_le_mul' le_rfl (add_le_add (hKernel x y) (hKernel y x))
    _ = _ := by
      rw [canonicalOpenCycleKernel_symm b v T y x, ← two_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul]

omit F hRoot in
/-- A supported pointwise pair-mean bound gives canonical open-kernel
domination through the two crossed physical marginals. -/
theorem canonicalSubperiodRecordedAffinity_le_openCycleKernel (T : Temperature)
    (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2) (x y : X)
    (hRange : confinementRange v ≤ radius) (hRad : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : ∀ (i : Fin b.particles) (F' : Finset (Fin b.particles)) (hF' : i ∉ F')
      (a c : Equiv.Perm (Fin b.particles)) (t t' : X), (t = x ∧ t' = y ∨ t = y ∧ t' = x) →
      SubperiodSplitDeficitBound b i v l hr a c F' hF' radius regularity clearance
        anchorCap visitorCap baseline fill ε t t') :
    canonicalSubperiodRecordedAffinity b v l hr radius regularity clearance anchorCap visitorCap baseline fill
      T q x y ≤ canonicalOpenCycleKernel b v T x y :=
  canonicalSubperiodRecordedAffinity_le_openCycleKernel_of_marginals b v l hr radius regularity clearance
    anchorCap visitorCap baseline fill T hl ht x y q fun i F' hF' a c t t' h ↦
      map_forget_subperiodSplitPositiveBranchMeasure b i v l hr a c F' radius regularity clearance
        anchorCap visitorCap baseline fill hl hF' t t' hRange hRad hε hq hq₁ hScale hqSmall
        (hMean i F' hF' a c t t' h)

end
end BoseEinstein
