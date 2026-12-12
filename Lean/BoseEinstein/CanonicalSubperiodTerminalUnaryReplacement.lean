import BoseEinstein.CanonicalSubperiodTerminalDeletedLaw
import BoseEinstein.DeletionTransportEndpointIntensity

/-! # Replacing the exact terminal-cell probability by the paired unary -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable {b : Box} (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

variable (t : SubperiodRemainderTag b) (p : SubperiodRemainderFibre b t) (a : SubperiodTerminalAssignment t)

local notation "Pos" => Torus b.side
local notation "Bath" => {i : Fin b.particles // i ≠ Sigma.fst t}
local notation "center" => subperiodTerminalBathCenter t p
local notation "first" => subperiodTerminalPairAnchor t p a 0
local notation "K" => subperiodTerminalPairKernel v hr radius regularity clearance
  anchorCap visitorCap baseline fill t p a
local notation "W" => subperiodTerminalAssignmentWeight v l hr radius regularity clearance
  anchorCap visitorCap baseline fill t p a
local notation "C" => subperiodTerminalAssignmentCoefficient v l hr radius regularity clearance
  anchorCap visitorCap baseline fill t p a
local notation "allowed" => fun J ↦ deletionRetainedFixedAllowed b.side J center clearance

/-- The bath pairs still random at the retained stage. Both assignments
are the actual original anchor assignments on this tag. -/
def subperiodTerminalOtherRetained (width : ℝ) : Finset Bath :=
  let pin (i : Bath) (d : Fin 2) :=
    (subperiodHalfAt (subperiodTerminalSplitRecord t p).1.2 d).1
      ((subperiodCanonicalAssignment a.1.val a.2.val d).symm i.val)
  Finset.univ.filter fun i ↦ i.val ∉ t.recorded ∧ torusDistance b.side (pin i 0) (pin i 1) ≤ width

/-- The incoming neighborhood contains every other retained position
whose exclusion ball can reach this root unary. -/
def subperiodTerminalNearbyRetained (width : ℝ) : Finset Bath :=
  (subperiodTerminalOtherRetained t p a width).filter fun i ↦
    torusDistance b.side first (center i) ≤ 7 * radius

/-- The one-body factor excludes the observed frozen, recorded, and
unretained marks. The other retained positions still obey the mutual
exclusions in their joint law. -/
def subperiodTerminalRetainedUnaryRaw (width : ℝ) : Pos → ℝ :=
  deletionTerminalPairedSummand b.side (allowed (Finset.univ \ subperiodTerminalOtherRetained t p a width)) K

/-- The normalized one-body density before the mutual retained exclusions. -/
def subperiodTerminalRetainedUnaryDensity (width : ℝ) : Pos → ℝ :=
  deletionNormalizedDensity volume (subperiodTerminalRetainedUnaryRaw v hr radius regularity clearance
    anchorCap visitorCap baseline fill t p a width)

/-- The actual probability of the terminal cell given the assignment
and all other positions, including the retained ones. -/
def subperiodTerminalActualCellProbability (q : ℝ) (Q : Set Pos) : ℝ :=
  ∫ x in Q, deletionNormalizedDensity volume (fun z ↦ (W q z).toReal) x

local notation "raw" => subperiodTerminalRetainedUnaryRaw v hr radius regularity clearance
  anchorCap visitorCap baseline fill t p a
local notation "unary" => subperiodTerminalRetainedUnaryDensity v hr radius regularity clearance
  anchorCap visitorCap baseline fill t p a

private theorem terminal_allAllowed_eq_inter (J : Finset Bath) :
    allowed Finset.univ = allowed (Finset.univ \ J) ∩ allowed J := by
  ext x
  simp only [deletionRetainedFixedAllowed, mem_inter_iff, mem_compl_iff, mem_iUnion, not_exists]
  constructor
  · intro h
    exact ⟨fun j _ ↦ h j (Finset.mem_univ j), fun j _ ↦ h j (Finset.mem_univ j)⟩
  · rintro ⟨h, h'⟩ i _
    by_cases hi : i ∈ J
    · exact h' i hi
    · exact h i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)

set_option maxHeartbeats 950000 in
private theorem terminalAssignmentWeight_toReal_eq_nearby (q width : ℝ) (hClear : clearance ≤ radius)
    (hSupport : ∀ x, raw width x ≠ 0 → torusDistance b.side first x ≤ 6 * radius) (x : Pos) :
    (W q x).toReal = (C q).toReal * (allowed (subperiodTerminalNearbyRetained radius t p a width)).indicator
      (raw width) x := by
  let J := subperiodTerminalOtherRetained t p a width
  let N := subperiodTerminalNearbyRetained radius t p a width
  let A := allowed (Finset.univ \ J)
  let P (x : Pos) := ∏ i : Fin 2, (K i x).toReal
  rw [subperiodTerminalAssignmentWeight_toReal_eq_pair v l hr radius regularity clearance
    anchorCap visitorCap baseline fill t p a q]
  change (C q).toReal * (allowed Finset.univ).indicator P x = _
  rw [terminal_allAllowed_eq_inter clearance t p J]
  have hRaw : raw width = A.indicator P := rfl
  congr 1
  change (A ∩ allowed J).indicator P x = (allowed N).indicator (raw width) x
  have hSplit : (A ∩ allowed J).indicator P x = (allowed J).indicator (raw width) x := by
    rw [hRaw]
    by_cases hx : x ∈ A <;> by_cases hy : x ∈ allowed J <;> simp [hx, hy]
  rw [hSplit]
  by_cases hz : raw width x = 0
  · by_cases hp : x ∈ allowed J <;> by_cases hq : x ∈ allowed N <;> simp [hp, hq, hz]
  · have he : x ∈ allowed J ↔ x ∈ allowed N :=
      mem_deletionRetainedFixedAllowed_iff_local b.side J center hClear (hSupport x hz)
    by_cases hp : x ∈ allowed J
    · rw [indicator_of_mem hp, indicator_of_mem (he.mp hp)]
    · rw [indicator_of_notMem hp, indicator_of_notMem (he.not.mp hp)]

set_option maxHeartbeats 1000000 in
/-- On a nonzero actual closed root section, replacing the exact terminal
cell probability by its normalized unary probability costs at most the
local exclusion volume times the unary height. -/
theorem subperiodTerminalActualCellProbability_sub_unary_le
    (q width : ℝ) (Q : Set Pos) (hClear₀ : 0 ≤ clearance) (hClear : clearance ≤ radius)
    (hSupport : ∀ x, raw width x ≠ 0 → torusDistance b.side first x ≤ 6 * radius)
    (hRaw : Integrable (raw width) volume)
    (hSection : 0 < ∫ x, (W q x).toReal)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ᵐ x ∂(volume : Measure Pos), unary width x ≤ M)
    {d : ℕ} (hCap : (subperiodTerminalNearbyRetained radius t p a width).card ≤ d)
    (hSmall : M * ((d : ℝ) * (4 * Real.pi * clearance ^ 3)) < 1) :
    |subperiodTerminalActualCellProbability v l hr radius regularity clearance anchorCap visitorCap
      baseline fill t p a q Q - ∫ x in Q, unary width x| ≤
        M * ((d : ℝ) * (4 * Real.pi * clearance ^ 3)) := by
  let N := subperiodTerminalNearbyRetained radius t p a width
  let A := allowed N
  let Z := ∫ x, raw width x
  have hA : MeasurableSet A := measurableSet_deletionRetainedFixedAllowed b.side N center clearance
  have hRaw₀ (x : Pos) : 0 ≤ raw width x := by
    unfold subperiodTerminalRetainedUnaryRaw deletionTerminalPairedSummand
    exact indicator_nonneg (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) x
  have hFactor := terminalAssignmentWeight_toReal_eq_nearby v l hr radius regularity clearance
    anchorCap visitorCap baseline fill t p a q width hClear hSupport
  simp only [hFactor, integral_const_mul] at hSection
  have hZpos : 0 < Z := by
    have hPos : 0 < ∫ x, A.indicator (raw width) x := pos_of_mul_pos_right hSection ENNReal.toReal_nonneg
    exact hPos.trans_le (integral_mono (hRaw.indicator hA) hRaw (indicator_le_self' (fun x _ ↦ hRaw₀ x)))
  have hUnaryInt : Integrable (unary width) volume := hRaw.div_const Z
  have hUnary₀ : ∀ᵐ x ∂(volume : Measure Pos), 0 ≤ unary width x :=
    Filter.Eventually.of_forall fun x ↦ div_nonneg (hRaw₀ x) hZpos.le
  have hNorm : (∫ x, unary width x) = 1 := by
    change (∫ x, raw width x / Z) = 1
    rw [integral_div, div_self hZpos.ne']
  have hScale (x : Pos) : (W q x).toReal = ((C q).toReal * Z) * A.indicator (unary width) x := by
    rw [hFactor x]
    change (C q).toReal * A.indicator (raw width) x = _
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, indicator_of_mem hx, mul_assoc]
      change _ = (C q).toReal * (Z * (raw width x / Z))
      rw [mul_comm Z, div_mul_cancel₀ _ hZpos.ne']
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero, mul_zero]
  have hC : ((C q).toReal * Z) ≠ 0 := mul_ne_zero (mul_ne_zero_iff.mp hSection.ne').1 hZpos.ne'
  have hEq (x : Pos) : deletionNormalizedDensity volume (fun z ↦ (W q z).toReal) x =
      deletionNormalizedDensity volume (A.indicator (unary width)) x := by
    simp only [deletionNormalizedDensity, hScale, integral_const_mul, mul_div_mul_left _ _ hC]
  have hVol₀ : 0 ≤ 4 * Real.pi * clearance ^ 3 := by positivity
  have hLocal : M * ((N.card : ℝ) * (4 * Real.pi * clearance ^ 3)) ≤
      M * ((d : ℝ) * (4 * Real.pi * clearance ^ 3)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCap) hVol₀) hM₀
  unfold subperiodTerminalActualCellProbability
  simp only [hEq]
  exact (deletionEndpointSiteMass_sub_le N (fun i ↦ deletionTorusExclusionBall b.side (center i) clearance) Q
    hUnaryInt hUnary₀ hNorm (fun i _ ↦ measurableSet_deletionTorusExclusionBall b.side (center i) clearance)
    (fun i _ ↦ volume_deletionTorusExclusionBall_le b.side (center i) hClear₀)
    hM₀ hM (hLocal.trans_lt hSmall)).trans hLocal

end
end BoseEinstein
