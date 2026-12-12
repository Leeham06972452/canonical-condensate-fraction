import BoseEinstein.WarmTransportClosedTerminalRootCount

/-! The physical canonical terminal mass pays precisely the auxiliary selection penalty. -/

namespace BoseEinstein

open Filter MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private warmTransportFreeRootTerminalMass from BoseEinstein.WarmTransportTerminalRawMass

noncomputable section

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
variable (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "P" => Equiv.Perm (Fin b.particles)
local notation "M" => (Fin b.particles → Bool)
local notation "norm" => wholePeriodCanonicalNormalization b v T
local notation "mark" => wholePeriodCanonicalMarkWeight b
local notation "stitch" => wholePeriodCanonicalStitch b T k
local notation "mass" => warmTransportFreeRootTerminalMass v r reg clearance cap visitors

private def warmTransportCanonicalStitchCandidateMass (home U : Set X) (a c : P) (m : M) : ℝ≥0∞ :=
  let s := stitch a c m
  if h : Nonempty s.Active then
    let fill := s.canonicalFreezeFill (Classical.choice h)
    ∑ F : (Finset.univ : Finset s.Active).powerset,
      s.warmTransportClosedCandidateTerminalMass F.val v r reg clearance cap visitors fill home U
  else 0

local notation "candidate" => warmTransportCanonicalStitchCandidateMass b T k v r reg clearance cap visitors

/-- The observed whole-period terminal counting mass before auxiliary
arm selection, with canonical normalization and Bernoulli intensity units. -/
def wholePeriodCanonicalCandidateTerminalMass (α : ℝ) (home U : Set X) : ℝ≥0∞ :=
  norm * ∑ a : P, ∑ c : P, ∑ m : M, mark α m * candidate home U a c m

set_option maxHeartbeats 1600000 in
private theorem warmTransportCanonicalStitchCandidateMass_le
    (home U : Set X) (hHome : MeasurableSet home) (hU : MeasurableSet U)
    (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ x : X, WholePeriodCanonicalSupportedMean b T k v r reg clearance cap visitors ε x x)
    (a c : P) (m : M) :
    let s := stitch a c m
    candidate home U a c m ≤ (∑ t : s.FreeRootTag, mass s t (s.canonicalFreezeFill t.root) q home U) +
      ENNReal.ofReal (6 * q) * candidate home U a c m := by
  intro s
  unfold warmTransportCanonicalStitchCandidateMass
  change (if h : Nonempty s.Active then _ else 0) ≤ _
  by_cases h : Nonempty s.Active
  · rw [dite_eq_left h]
    let fill := s.canonicalFreezeFill (Classical.choice h)
    rw [s.sum_warmTransportFreeRootTerminalMass_eq_retained v r reg clearance cap visitors fill q home U,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro F _
    have hClosed := wholePeriodCanonicalClosedSupportedMean_ae_of_diagonal b T k v r reg clearance
      cap visitors hMean a c m F.val fill
    exact s.warmTransportClosedCandidateTerminalMass_le_retained_add_error F.val v r reg clearance cap visitors fill
      home U hHome hU hRange hr hε hq hq₁ hScale hSmall hClosed
  · rw [dite_eq_right h]
    exact bot_le

set_option maxHeartbeats 2600000 in
/-- In the exact canonical deletion law, the loss of observed terminal marks
to auxiliary selection is at most `6 * q` times their candidate intensity. -/
theorem wholePeriodCanonicalCandidateTerminalMass_le_deletion_add_selectionError
    (α : ℝ) (home U : Set X) (hHome : MeasurableSet home) (hU : MeasurableSet U)
    (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ x : X, WholePeriodCanonicalSupportedMean b T k v r reg clearance cap visitors ε x x) :
    wholePeriodCanonicalCandidateTerminalMass b T k v r reg clearance cap visitors α home U ≤
      wholePeriodCanonicalTerminalDeletion b T k v r reg clearance cap visitors α q home U univ +
        ENNReal.ofReal (6 * q) * wholePeriodCanonicalCandidateTerminalMass b T k v r reg clearance cap visitors α home U := by
  let retained (a c : P) (m : M) :=
    ∑ t : (stitch a c m).FreeRootTag, mass (stitch a c m) t ((stitch a c m).canonicalFreezeFill t.root) q home U
  let δ := ENNReal.ofReal (6 * q)
  have hRaw : wholePeriodCanonicalTerminalDeletion b T k v r reg clearance cap visitors α q home U univ =
      norm * (∑ a : P, ∑ c : P, ∑ m : M, mark α m * retained a c m) := by
    rw [wholePeriodCanonicalTerminalDeletion_univ_eq_sum_rawTerminalMass]
    congr 1
    simp only [WholePeriodCanonicalRawBranch, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum]
    rfl
  have hBound (a c : P) (m : M) : mark α m * candidate home U a c m ≤
      mark α m * retained a c m + δ * (mark α m * candidate home U a c m) := by
    have h := warmTransportCanonicalStitchCandidateMass_le b T k v r reg clearance cap visitors home U hHome hU
      hRange hr hε hq hq₁ hScale hSmall hMean a c m
    calc
      _ ≤ mark α m * (retained a c m + δ * candidate home U a c m) := mul_le_mul' le_rfl h
      _ = _ := by rw [mul_add, mul_left_comm (mark α m) δ]
  rw [wholePeriodCanonicalCandidateTerminalMass, hRaw]
  calc
    _ ≤ norm * ∑ a : P, ∑ c : P, ∑ m : M,
      (mark α m * retained a c m + δ * (mark α m * candidate home U a c m)) := by
        exact mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c _ ↦
          Finset.sum_le_sum fun m _ ↦ hBound a c m)
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
      rw [mul_left_comm norm δ]

end
end BoseEinstein
