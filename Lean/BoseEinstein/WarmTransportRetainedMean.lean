import BoseEinstein.WarmTransportCandidateLongUpper

/-! Expected retained terminals in the actual positive closed law. -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private warmTransportCanonicalStitchCandidateMass from BoseEinstein.WarmTransportTerminalMassSelectionPenalty
open private warmTransportFreeRootTerminalMass from BoseEinstein.WarmTransportTerminalRawMass

noncomputable section

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
variable (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "P" => Equiv.Perm (Fin b.particles)
local notation "M" => Fin b.particles → Bool
local notation "norm" => wholePeriodCanonicalNormalization b v T
local notation "mark" => wholePeriodCanonicalMarkWeight b
local notation "stitch" => wholePeriodCanonicalStitch b T k
local notation "candidate" => warmTransportCanonicalStitchCandidateMass b T k v r reg clearance cap visitors
local notation "mass" => warmTransportFreeRootTerminalMass v r reg clearance cap visitors
local notation "deletion" => wholePeriodCanonicalTerminalDeletion b T k v r reg clearance cap visitors
local notation "candidateMass" => wholePeriodCanonicalCandidateTerminalMass b T k v r reg clearance cap visitors

set_option maxHeartbeats 2000000 in
/-- Auxiliary selection can only reduce the exact terminal counting mass. -/
theorem wholePeriodCanonicalTerminalDeletion_le_candidateTerminalMass
    (α : ℝ) (home U : Set X) (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ x : X, WholePeriodCanonicalSupportedMean b T k v r reg clearance cap visitors ε x x) :
    deletion α q home U univ ≤ candidateMass α home U := by
  let retained (a c : P) (m : M) :=
    ∑ t : (stitch a c m).FreeRootTag, mass (stitch a c m) t ((stitch a c m).canonicalFreezeFill t.root) q home U
  have hRaw : deletion α q home U univ = norm * (∑ a : P, ∑ c : P, ∑ m : M, mark α m * retained a c m) := by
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
  have hEach (a c : P) (m : M) : retained a c m ≤ candidate home U a c m := by
    let s := stitch a c m
    unfold warmTransportCanonicalStitchCandidateMass
    change _ ≤ (if h : Nonempty s.Active then _ else 0)
    by_cases h : Nonempty s.Active
    · rw [dite_eq_left h]
      let fill := s.canonicalFreezeFill (Classical.choice h)
      unfold retained
      rw [s.sum_warmTransportFreeRootTerminalMass_eq_retained v r reg clearance cap visitors fill q home U]
      apply Finset.sum_le_sum
      intro F _
      have hClosed := wholePeriodCanonicalClosedSupportedMean_ae_of_diagonal b T k v r reg clearance
        cap visitors hMean a c m F.val fill
      have hLoss := s.warmTransportClosedRetainedTerminalMass_add_loss F.val v r reg clearance cap visitors
        fill home U hRange hr hε hq hq₁ hScale hSmall hClosed
      exact le_self_add.trans_eq hLoss
    · rw [dite_eq_right h]
      let _ : IsEmpty s.FreeRootTag := ⟨fun t ↦ h ⟨t.root⟩⟩
      change (∑ t : s.FreeRootTag, _) ≤ 0
      simp
  rw [hRaw, wholePeriodCanonicalCandidateTerminalMass]
  exact mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c _ ↦
    Finset.sum_le_sum fun m _ ↦ mul_le_mul' le_rfl (hEach a c m))

set_option maxHeartbeats 1500000 in
/-- The exact retained mean inherits both bounds on the candidate mean and
pays at most six times the selection probability times that candidate intensity. -/
theorem abs_wholePeriodCanonicalTerminalDeletion_div_volume_sub_le
    (hZ : 0 < interactionPartitionFunction b v T)
    {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (home U : Set X) (hHome : MeasurableSet home) (hU : MeasurableSet U)
    (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ x : X, WholePeriodCanonicalSupportedMean b T k v r reg clearance cap visitors ε x x)
    (target lowError upperError : ℝ) :
    let V := (volume : Measure X).real U
    0 < V →
    target - lowError ≤ (candidateMass α home U).toReal / V →
    (candidateMass α home U).toReal / V ≤ target + upperError →
    |(deletion α q home U univ).toReal / V - target| ≤
      max upperError (lowError + (6 * q) * (target + upperError)) := by
  intro V hV hLower hUpper
  let A := candidateMass α home U
  let D := deletion α q home U univ
  have hAFin : A ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (wholePeriodCanonicalCandidateTerminalMass_le_density_mul_volume b T k v r reg clearance cap visitors
      hZ hα hα₁ home U hHome hU)
  have hOrd : D ≤ A := wholePeriodCanonicalTerminalDeletion_le_candidateTerminalMass
    b T k v r reg clearance cap visitors α home U hRange hr hε hq hq₁ hScale hSmall hMean
  have hDFin := ne_top_of_le_ne_top hAFin hOrd
  have hUpper' : D.toReal / V ≤ A.toReal / V :=
    div_le_div_of_nonneg_right (ENNReal.toReal_mono hAFin hOrd) hV.le
  have hDrop : A ≤ D + ENNReal.ofReal (6 * q) * A :=
    wholePeriodCanonicalCandidateTerminalMass_le_deletion_add_selectionError
      b T k v r reg clearance cap visitors α home U hHome hU hRange hr hε hq hq₁ hScale hSmall hMean
  have hs : ENNReal.ofReal (6 * q) * A ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAFin
  have hDropReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hDFin, hs⟩) hDrop
  have hq₀ : 0 ≤ 6 * q := by positivity
  rw [ENNReal.toReal_add hDFin hs, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq₀] at hDropReal
  have hDropDensity := div_le_div_of_nonneg_right hDropReal hV.le
  rw [add_div, mul_div_assoc] at hDropDensity
  have hBound := mul_le_mul_of_nonneg_left hUpper hq₀
  change target - lowError ≤ A.toReal / V at hLower
  change |D.toReal / V - target| ≤ _
  apply abs_le.mpr
  constructor
  · have hMax : lowError + 6 * q * (target + upperError) ≤
        max upperError (lowError + 6 * q * (target + upperError)) := le_max_right _ _
    linarith only [hLower, hDropDensity, hBound, hMax]
  · have hMax : upperError ≤ max upperError (lowError + 6 * q * (target + upperError)) := le_max_left _ _
    linarith only [hUpper', hUpper, hMax]

end
end BoseEinstein
