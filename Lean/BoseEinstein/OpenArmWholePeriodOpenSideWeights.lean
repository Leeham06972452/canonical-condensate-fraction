import BoseEinstein.OpenArmWholePeriodCanonicalArmFibre

/-! Separate all surviving incoming and outgoing weights before forgetting their assignments. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal BigOperators

open private openRootOneArmHeat_congr_nonroot openRootOneArmHeat_incoming openRootOneArmHeat_outgoing
  from BoseEinstein.OpenArmWholePeriodOpenRootFactorization
open private openRootFreezeRecordInteraction from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
variable [Fintype s.Exterior]

local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "F" => t.frozen
local notation "R" => RemainingArm F
local notation "tested" => fun x y ↦ s.openRootTestedArmKernel t.root v x y r reg clearance cap visitors F fill
local notation "heat" => s.openRootOneArmHeat t
local notation "ends" => s.openRootPhysicalFreezeEnds t.root

/-- The coefficient over the observed data, before taking either free
assignment sum. It contains precisely the frozen contribution and the
Bernoulli expansion coefficient, and no tested live arm mass. -/
def openRootRecordedPositiveCoefficient (q : ℝ) (z : Z) : ℝ≥0∞ :=
  if s.openRootFrozenHistoryValid t r reg clearance cap visitors fill z ∧ s.openRootBathSeparated t clearance z then
    (∏ j : FrozenArm F, heat 0 0 z j.val) * openRootFreezeRecordInteraction s t.root 0 v F fill z *
      ENNReal.ofReal (s.openRootSelectionWeight t.root v 0 0 r reg clearance cap visitors F fill z q t.selection)
  else 0

/-- The actual product of all individual heat and tested path masses on
one chronological side, including that root side's clearance. -/
def openRootSurvivingSideWeight (z : Z) (d : Fin 2) (ξ : Torus b.side) : ℝ≥0∞ :=
  if s.openRootEndpointClearance t clearance z ξ then
    ∏ j ∈ (Finset.univ : Finset R).filter (fun j ↦ j.val.2 = d),
      heat ξ ξ z j.val * (tested ξ ξ) j z univ
  else 0

variable (x y : Torus b.side)

omit [Fintype s.Exterior] in
private theorem openRootOneArmHeat_eq_ownSide (z : Z) (j : s.Active × Fin 2) :
    let ξ := if j.2 = 0 then y else x
    heat x y z j = heat ξ ξ z j := by
  intro ξ
  by_cases h : j.1 = t.root
  · rcases j with ⟨j, d⟩
    change j = t.root at h
    subst j
    fin_cases d
    · exact openRootOneArmHeat_incoming s t x y z
    · exact openRootOneArmHeat_outgoing s t x y z
  · exact (openRootOneArmHeat_congr_nonroot s t x y z j h).trans
      (openRootOneArmHeat_congr_nonroot s t ξ ξ z j h).symm

private theorem openRootTestedArmKernel_eq_ownSide (z : Z) (j : R) :
    let ξ := if j.val.2 = 0 then y else x
    (tested x y) j z = (tested ξ ξ) j z := by
  intro ξ
  apply s.openRootTestedArmKernel_congr t x y ξ ξ r reg clearance cap visitors fill v z j
  by_cases hj : j.val.1 = t.root
  · have hRoot (u w : Torus b.side) : ends u w z.1 j.val.1 j.val.2 = if j.val.2 = 0 then w else u := ite_eq_left hj
    rw [hRoot x y, hRoot ξ ξ, ite_self]
  · exact s.openRootPhysicalFreezeEnds_congr_nonroot t x y ξ ξ z j.val.1 hj j.val.2

set_option maxHeartbeats 1500000 in
/-- In one actual canonical stitch, the whole positive branch mass
factors into the recorded coefficient and both complete one-side products. -/
theorem openRootPositiveBranchWeight_eq_recorded_mul_sideWeights (q : ℝ) (z : Z) :
    s.openRootPositiveBranchWeight t v x y r reg clearance cap visitors fill q t.selection z =
      s.openRootRecordedPositiveCoefficient t v r reg clearance cap visitors fill q z *
        (s.openRootSurvivingSideWeight t v r reg clearance cap visitors fill z 0 y *
          s.openRootSurvivingSideWeight t v r reg clearance cap visitors fill z 1 x) := by
  let h₀ := s.openRootFrozenHistoryValid t r reg clearance cap visitors fill z ∧ s.openRootBathSeparated t clearance z
  let hx := s.openRootEndpointClearance t clearance z x
  let hy := s.openRootEndpointClearance t clearance z y
  let G := s.openRootPhysicalFreezeGeometry t.root x r reg clearance cap visitors fill
  let I := G.validRecords Finset.univ F (ends x y) fill
  have hI : z ∈ I ↔ h₀ ∧ hx ∧ hy := s.openRootValidRecords_iff t x y r reg clearance cap visitors fill z
  let mass (j : R) := heat x y z j.val * (tested x y) j z univ
  have hHeat : s.openRootStitchedHeat t.root x y z.1.1 =
      (∏ j : FrozenArm F, heat 0 0 z j.val) * ∏ j : R, heat x y z j.val := by
    unfold openRootStitchedHeat
    rw [← s.freezeArmIndex.prod_comp]
    change (∏ j : s.Active × Fin 2, heat x y z j) = _
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun j : s.Active × Fin 2 ↦ j.1 ∈ F) (heat x y z)]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ openRootOneArmHeat_congr_nonroot s t x y z j.val
      (fun h ↦ t.root_unfrozen (h ▸ j.property))
  have hSide (d : Fin 2) (ξ : Torus b.side) (hξ : ξ = if d = 0 then y else x) :
      (∏ j ∈ (Finset.univ : Finset R).filter (fun j ↦ j.val.2 = d), mass j) =
        ∏ j ∈ (Finset.univ : Finset R).filter (fun j ↦ j.val.2 = d), heat ξ ξ z j.val * (tested ξ ξ) j z univ := by
    apply Finset.prod_congr rfl
    intro j hj
    have hd := (Finset.mem_filter.mp hj).2
    have hPin : ξ = if j.val.2 = 0 then y else x := by rw [hd]; exact hξ
    rw [hPin]
    exact congrArg₂ (· * ·) (s.openRootOneArmHeat_eq_ownSide t x y z j.val)
      (congrArg (fun μ : Measure s.FreezeArm ↦ μ univ)
        (s.openRootTestedArmKernel_eq_ownSide t v r reg clearance cap visitors fill x y z j))
  have hSplit : (∏ j : R, mass j) =
      (∏ j ∈ (Finset.univ : Finset R).filter (fun j ↦ j.val.2 = 0), mass j) *
        ∏ j ∈ (Finset.univ : Finset R).filter (fun j ↦ j.val.2 = 1), mass j := by
    have hFin (j : R) : j.val.2 ≠ 0 ↔ j.val.2 = 1 :=
      (show ∀ i : Fin 2, i ≠ 0 ↔ i = 1 by decide) j.val.2
    rw [show (Finset.univ.filter (fun j : R ↦ j.val.2 = 1)) = Finset.univ.filter (fun j : R ↦ j.val.2 ≠ 0) by
          ext j; simp only [Finset.mem_filter, hFin], Finset.prod_filter_mul_prod_filter_not]
  unfold openRootPositiveBranchWeight openRootPositiveFrozenBase openRootRecordedPositiveCoefficient openRootSurvivingSideWeight
  change Set.indicator I _ z * _ * _ = (if h₀ then _ else 0) * ((if hy then _ else 0) * (if hx then _ else 0))
  by_cases h : z ∈ I
  · obtain ⟨h₀', hx', hy'⟩ := hI.mp h
    rw [indicator_of_mem h, ite_eq_left h₀', ite_eq_left hx', ite_eq_left hy', openRootFreezeRecordDensity, hHeat,
      s.openRootFreezeRecordInteraction_congr t x 0 fill v z,
      s.openRootSelectionWeight_congr_freeRoot t x y 0 0 r reg clearance cap visitors fill v z q]
    have hProduct : (∏ j : R, heat x y z j.val) * (∏ j : R, (tested x y) j z univ) = ∏ j : R, mass j :=
      Finset.prod_mul_distrib.symm
    rw [hSplit, hSide 0 y rfl, hSide 1 x rfl] at hProduct
    rw [show ((∏ j : FrozenArm F, heat 0 0 z j.val) * (∏ j : R, heat x y z j.val)) *
        openRootFreezeRecordInteraction s t.root 0 v F fill z * (∏ j : R, (tested x y) j z univ) =
        ((∏ j : FrozenArm F, heat 0 0 z j.val) * openRootFreezeRecordInteraction s t.root 0 v F fill z) *
          ((∏ j : R, heat x y z j.val) * ∏ j : R, (tested x y) j z univ) by ac_rfl, hProduct]
    ac_rfl
  · rw [indicator_of_notMem h, zero_mul, zero_mul]
    by_cases h₀' : h₀
    · by_cases hx' : hx
      · have hy' : ¬ hy := fun hy' ↦ h (hI.mpr ⟨h₀', hx', hy'⟩)
        simp only [ite_eq_right hy', zero_mul, mul_zero]
      · simp only [ite_eq_right hx', mul_zero]
    · simp only [ite_eq_right h₀', zero_mul]

end
end BoseEinstein.OpenArmWholePeriodStitch
