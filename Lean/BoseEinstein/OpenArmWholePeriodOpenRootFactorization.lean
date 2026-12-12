import BoseEinstein.OpenArmWholePeriodOpenRootValidity

/-! Exact fixed-stitch endpoint factors after positive whole-period selection. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal BigOperators

open private rootSurvivorIndex from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates
open private openRootFreezeRecordInteraction from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw

noncomputable section

set_option maxHeartbeats 1200000

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable (x y : Torus b.side)
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
variable [Fintype s.Exterior]

local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "F" => t.frozen
local notation "R" => RemainingArm F
local notation "tested" => fun ξ η ↦ s.openRootTestedArmKernel t.root v ξ η r reg clearance cap visitors F fill
local notation "ends" => s.openRootPhysicalFreezeEnds t.root
local notation "rootArm" => fun d : Fin 2 ↦ (Subtype.mk (t.root, d) t.root_unfrozen : R)

omit [Fintype s.Exterior] in
/-- The heat carried by one actual chronological arm, with its split pin. -/
def openRootOneArmHeat (x y : Torus b.side) (z : Z) (j : s.Active × Fin 2) : ℝ≥0∞ :=
  bridgeEndpointKernel ⟨1, b.side⟩ s.armDuration.val (fun _ ↦ 1)
    (s.openRootArmPins t.root x y z.1.1 (s.freezeArmIndex j))

local notation "heat" => s.openRootOneArmHeat t

omit [Fintype s.Exterior] in
private theorem openRootOneArmHeat_congr_nonroot (z : Z) (j : s.Active × Fin 2) (hj : j.1 ≠ t.root) :
    heat x y z j = heat 0 0 z j := by
  let a := s.freezeArmIndex j
  let w := if a.2 then y else x
  let p := (s.splitRootExposed t.root).symm (w, z.1.1)
  let p' := (s.splitRootExposed t.root).symm (0, z.1.1)
  have ha : a.1 ≠ t.root := hj
  have hPins : s.freezePins a p = s.freezePins a p' := by
    rw [s.freezePins_insertRootExposed, s.freezePins_insertRootExposed, dite_eq_right ha, dite_eq_right ha]
  have hEndpoints : s.armEndpoints p a = s.armEndpoints p' a := by
    unfold freezePins at hPins
    by_cases hb : a.2 = true
    · simpa only [ite_eq_left hb] using hPins
    · simp only [ite_eq_right hb] at hPins
      exact Prod.swap_injective hPins
  unfold openRootOneArmHeat openRootArmPins
  simp only [ite_self]
  exact congrArg (bridgeEndpointKernel ⟨1, b.side⟩ s.armDuration.val (fun _ ↦ 1)) hEndpoints

omit [Fintype s.Exterior] in
private theorem openRootOneArmHeat_incoming (z : Z) : heat x y z (t.root, 0) = heat y y z (t.root, 0) := by
  have hb : (s.freezeArmIndex (t.root, 0)).2 = true := rfl
  simp only [openRootOneArmHeat, openRootArmPins, hb, ite_true]

omit [Fintype s.Exterior] in
private theorem openRootOneArmHeat_outgoing (z : Z) : heat x y z (t.root, 1) = heat x x z (t.root, 1) := by
  have hb : (s.freezeArmIndex (t.root, 1)).2 = false := rfl
  simp only [openRootOneArmHeat, openRootArmPins, hb, Bool.false_eq_true, ite_false, ite_self]

/-- The heat of all arms attached to bath marks. -/
def openRootBathHeat (z : Z) : ℝ≥0∞ :=
  ∏ i ∈ Finset.univ.erase t.root, ∏ d : Fin 2, heat 0 0 z (i, d)

omit [Fintype s.Exterior] in
theorem openRootStitchedHeat_eq_bath_mul_root (z : Z) :
    s.openRootStitchedHeat t.root x y z.1.1 =
      s.openRootBathHeat t z * (heat y y z (t.root, 0) * heat x x z (t.root, 1)) := by
  unfold openRootStitchedHeat
  rw [← s.freezeArmIndex.prod_comp]
  change (∏ j : s.Active × Fin 2, heat x y z j) = _
  rw [Fintype.prod_prod_type, ← Finset.prod_erase_mul _ _ (Finset.mem_univ t.root), Fin.prod_univ_two,
    s.openRootOneArmHeat_incoming t x y z, s.openRootOneArmHeat_outgoing t x y z]
  congr 1
  exact Finset.prod_congr rfl (fun i hi ↦ Finset.prod_congr rfl fun d _ ↦
    s.openRootOneArmHeat_congr_nonroot t x y z (i, d) (Finset.ne_of_mem_erase hi))

/-- The product of tested survivor masses away from the root, including
their actual unary interaction. -/
def openRootBathTestedMass (z : Z) : ℝ≥0∞ :=
  ∏ j : s.RootRemovedSurvivor F t.root, (tested 0 0) j.val z univ

theorem prod_openRootTestedMass_eq_bath_mul_root (z : Z) :
    (∏ j : R, (tested x y) j z univ) =
      s.openRootBathTestedMass t v r reg clearance cap visitors fill z *
        ((tested y y) (rootArm 0) z univ * (tested x x) (rootArm 1) z univ) := by
  let h (j : R) := (tested x y) j z univ
  have hBath : (∏ j : s.RootRemovedSurvivor F t.root, h j.val) =
      s.openRootBathTestedMass t v r reg clearance cap visitors fill z := by
    apply Finset.prod_congr rfl
    intro j _
    exact congrArg (fun μ : Measure s.FreezeArm ↦ μ univ)
      (s.openRootTestedArmKernel_congr t x y 0 0 r reg clearance cap visitors fill v z j.val
        (s.openRootPhysicalFreezeEnds_congr_nonroot t x y 0 0 z _ j.property _))
  have hIn : h (rootArm 0) = (tested y y) (rootArm 0) z univ :=
    congrArg (fun μ : Measure s.FreezeArm ↦ μ univ)
      (s.openRootTestedArmKernel_congr t x y y y r reg clearance cap visitors fill v z (rootArm 0) (by
        change (if t.root = t.root then (if (0 : Fin 2) = 0 then y else x) else _) = _
        simp [openRootPhysicalFreezeEnds]))
  have hOut : h (rootArm 1) = (tested x x) (rootArm 1) z univ :=
    congrArg (fun μ : Measure s.FreezeArm ↦ μ univ)
      (s.openRootTestedArmKernel_congr t x y x x r reg clearance cap visitors fill v z (rootArm 1) (by
        change (if t.root = t.root then (if (1 : Fin 2) = 0 then y else x) else _) = _
        simp [openRootPhysicalFreezeEnds]))
  change (∏ j, h j) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun j : R ↦ j.val.1 ≠ t.root) h, hBath]
  congr 1
  rw [← (rootSurvivorIndex s F t.root t.root_unfrozen).prod_comp (fun j ↦ h j.val), Fin.prod_univ_two]
  exact congrArg₂ (· * ·) hIn hOut

/-- The root's one-side tested heat contribution, together with the
physical phase-zero clearance at its proposed pin. -/
def openRootEndpointFactor (z : Z) (d : Fin 2) (ξ : Torus b.side) : ℝ≥0∞ :=
  if s.openRootEndpointClearance t clearance z ξ then
    heat ξ ξ z (t.root, d) * (tested ξ ξ) (rootArm d) z univ else 0

/-- The common coefficient, with the free root's marks and bridges
already integrated out of the individual arm weights. -/
def openRootCommonPositiveWeight (q : ℝ) (z : Z) : ℝ≥0∞ :=
  if s.openRootFrozenHistoryValid t r reg clearance cap visitors fill z ∧ s.openRootBathSeparated t clearance z then
    s.openRootBathHeat t z * openRootFreezeRecordInteraction s t.root 0 v F fill z *
      s.openRootBathTestedMass t v r reg clearance cap visitors fill z *
      ENNReal.ofReal (s.openRootSelectionWeight t.root v 0 0 r reg clearance cap visitors F fill z q t.selection)
  else 0

set_option maxHeartbeats 1400000 in
/-- The exact positive weight in a fixed whole-period data fibre is the
common coefficient times independently pinned incoming and outgoing factors. -/
theorem openRootPositiveBranchWeight_eq_common_mul_endpointFactors (q : ℝ) (z : Z) :
    s.openRootPositiveBranchWeight t v x y r reg clearance cap visitors fill q t.selection z =
      s.openRootCommonPositiveWeight t v r reg clearance cap visitors fill q z *
        (s.openRootEndpointFactor t v r reg clearance cap visitors fill z 0 y *
          s.openRootEndpointFactor t v r reg clearance cap visitors fill z 1 x) := by
  let h₀ := s.openRootFrozenHistoryValid t r reg clearance cap visitors fill z ∧ s.openRootBathSeparated t clearance z
  let hx := s.openRootEndpointClearance t clearance z x
  let hy := s.openRootEndpointClearance t clearance z y
  let G := s.openRootPhysicalFreezeGeometry t.root x r reg clearance cap visitors fill
  let V := G.validRecords Finset.univ F (ends x y) fill
  have hV : z ∈ V ↔ h₀ ∧ hx ∧ hy := s.openRootValidRecords_iff t x y r reg clearance cap visitors fill z
  unfold openRootPositiveBranchWeight openRootPositiveFrozenBase openRootCommonPositiveWeight openRootEndpointFactor
  change Set.indicator V (s.openRootFreezeRecordDensity t.root v x y F fill) z * _ * _ =
    (if h₀ then _ else 0) * ((if hy then _ else 0) * (if hx then _ else 0))
  by_cases h : z ∈ V
  · obtain ⟨h₀', hx', hy'⟩ := hV.mp h
    rw [indicator_of_mem h, ite_eq_left h₀', ite_eq_left hx', ite_eq_left hy', openRootFreezeRecordDensity,
      s.openRootStitchedHeat_eq_bath_mul_root t x y z,
      s.prod_openRootTestedMass_eq_bath_mul_root t x y v r reg clearance cap visitors fill z,
      s.openRootFreezeRecordInteraction_congr t x 0 fill v z,
      s.openRootSelectionWeight_congr_freeRoot t x y 0 0 r reg clearance cap visitors fill v z q]
    ac_rfl
  · rw [indicator_of_notMem h, zero_mul, zero_mul]
    by_cases h₀' : h₀
    · by_cases hx' : hx
      · have hy' : ¬ hy := fun hy' ↦ h (hV.mpr ⟨h₀', hx', hy'⟩)
        simp only [ite_eq_right hy', zero_mul, mul_zero]
      · simp only [ite_eq_right hx', mul_zero]
    · simp only [ite_eq_right h₀', zero_mul]

end
end BoseEinstein.OpenArmWholePeriodStitch
