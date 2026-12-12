import BoseEinstein.CanonicalWholePeriodTerminalRectangle
import BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss
import BoseEinstein.OpenArmEndpointSelectionBounds

/-! Finite-volume bounds for the actual warm terminal profiles. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical BigOperators

open private exists_freeTorusHeatKernel_fixedSide_bound from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss
open private openRootFreezeRecordInteraction from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw
open private openRootTrialArm openRootTestedArmWeight openRootTestedArmWeight_le_one
  measurable_openRootTestedArmWeight from BoseEinstein.OpenArmWholePeriodOpenPositiveExpansion

noncomputable section

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
variable [Fintype s.Exterior]

local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "R" => RemainingArm t.frozen
local notation "E" => s.MutualEdge t.frozen

set_option maxHeartbeats 800000 in
private theorem warm_openRootSelectionWeight_bound (x y : Torus b.side) (z : Z)
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    |s.openRootSelectionWeight t.root v x y r reg clearance cap visitors t.frozen fill z q t.selection| ≤
      (2 : ℝ) ^ Fintype.card E * (q ^ Fintype.card R)⁻¹ := by
  let ν := s.openRootNormalizedProductKernel t.root v x y r reg clearance cap visitors t.frozen fill z
  let m : OpenArmEndpointModel Unit Unit R E (fun _ ↦ s.FreezeArm) := {
    pair := fun _ ↦ ()
    ends := Sym2.toFinset
    edges := s.openRootObservedCutoff t.root x r cap t.frozen z
    deficit := s.freezeMutualDeficit t.frozen v
    measurable_deficit := s.measurable_freezeMutualDeficit t.frozen v
    sample := Kernel.const _ ν
    markov := inferInstance
    independent := fun _ ↦ s.iIndepFun_openRootNormalizedProductKernel t.root v x y r reg clearance cap
      visitors t.frozen fill z
    endpoint_marginal := fun _ _ _ _ ↦ rfl
    deficit_nonneg := fun e a ↦ (s.freezeMutualDeficit_mem_Icc t.frozen v e a).1
    deficit_le_one := fun e a ↦ (s.freezeMutualDeficit_mem_Icc t.frozen v e a).2 }
  exact m.abs_selectionWeight_le hq hq₁ t.selection (fun _ ↦ ())

set_option maxHeartbeats 650000 in
private theorem warm_openRootPositiveFrozenBase_le_heat (x y : Torus b.side) (z : Z) :
    s.openRootPositiveFrozenBase t v x y r reg clearance cap visitors fill z ≤
      s.openRootStitchedHeat t.root x y z.1.1 := by
  have hMass (j : R) :
      s.openRootTestedArmKernel t.root v x y r reg clearance cap visitors t.frozen fill j z univ ≤ 1 := by
    rw [openRootTestedArmKernel, Kernel.withDensity_apply _
      (by simpa only [Function.uncurry_curry] using
        measurable_openRootTestedArmWeight s t.root v x y r reg clearance cap visitors t.frozen fill j),
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc
      _ ≤ ∫⁻ _ : s.FreezeArm, (1 : ℝ≥0∞) ∂openRootTrialArm s t.root x y t.frozen j z :=
        lintegral_mono fun a ↦ openRootTestedArmWeight_le_one s t.root v x y r reg clearance cap visitors
          t.frozen fill j (z, a)
      _ = 1 := by simp
  have hProd : (∏ j : R,
      s.openRootTestedArmKernel t.root v x y r reg clearance cap visitors t.frozen fill j z univ) ≤ 1 := by
    simpa only [Finset.prod_const_one] using
      Finset.prod_le_prod (g := fun _ : R ↦ (1 : ℝ≥0∞)) (fun j _ ↦ hMass j)
  have hInteraction : openRootFreezeRecordInteraction s t.root x v t.frozen fill z ≤ 1 := by
    unfold openRootFreezeRecordInteraction freezeHalfFactor
    exact mul_le_one' ((s.physicalFreezeHalfPieces t.frozen true).factor_le_one subperiodArmInterval v
      s.halfTime.val (.inl ()) _ (fun _ ↦ fill)) ((s.physicalFreezeHalfPieces t.frozen false).factor_le_one
      subperiodArmInterval v s.halfTime.val (.inl ()) _ (fun _ ↦ fill))
  unfold openRootPositiveFrozenBase
  refine (mul_le_mul' (indicator_le_self' (fun _ _ ↦ bot_le) _) hProd).trans ?_
  rw [mul_one, openRootFreezeRecordDensity]
  exact (mul_le_mul' le_rfl hInteraction).trans_eq (mul_one _)

omit [Fintype s.Exterior] in
private theorem warm_openRootStitchedHeat_bound :
    ∃ H : ℝ≥0∞, H ≠ ∞ ∧ ∀ (x y : Torus b.side) (z : s.OpenRootExposedArray t.root),
      s.openRootStitchedHeat t.root x y z ≤ H := by
  obtain ⟨C, hC, hBound⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side s.armDuration.property
  refine ⟨∏ _ : s.Arm, C, ENNReal.prod_ne_top (fun _ _ ↦ hC), ?_⟩
  intro x y z
  unfold openRootStitchedHeat
  apply Finset.prod_le_prod
  intro a _
  rw [bridgeEndpointKernel_const_one_eq_prod]
  simpa using (hBound ((s.openRootArmPins t.root x y z a).1 0)
    ((s.openRootArmPins t.root x y z a).2 0))

/-- One crossed assignment has a finite bound independent of positions. -/
theorem exists_warm_openRootPositiveBranchWeight_bound {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (x y : Torus b.side) (z : Z),
      s.openRootPositiveBranchWeight t v x y r reg clearance cap visitors fill q t.selection z ≤ C := by
  obtain ⟨H, hH, hHeat⟩ := warm_openRootStitchedHeat_bound s t
  refine ⟨H * ENNReal.ofReal ((2 : ℝ) ^ Fintype.card E * (q ^ Fintype.card R)⁻¹),
    ENNReal.mul_ne_top hH ENNReal.ofReal_ne_top, ?_⟩
  intro x y z
  unfold openRootPositiveBranchWeight
  exact mul_le_mul' ((warm_openRootPositiveFrozenBase_le_heat s t v r reg clearance cap visitors fill x y z).trans
    (hHeat x y z.1.1)) (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
    (warm_openRootSelectionWeight_bound s t v r reg clearance cap visitors fill x y z hq hq₁)))

end OpenArmWholePeriodStitch

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "Tag" => WholePeriodCanonicalRecordTag b T k
local notation "Rem" => WholePeriodCanonicalRemainder b T k
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k
local notation "profile" => wholePeriodCanonicalTerminalProfile b T k v r reg clearance cap visitors
local notation "grouped" => wholePeriodCanonicalRemainderDensity b T k v r reg clearance cap visitors

set_option maxHeartbeats 1400000 in
/-- The retained warm profile is uniformly finite at fixed volume and cut. -/
theorem exists_wholePeriodCanonicalTerminalProfile_bound {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (home : Set (Torus b.side)) (x : Torus b.side) (z : Rem), profile q home x z ≤ C := by
  classical
  let W (i : Tag) (a : (rep i).Left) (c : (rep i).Right) :=
    let p := rep i
    let s := p.stitch
    let t := p.tag
    s.canonicalFibreOpenPositiveWeight p.recorded t (s.active_of_not_mem_recordedNames t)
      (s.mem_recordedNames_of_frozen t) (s.mem_recordedNames_of_selected t) a c v r reg clearance cap
      visitors (s.canonicalFreezeFill t.root) q
  have hW (i : Tag) (a : (rep i).Left) (c : (rep i).Right) :
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x y (z : WholePeriodCanonicalRemainderFibre b T k i), W i a c x y z ≤ C := by
    let p := rep i
    obtain ⟨C, hC, hBound⟩ := (p.crossedStitch a c).exists_warm_openRootPositiveBranchWeight_bound
      (p.crossedTag a c) v r reg clearance cap visitors (p.stitch.canonicalFreezeFill p.tag.root) hq hq₁
    exact ⟨C, hC, fun x y z ↦ hBound x y _⟩
  choose B hB hBound using hW
  let bound (i : Tag) : ℝ≥0∞ := ∑ a, ∑ c, B i a c
  let C : ℝ≥0∞ := ∑ i, bound i
  have hC : C ≠ ∞ := ENNReal.sum_ne_top.mpr fun i _ ↦ ENNReal.sum_ne_top.mpr fun a _ ↦
    ENNReal.sum_ne_top.mpr fun c _ ↦ hB i a c
  refine ⟨C, hC, fun home x z ↦ (wholePeriodCanonicalTerminalProfile_le b T k v r reg clearance cap visitors q home x z).trans ?_⟩
  calc
    grouped q x x z = ∑ a, ∑ c, W z.1 a c x x z.2 := rfl
    _ ≤ bound z.1 := Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c _ ↦ hBound z.1 a c x x z.2
    _ ≤ C := Finset.single_le_sum (f := bound) (fun _ _ ↦ bot_le) (Finset.mem_univ z.1)

theorem wholePeriodCanonicalTerminalProfile_ne_top {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (home : Set (Torus b.side)) (x : Torus b.side) (z : Rem) : profile q home x z ≠ ∞ := by
  obtain ⟨C, hC, hBound⟩ := exists_wholePeriodCanonicalTerminalProfile_bound b T k v r reg clearance cap visitors hq hq₁
  exact ne_top_of_le_ne_top hC (hBound home x z)

end
end BoseEinstein
