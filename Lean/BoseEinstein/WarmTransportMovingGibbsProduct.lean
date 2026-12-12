import BoseEinstein.WarmTransportMovingGibbs
import BoseEinstein.WarmTransportGraphEditClearance
import BoseEinstein.DeletionTransportOrderedRouteSection
import BoseEinstein.DeletionTransportNormalizeExterior

/-! The normalized moving section has the exact physical pair-exclusion Gibbs weight. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private openRootFreezeRecordInteraction from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable (G : Finset s.Active) (hFrozen : Disjoint G t.frozen)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "J" => (s.Active × Fin 2)
local notation "R" => RemainingArm F

private def warmMovingHeatIndex : G × Fin 2 ≃ {j : J // j.1 ∈ G} where
  toFun i := ⟨(i.1.val, i.2), i.1.property⟩
  invFun j := (⟨j.val.1, j.property⟩, j.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def warmMovingTestIndex : G × Fin 2 ≃ {j : R // j.val.1 ∈ G} where
  toFun i := ⟨⟨(i.1.val, i.2), fun h ↦ Finset.disjoint_left.mp hFrozen i.1.property h⟩, i.1.property⟩
  invFun j := (⟨j.val.val.1, j.property⟩, j.val.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype s.Exterior] (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "tested" => fun ξ ↦ s.openRootTestedArmKernel t.root v ξ ξ r reg clearance cap visitors F fill
local notation "heat" => s.openRootOneArmHeat t

/-- A moving mark carries just its two tested heat factors, with the
phase-zero exclusions from fixed positions folded into its unary. -/
def warmTransportMovingUnary (ξ : X) (z : Z) (i : G) (u : X) : ℝ≥0∞ :=
  let p := s.warmTransportEditRemainder t G (fun _ ↦ u) z
  if ∀ j ∉ G, clearance < torusDistance b.side u (s.warmTransportDiagonalPosition t ξ z j) then
    (∏ d : Fin 2, heat ξ ξ p (i.val, d)) *
    ∏ d : Fin 2, tested ξ (⟨(i.val, d), fun h ↦ Finset.disjoint_left.mp hFrozen i.property h⟩ : R) p univ
  else 0

/-- The part of the positive branch fixed by the recorded exterior. -/
def warmTransportMovingFixedCoefficient (ξ : X) (z : Z) (q : ℝ) : ℝ≥0∞ :=
  if s.openRootFrozenHistoryValid t r reg clearance cap visitors fill z ∧
      (∀ i ∉ G, i ∉ F → ∀ j ∉ G, j ≠ i → clearance < torusDistance b.side
        (s.warmTransportDiagonalPosition t ξ z i) (s.warmTransportDiagonalPosition t ξ z j)) then
    (openRootFreezeRecordInteraction s t.root ξ v F fill z *
      ENNReal.ofReal (s.openRootSelectionWeight t.root v ξ ξ r reg clearance cap visitors F fill z q t.selection)) *
    ((∏ j : {j : J // j.1 ∉ G}, heat ξ ξ z j.val) * ∏ j : {j : R // j.val.1 ∉ G}, tested ξ j.val z univ)
  else 0

set_option maxHeartbeats 1500000 in
/-- The actual edited branch is a fixed coefficient times the product of
the one-position factors and the mutual hard exclusions. -/
theorem openRootPositiveBranchWeight_eq_movingGibbsProduct
    (hRoot : t.root ∉ G) (hSelected : ∀ j : R, t.selection j = true → j.val.1 ∉ G)
    (ξ : X) (z : Z) (q : ℝ) (x : G → X) :
    s.openRootPositiveBranchWeight t v ξ ξ r reg clearance cap visitors fill q t.selection
      (s.warmTransportEditRemainder t G x z) =
      if ∀ i j : G, i ≠ j → clearance < torusDistance b.side (x i) (x j) then
        s.warmTransportMovingFixedCoefficient t G v r reg clearance cap visitors fill ξ z q *
          ∏ i : G, s.warmTransportMovingUnary t G hFrozen v r reg clearance cap visitors fill ξ z i (x i)
      else 0 := by
  let H := s.openRootFrozenHistoryValid t r reg clearance cap visitors fill z
  let P := ∀ i j : G, i ≠ j → clearance < torusDistance b.side (x i) (x j)
  let A := ∀ i ∉ G, i ∉ F → ∀ j ∉ G, j ≠ i → clearance < torusDistance b.side
    (s.warmTransportDiagonalPosition t ξ z i) (s.warmTransportDiagonalPosition t ξ z j)
  let S (i : G) := ∀ j ∉ G, clearance < torusDistance b.side (x i) (s.warmTransportDiagonalPosition t ξ z j)
  let U (i : G) (d : Fin 2) := heat ξ ξ (s.warmTransportEditRemainder t G (fun _ ↦ x i) z) (i.val, d)
  let V (i : G) (d : Fin 2) := tested ξ (⟨(i.val, d), fun h ↦ Finset.disjoint_left.mp hFrozen i.property h⟩ : R)
    (s.warmTransportEditRemainder t G (fun _ ↦ x i) z) univ
  let u (j : J) := s.warmTransportEditedOneArmHeat t G x ξ z j
  let w (j : R) := s.warmTransportEditedTestedMass t G x v r reg clearance cap visitors fill ξ z j
  have hU : (∏ i : J, u i) = ((∏ i : G, ∏ d : Fin 2, U i d) * ∏ j : {j : J // j.1 ∉ G}, heat ξ ξ z j.val) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun j : J ↦ j.1 ∈ G) u]
    congr 1
    · calc
        _ = ∏ i : G × Fin 2, u ((warmMovingHeatIndex s G i).val) :=
          ((warmMovingHeatIndex s G).prod_comp (fun j ↦ u j.val)).symm
        _ = _ := by
          rw [Fintype.prod_prod_type]
          exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun d _ ↦
            dite_eq_left i.property
    · exact Finset.prod_congr rfl fun j _ ↦ dite_eq_right j.property
  have hV : (∏ i : R, w i) = ((∏ i : G, ∏ d : Fin 2, V i d) * ∏ j : {j : R // j.val.1 ∉ G}, tested ξ j.val z univ) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun j : R ↦ j.val.1 ∈ G) w]
    congr 1
    · calc
        _ = ∏ i : G × Fin 2, w ((warmMovingTestIndex s t G hFrozen i).val) :=
          ((warmMovingTestIndex s t G hFrozen).prod_comp (fun j ↦ w j.val)).symm
        _ = _ := by
          rw [Fintype.prod_prod_type]
          exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun d _ ↦ dite_eq_left i.property
    · exact Finset.prod_congr rfl fun j _ ↦ dite_eq_right j.property
  rw [s.openRootPositiveBranchWeight_eq_warmTransportEditedProduct t G x v r reg clearance cap visitors fill
    hRoot hFrozen hSelected ξ z q]
  simp only [s.openRootDiagonalSeparation_edit_iff t G hRoot hFrozen x ξ z clearance]
  change (if H ∧ A ∧ (∀ i, S i) ∧ P then _ * ((∏ i, u i) * ∏ i, w i) else 0) =
    if P then _ else 0
  by_cases hp : P
  · rw [ite_eq_left hp]
    by_cases ha : H ∧ A
    · by_cases hs : ∀ i, S i
      · rw [ite_eq_left ⟨ha.1, ha.2, hs, hp⟩, warmTransportMovingFixedCoefficient, ite_eq_left ha, hU, hV]
        have hProd : (∏ i : G, s.warmTransportMovingUnary t G hFrozen v r reg clearance cap visitors fill ξ z i (x i)) =
            (∏ i : G, ∏ d : Fin 2, U i d) * ∏ i : G, ∏ d : Fin 2, V i d := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hs i)
        rw [hProd]
        ac_rfl
      · rw [ite_eq_right (fun h ↦ hs h.2.2.1)]
        obtain ⟨i, hi⟩ := not_forall.mp hs
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]
    · rw [ite_eq_right (fun h ↦ ha ⟨h.1, h.2.1⟩), warmTransportMovingFixedCoefficient, ite_eq_right ha, zero_mul]
  · rw [ite_eq_right hp, ite_eq_right (fun h ↦ hp h.2.2.2)]

variable (hRoot : t.root ∉ G)

local notation "A" => (s.WarmTransportFixedExposed t G hRoot → X)
local notation "L" => s.ExteriorLiftArray
local notation "Ft" => ((A × L) × (FrozenArm F → s.FreezeArm))
local notation "B" => s.WarmTransportMovingExposed t G hRoot
local notation "split" => s.warmTransportSplitFreezeRecord t G hRoot
local notation "base" => fun a : Ft ↦ MeasurableEquiv.symm (split) (a, fun _ ↦ 0)
local notation "weight" => s.warmTransportMovingBranchWeight t G hRoot v r reg clearance cap visitors fill
local notation "bad" => fun x y ↦ torusDistance b.side x y ≤ clearance

/-- The exact split conditional uses the original one-position arm
contributions, indexed by the independent torus coordinates. -/
def warmTransportMovingGibbsUnary (ξ : X) (a : Ft) (i : B) (u : X) : ℝ :=
  (s.warmTransportMovingUnary t G hFrozen v r reg clearance cap visitors fill ξ (base a)
    ((s.warmTransportMovingExposedEquiv t G hRoot).symm i) u).toReal

local notation "unary" => s.warmTransportMovingGibbsUnary t G hFrozen v r reg clearance cap visitors fill hRoot

variable [Fintype s.Exposed]

set_option maxHeartbeats 1150000 in
theorem warmTransportMovingBranchWeight_eq_movingGibbsWeight
    (hSelected : ∀ j : R, t.selection j = true → j.val.1 ∉ G) (ξ : X) (q : ℝ) (a : Ft) (u : B → X) :
    weight ξ q (a, u) =
      (s.warmTransportMovingFixedCoefficient t G v r reg clearance cap visitors fill ξ (base a) q).toReal *
        deletionCompleteGibbsWeight bad (unary ξ a) u := by
  let e := s.warmTransportMovingExposedEquiv t G hRoot
  let z := base a
  let C := s.warmTransportMovingFixedCoefficient t G v r reg clearance cap visitors fill ξ z q
  change (s.openRootPositiveBranchWeight t v ξ ξ r reg clearance cap visitors fill q t.selection
    ((split).symm (a, u))).toReal = C.toReal * _
  rw [s.warmTransportSplitFreezeRecord_symm_eq_edit t G hRoot a u]
  change (s.openRootPositiveBranchWeight t v ξ ξ r reg clearance cap visitors fill q t.selection
    (s.warmTransportEditRemainder t G (u ∘ e) z)).toReal = C.toReal * _
  rw [s.openRootPositiveBranchWeight_eq_movingGibbsProduct t G hFrozen v r reg clearance cap visitors fill
      hRoot hSelected ξ z q (u ∘ e), deletionCompleteGibbsWeight_eq_indicator]
  simp only [Function.comp_apply]
  have hPair : (∀ i j : G, i ≠ j → clearance < torusDistance b.side (u (e i)) (u (e j))) ↔
      ∀ i j : B, i ≠ j → ¬ bad (u i) (u j) := by
    constructor
    · intro h i j hij
      rw [not_le]
      simpa only [e.apply_symm_apply] using h (e.symm i) (e.symm j) (fun he ↦ hij (e.symm.injective he))
    · intro h i j hij
      exact not_le.mp (h (e i) (e j) (fun he ↦ hij (e.injective he)))
  by_cases h : ∀ i j : B, i ≠ j → ¬ bad (u i) (u j)
  · rw [ite_eq_left (hPair.mpr h), ite_eq_left h, ENNReal.toReal_mul]
    congr 1
    rw [ENNReal.toReal_prod]
    calc
      _ = ∏ i : G, unary ξ a (e i) (u (e i)) := by
        apply Finset.prod_congr rfl
        intro i _
        unfold warmTransportMovingGibbsUnary
        have hIndex : (s.warmTransportMovingExposedEquiv t G hRoot).symm (e i) = i := e.symm_apply_apply i
        rw [hIndex]
      _ = _ := e.prod_comp (fun i ↦ unary ξ a i (u i))
  · rw [ite_eq_right (fun h' ↦ h (hPair.mp h')), ite_eq_right h, ENNReal.toReal_zero, mul_zero]

local notation "νFixed" => s.warmTransportFixedFreezeRecordMeasure t G hRoot
local notation "μMoving" => (Measure.pi fun _ : B ↦ (volume : Measure X))

set_option maxHeartbeats 1100000 in
theorem warmTransportMovingConditional_ae_eq_gibbs
    (hSelected : ∀ j : R, t.selection j = true → j.val.1 ∉ G) (ξ : X) (q : ℝ) :
    ∀ᵐ a ∂deletionExteriorMeasure νFixed μMoving (weight ξ q),
      deletionExteriorConditional μMoving (weight ξ q) a =
        (μMoving).withDensity (fun u ↦ ENNReal.ofReal
          (deletionNormalizedDensity μMoving (deletionCompleteGibbsWeight bad (unary ξ a)) u)) := by
  have hMeas := s.measurable_warmTransportMovingBranchWeight t G hRoot v r reg clearance cap visitors fill ξ q
  filter_upwards [deletionExteriorMeasure_ae_partition_pos νFixed μMoving hMeas (fun _ ↦ ENNReal.toReal_nonneg)]
    with a ha
  let C := (s.warmTransportMovingFixedCoefficient t G v r reg clearance cap visitors fill ξ (base a) q).toReal
  let w := deletionCompleteGibbsWeight bad (unary ξ a)
  have hFactor : (fun u ↦ weight ξ q (a, u)) = fun u ↦ C * w u := by
    funext u
    change weight ξ q (a, u) =
      (s.warmTransportMovingFixedCoefficient t G v r reg clearance cap visitors fill ξ (base a) q).toReal *
        deletionCompleteGibbsWeight bad (unary ξ a) u
    exact s.warmTransportMovingBranchWeight_eq_movingGibbsWeight t G hFrozen v r reg clearance cap visitors
      fill hRoot hSelected ξ q a u
  have hC : C ≠ 0 := by
    rw [hFactor, integral_const_mul] at ha
    exact (mul_ne_zero_iff.mp ha.ne').1
  rw [deletionExteriorConditional_apply μMoving hMeas, hFactor]
  simp only [deletionNormalizedDensity_const_mul _ _ hC]
  rfl

end
end BoseEinstein.OpenArmWholePeriodStitch
