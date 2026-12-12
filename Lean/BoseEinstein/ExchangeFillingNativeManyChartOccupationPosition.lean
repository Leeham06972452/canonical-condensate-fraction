import BoseEinstein.ExchangeFillingNativeManyChartOccupations
import BoseEinstein.ExchangeFillingAssignmentPositionTests
import BoseEinstein.ExchangeFillingReblockedPositionTests

/-! Exact native position tests after the simultaneous occupation reblocking. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
variable {m : ℕ}

local notation "ι" => Fin (m + 1)
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "ν" => Measure.pi (fun _ : ι ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : ι ↦ pointVolume C L M)
local notation "Θ" => ι → (ι → InputPoint) → ℝ
local notation "S" => Option (C × Bool)
local notation "Tagged" => (Σ s, outputTorus L M (C := C) s)
local notation "SpeciesVolume" => outputSpeciesVolume L M (C := C)
local notation "K" => ExchangeOccupations S (Fintype.card ι)

local instance manyChartOccupationPositionFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem exchangeAssignmentInjection_relabel (a b : ι → S) (σ : Equiv.Perm ι) (h : b ∘ σ = a)
    (x : ExchangeAssignmentPositions (outputTorus L M) b) :
    exchangeAssignmentInjection a (exchangeRelabelPositions a b σ h x) = exchangeAssignmentInjection b x ∘ σ := by
  funext j
  have hTag (s t : S) (e : s = t) (y : outputTorus L M s) :
      (⟨t, e ▸ y⟩ : Tagged) = ⟨s, y⟩ := by subst t; rfl
  exact hTag _ _ (congrFun h j) (x (σ j))

set_option maxHeartbeats 1700000 in
/-- A bounded covariant native position test has its exact expectation in
the true occupation output of the simultaneous exchange. -/
theorem integral_jointOccupations_positionTest
    (θ : Θ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a t, x a = Sum.inl t → θ a x = 0)
    (hEqv : ∀ (σ : Equiv.Perm ι) x a, θ a (x ∘ σ) = θ (σ a) x)
    (u : Lp ℂ 2 ν) (U : (ι → InputPoint) → ℂ) (hU : Measurable U)
    (hRep : u =ᵐ[ν] U) (hSym : ∀ (σ : Equiv.Perm ι) x, U (x ∘ σ) = U x)
    (G : (ι → Point) → ℝ) (hG : Measurable G) (hG₀ : ∀ z, 0 ≤ G z) {B : ℝ} (hGB : ∀ z, G z ≤ B)
    (hRel : ∀ (σ : Equiv.Perm ι) z, G (z ∘ σ) = G z)
    (D : ∀ k : K, ExchangeSectorPositions (outputTorus L M) k.val → ℝ)
    (hGroup : ∀ (a : ι → S) (k : K) (ha : exchangeOccupation a = k) x,
      G (fun j ↦ outputPointOfSpecies L M (exchangeAssignmentInjection a (exchangeJoinSector a k ha x) j)) = D k x) :
    (∑ k : K, ∫ x, D k x * ‖(F.jointOccupations θ hθ hPhysical hEqv u U hU hRep hSym k).val x‖ ^ 2
      ∂exchangeSectorMeasure SpeciesVolume k.val) = ∫ z, G z * ‖F.jointValue θ U z‖ ^ 2 ∂μ := by
  let w := F.jointIsometry θ hθ hPhysical u
  let A := F.jointLabelled θ hθ hPhysical hEqv u U hU hRep hSym
  let f (z : ι → Tagged) := fun j ↦ outputPointOfSpecies L M (z j)
  have hf : MeasurePreserving f (Measure.pi (fun _ : ι ↦ exchangeSpeciesSumMeasure SpeciesVolume)) μ :=
    measurePreserving_outputPointOfSpecies_pi
  let c (z : ι → Tagged) := G (f z)
  have hc : Measurable c := hG.comp hf.measurable
  have ha (a : ι → S) : Measurable (fun x ↦ c (exchangeAssignmentInjection a x)) :=
    hc.comp (Measurable.of_eval fun j ↦ (Measurable.of_le_map (iInf_le _ (a j))).comp (measurable_pi_apply j))
  unfold jointOccupations
  calc
    _ = ∑ a : ι → S, ∫ x, c (exchangeAssignmentInjection a x) * ‖A.val a x‖ ^ 2 ∂(Measure.pi (fun j ↦ SpeciesVolume (a j))) :=
      exchangeBosonicReblock_positionTest_expectation SpeciesVolume A (fun a x ↦ c (exchangeAssignmentInjection a x))
        ha D (fun a b σ hp x ↦ by
          rw [exchangeAssignmentInjection_relabel a b σ hp x]
          exact hRel σ (f (exchangeAssignmentInjection b x)))
        hGroup
    _ = ∫ z : ι → Tagged, c z * ‖outputTagging w z‖ ^ 2 ∂(Measure.pi (fun _ : ι ↦ exchangeSpeciesSumMeasure SpeciesVolume)) :=
      exchangeFillingAssignmentIsometry_positionTest_expectation SpeciesVolume (outputTagging w) c hc
        (fun z ↦ hG₀ (f z)) (fun z ↦ hGB (f z))
    _ = ∫ z, G z * ‖w z‖ ^ 2 ∂μ := by
      have hw := Lp.coeFn_compMeasurePreserving w hf
      trans ∫ z : ι → Tagged, G (f z) * ‖w (f z)‖ ^ 2 ∂(Measure.pi (fun _ : ι ↦ exchangeSpeciesSumMeasure SpeciesVolume))
      · apply integral_congr_ae
        filter_upwards [hw] with z hz
        change outputTagging w z = w (f z) at hz
        rw [hz]
      · exact (integral_map hf.measurable.aemeasurable
          (hG.mul ((Lp.stronglyMeasurable w).measurable.norm.pow_const 2)).aestronglyMeasurable).symm.trans
          (congrArg (fun η : Measure (ι → Point) ↦ ∫ z, G z * ‖w z‖ ^ 2 ∂η) hf.map_eq)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [F.jointIsometry_ae θ hθ hPhysical u U hU hRep] with z hz
      rw [show w z = F.jointValue θ U z from hz]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
