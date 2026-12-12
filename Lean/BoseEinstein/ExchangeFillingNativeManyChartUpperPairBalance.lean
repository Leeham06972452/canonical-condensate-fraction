import BoseEinstein.ExchangeFillingNativeManyChartUpperPairs
import BoseEinstein.ExchangeFillingNativeManyChartRouting

/-! The actual simultaneous screening supplies the upper pair-balance zeros. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped ENNReal
noncomputable section

open private coefficient from BoseEinstein.ExchangeFillingNativeManyChartLabelled
open private originalPoint from BoseEinstein.ExchangeFillingNativeManyChartUpperPairs

variable {C ι : Type*} [Fintype C] [DecidableEq C] [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M

omit [Fintype C] in
/-- The actual simultaneous routed wave has zero amplitude whenever a
retained coordinate in its own auxiliary torus had a completed pair test. -/
theorem upperRoutingValue_eq_zero_of_complete {K r : ℝ} (U : (ι → InputPoint) → ℂ)
    (z : ι → Point) {a i : ι} {c : C} {y : Torus M}
    (ha : z a = .inr (c, false, y)) (hi : i ≠ a)
    (hComplete : F.upperPairScreen K r c y (forgetRoute (z i)) = 1) :
    routingValue (F.upperScreenAngle K r) U z = 0 := by
  let x (j : ι) := forgetRoute (z j)
  let d (j : ι) := readRoute (z j)
  have hXa : x a = .inr (c, y) := by unfold x; rw [ha]; rfl
  have hDa : d a = false := by unfold d; rw [ha]; rfl
  have hCos : Real.cos (F.upperScreenAngle K r a x) = 0 := by
    rw [upperScreenAngle, hXa]
    exact exchangeScreenAngle_cos_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi, hComplete])
  have hA := exchangeScreenAssignmentAmplitude_eq_zero (fun j ↦ F.upperScreenAngle K r j x) d a hDa hCos
  change (exchangeScreenAssignmentAmplitude (fun j ↦ F.upperScreenAngle K r j x) d : ℂ) * U x = 0
  rw [hA, Complex.ofReal_zero, zero_mul]

variable [MeasurableSpace C] [MeasurableSingletonClass C] {m : ℕ}

local notation "μ" => Measure.pi (fun _ : Fin (m + 1) ↦ pointVolume C L M)

/-- The exact physical pair readout after applying both actual native
operations across all disjoint canonical upper charts. -/
theorem lintegral_canonicalUpper_joint_physicalPair_eq_stay {K d r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalUpper K) (hRange : 3 * r ≤ K / 4) (hdr : d ≤ 2 * r)
    {a b : Fin (m + 1)} (hab : a ≠ b) (order : List (Fin (m + 1))) (hOrder : order.Nodup)
    (ha : a ∈ order) (hb : b ∈ order) (U : (Fin (m + 1) → InputPoint) → ℂ) (hU : Measurable U)
    (hθ : ∀ i, Measurable (F.upperScreenAngle K r i : (Fin (m + 1) → InputPoint) → ℝ))
    (w : Torus L → Torus L → ℝ≥0∞) (hw : Measurable (Function.uncurry w))
    (hNear : ∀ x y, w x y ≠ 0 → torusDistance L x y ≤ d) :
    let V := routingValue (F.upperScreenAngle K r) U
    (∫⁻ x, ENNReal.ofReal (‖F.rotate order V x‖ ^ 2) * physicalPairWeight w (x a) (x b) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (‖V x‖ ^ 2) *
        (ENNReal.ofReal (‖coefficient F none (x a) * coefficient F none (x b)‖ ^ 2) *
          physicalPairWeight w (x a) (x b)) ∂μ := by
  intro V
  have hV : Measurable V := measurable_routingValue (F.upperScreenAngle K r) hθ U hU
  refine F.lintegral_canonicalUpper_physicalPair_eq_stay hK hr hF hRange hdr hab order hOrder ha hb V hV w hw hNear ?_
  intro z i j c y hij hi hComplete
  have hP : originalPoint (z j) = forgetRoute (z j) := by rcases z j with (_ | ⟨_, _, _⟩) <;> rfl
  rw [hP] at hComplete
  exact F.upperRoutingValue_eq_zero_of_complete U z hi hij.symm hComplete

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
