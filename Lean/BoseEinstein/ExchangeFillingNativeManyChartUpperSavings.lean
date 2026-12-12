import BoseEinstein.ExchangeFillingNativeManyChartPositionLaw
import BoseEinstein.ExchangeFillingNativeManyChartScreenMeasurable

/-! True physical plateau savings of the simultaneous upper chart exchange. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped ENNReal
noncomputable section

open private coefficient measurable_coefficient from BoseEinstein.ExchangeFillingNativeManyChartLabelled
open private measurable_physicalPairWeight from BoseEinstein.ExchangeFillingNativeManyChartUpperPairs

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
variable {m : ℕ}

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "ν" => Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : Fin (m + 1) ↦ pointVolume C L M)

/-- Pair weight on the physical torus of the simultaneous input. -/
def inputPhysicalPairWeight (w : Torus L → Torus L → ℝ≥0∞) (x y : InputPoint) : ℝ≥0∞ :=
  physicalPairWeight w (tagRoute false x) (tagRoute false y)

/-- The exact physical pair weight remaining in the physical output. -/
def physicalStayPairWeight (w : Torus L → Torus L → ℝ≥0∞) (x y : Torus L) : ℝ≥0∞ :=
  ENNReal.ofReal (‖coefficient F none (Sum.inl x : Point) * coefficient F none (.inl y)‖ ^ 2) * w x y

omit [Fintype C] [DecidableEq C] [MeasurableSingletonClass C] in
private theorem measurable_inputPhysicalPairWeight (w : Torus L → Torus L → ℝ≥0∞)
    (hw : Measurable (Function.uncurry w)) :
    Measurable (Function.uncurry (inputPhysicalPairWeight (C := C) (M := M) w)) := by
  have hTag : Measurable (tagRoute false : InputPoint → Point) :=
    Measurable.sumElim measurable_inl (measurable_inr.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  exact (measurable_physicalPairWeight w hw).comp ((hTag.comp measurable_fst).prodMk (hTag.comp measurable_snd))

private theorem measurable_physicalStayPairWeight (w : Torus L → Torus L → ℝ≥0∞)
    (hw : Measurable (Function.uncurry w)) : Measurable (Function.uncurry (F.physicalStayPairWeight w)) := by
  have hs : Measurable (fun x : Torus L ↦ coefficient F none (Sum.inl x : Point)) :=
    (measurable_coefficient F none).comp measurable_inl
  exact (ENNReal.measurable_ofReal.comp (((hs.comp measurable_fst).mul
    (hs.comp measurable_snd)).norm.pow_const 2)).mul hw

set_option maxHeartbeats 1500000 in
/-- The exact physical pair charge of the simultaneous upper output is
read from the original native input with its two physical stay probabilities. -/
theorem lintegral_canonicalUpper_joint_inputPhysicalPair_eq_stay {K d r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalUpper K) (hRange : 3 * r ≤ K / 4) (hdr : d ≤ 2 * r)
    {a b : Fin (m + 1)} (hab : a ≠ b) (order : List (Fin (m + 1))) (hOrder : order.Nodup)
    (ha : a ∈ order) (hb : b ∈ order) (U : (Fin (m + 1) → InputPoint) → ℂ) (hU : Measurable U)
    (w : Torus L → Torus L → ℝ≥0∞) (hw : Measurable (Function.uncurry w))
    (hNear : ∀ x y, w x y ≠ 0 → torusDistance L x y ≤ d) :
    let V := routingValue (F.upperScreenAngle K r) U
    (∫⁻ x, ENNReal.ofReal (‖F.rotate order V x‖ ^ 2) * physicalPairWeight w (x a) (x b) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * inputPhysicalPairWeight (F.physicalStayPairWeight w) (x a) (x b) ∂ν := by
  intro V
  have hθ (i : Fin (m + 1)) : Measurable (F.upperScreenAngle K r i : (Fin (m + 1) → InputPoint) → ℝ) :=
    F.measurable_upperScreenAngle K r i
  rw [F.lintegral_canonicalUpper_joint_physicalPair_eq_stay hK hr hF hRange hdr hab order hOrder ha hb U hU hθ w hw hNear]
  let A (x : Fin (m + 1) → InputPoint) := inputPhysicalPairWeight (F.physicalStayPairWeight w) (x a) (x b)
  have hEval : Measurable (fun x : Fin (m + 1) → InputPoint ↦ (x a, x b)) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  have hA : Measurable A := (measurable_inputPhysicalPairWeight _ (F.measurable_physicalStayPairWeight w hw)).comp hEval
  have hW (x : Fin (m + 1) → Point) :
      ENNReal.ofReal (‖coefficient F none (x a) * coefficient F none (x b)‖ ^ 2) * physicalPairWeight w (x a) (x b) =
        A (fun i ↦ forgetRoute (x i)) := by
    dsimp only [A]
    rcases hA' : x a with (_ | ⟨_, _, _⟩) <;> rcases hB' : x b with (_ | ⟨_, _, _⟩) <;>
      simp [inputPhysicalPairWeight, physicalStayPairWeight, physicalPairWeight, tagRoute, forgetRoute]
  simp_rw [hW]
  exact lintegral_routingValue_forgetObservable (F.upperScreenAngle K r) hθ
    (fun x i y hy ↦ by rw [upperScreenAngle, hy]) U hU A hA

/-- Combined input pair energy of all physical plateaus. -/
def plateauPairWeight (P : C → Set (Torus L)) (w : Torus L → Torus L → ℝ≥0∞) (x y : Torus L) : ℝ≥0∞ := by
  classical
  exact ∑ c, if x ∈ P c ∧ y ∈ P c then w x y else 0

set_option maxHeartbeats 1300000 in
omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem physicalStayPairWeight_add_plateau_le {K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K)
    (w : Torus L → Torus L → ℝ≥0∞) (P : C → Set (Torus L))
    (hPlateau : ∀ c x, x ∈ P c → localExchangeLift L (F.physicalOrigin c) x ∈ localExchangeInset (5 * K) (3 * K / 2))
    (x y : Torus L) : F.physicalStayPairWeight w x y + plateauPairWeight P w x y ≤ w x y := by
  classical
  by_cases hp : ∃ c, x ∈ P c ∧ y ∈ P c
  · obtain ⟨c, hx, hy⟩ := hp
    have hCell (e : C) (z : Torus L) (hz : z ∈ P e) : z ∈ localExchangeCell L (F.physicalOrigin e) (F.H e) := by
      rw [hF.1 e]
      exact localExchangeInset_subset (by positivity) (hPlateau e z hz)
    have hE (e : C) (he : e ≠ c) : x ∉ P e := fun h ↦
      Set.disjoint_left.mp (F.physicalDisjoint he.symm) (hCell c x hx) (hCell e x h)
    have hEq : plateauPairWeight P w x y = w x y := by
      unfold plateauPairWeight
      rw [Finset.sum_eq_single c]
      · rw [ite_eq_left ⟨hx, hy⟩]
      · exact fun e _ he ↦ ite_eq_right (fun h ↦ hE e he h.1)
      · simp
    simp [physicalStayPairWeight, hEq, F.canonicalUpper_physicalStayCoeff_eq_zero hK hF c (hPlateau c x hx)]
  have hEq : plateauPairWeight P w x y = 0 := by
    unfold plateauPairWeight
    exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right (fun h ↦ hp ⟨c, h⟩)
  rw [hEq, add_zero, physicalStayPairWeight]
  have hProd : ‖coefficient F none (Sum.inl x : Point) * coefficient F none (.inl y)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (F.physicalStayCoeff_norm_le_one y)).trans
      (F.physicalStayCoeff_norm_le_one x)
  have hSq : ‖coefficient F none (Sum.inl x : Point) * coefficient F none (.inl y)‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (coefficient F none (Sum.inl x : Point) * coefficient F none (.inl y))]
  have hBound : ENNReal.ofReal (‖coefficient F none (Sum.inl x : Point) * coefficient F none (.inl y)‖ ^ 2) ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hSq
  calc
    _ ≤ 1 * w x y := by gcongr
    _ = _ := one_mul _

set_option maxHeartbeats 1600000 in
/-- True simultaneous output pair energy plus the original pair energy
internal to every disjoint physical plateau is bounded by the input pair energy. -/
theorem lintegral_canonicalUpper_joint_pair_add_plateaus_le {K d r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalUpper K) (hRange : 3 * r ≤ K / 4) (hdr : d ≤ 2 * r)
    {a b : Fin (m + 1)} (hab : a ≠ b) (order : List (Fin (m + 1))) (hOrder : order.Nodup)
    (ha : a ∈ order) (hb : b ∈ order) (U : (Fin (m + 1) → InputPoint) → ℂ) (hU : Measurable U)
    (w : Torus L → Torus L → ℝ≥0∞) (hw : Measurable (Function.uncurry w))
    (hNear : ∀ x y, w x y ≠ 0 → torusDistance L x y ≤ d)
    (P : C → Set (Torus L))
    (hPlateau : ∀ c x, x ∈ P c → localExchangeLift L (F.physicalOrigin c) x ∈ localExchangeInset (5 * K) (3 * K / 2)) :
    let V := routingValue (F.upperScreenAngle K r) U
    (∫⁻ x, ENNReal.ofReal (‖F.rotate order V x‖ ^ 2) * physicalPairWeight w (x a) (x b) ∂μ) +
      (∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * inputPhysicalPairWeight (plateauPairWeight P w) (x a) (x b) ∂ν) ≤
      ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * inputPhysicalPairWeight w (x a) (x b) ∂ν := by
  dsimp only
  rw [F.lintegral_canonicalUpper_joint_inputPhysicalPair_eq_stay hK hr hF hRange hdr hab order hOrder ha hb U hU w hw hNear]
  have hEval : Measurable (fun x : Fin (m + 1) → InputPoint ↦ (x a, x b)) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  have hStay : Measurable (fun x : Fin (m + 1) → InputPoint ↦
      ENNReal.ofReal (‖U x‖ ^ 2) * inputPhysicalPairWeight (F.physicalStayPairWeight w) (x a) (x b)) :=
    (ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2)).mul
      ((measurable_inputPhysicalPairWeight _ (F.measurable_physicalStayPairWeight w hw)).comp hEval)
  rw [← lintegral_add_left hStay]
  apply lintegral_mono
  intro x
  change ENNReal.ofReal (‖U x‖ ^ 2) * inputPhysicalPairWeight (F.physicalStayPairWeight w) (x a) (x b) +
    ENNReal.ofReal (‖U x‖ ^ 2) * inputPhysicalPairWeight (plateauPairWeight P w) (x a) (x b) ≤
    ENNReal.ofReal (‖U x‖ ^ 2) * inputPhysicalPairWeight w (x a) (x b)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases x a with (y | y) <;> rcases x b with (z | z)
  · exact F.physicalStayPairWeight_add_plateau_le hK hF w P hPlateau y z
  all_goals simp [inputPhysicalPairWeight, tagRoute, physicalPairWeight]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
