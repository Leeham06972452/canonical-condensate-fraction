import BoseEinstein.ExchangeFillingNativeManyChartPairReadout
import BoseEinstein.ExchangeFillingNativeManyChartUpperScreen

/-! Physical pair readout of the actual simultaneous upper rotation. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped ENNReal
noncomputable section

open private coefficient destination partner physicalAngle cosineChange
  from BoseEinstein.ExchangeFillingNativeManyChartLabelled

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => Torus L ⊕ (C × Torus M)

/-- The underlying pre-screen point, with only the discard tag forgotten. -/
private def originalPoint : Point → InputPoint
  | .inl x => .inl x
  | .inr (c, _, x) => .inr (c, x)

/-- Pair weight on the physical torus alone. -/
def physicalPairWeight (w : Torus L → Torus L → ℝ≥0∞) : Point → Point → ℝ≥0∞
  | .inl x, .inl y => w x y
  | _, _ => 0

omit [Fintype C] [DecidableEq C] in
private theorem measurable_physicalPairWeight [MeasurableSpace C]
    (w : Torus L → Torus L → ℝ≥0∞) (hw : Measurable (Function.uncurry w)) :
    Measurable (Function.uncurry (physicalPairWeight (C := C) (M := M) w)) := by
  classical
  let zL : Point → Torus L := Sum.elim id (fun _ ↦ 0)
  have hzL : Measurable zL := measurable_id.sumElim measurable_const
  have hTag : MeasurableSet {z : Point × Point | z.1 ∈ Set.range Sum.inl ∧ z.2 ∈ Set.range Sum.inl} :=
    (measurable_fst measurableSet_range_inl).inter (measurable_snd measurableSet_range_inl)
  let A (z : Point × Point) := if z.1 ∈ Set.range Sum.inl ∧ z.2 ∈ Set.range Sum.inl
    then w (zL z.1) (zL z.2) else 0
  have hA : Measurable A := Measurable.ite hTag
    (hw.comp ((hzL.comp measurable_fst).prodMk (hzL.comp measurable_snd))) measurable_const
  suffices hEq : A = Function.uncurry (physicalPairWeight w) from hEq ▸ hA
  ext ⟨x, y⟩ : 1
  cases x <;> cases y <;> simp [A, zL, physicalPairWeight, Function.uncurry]

private theorem physicalStayCoeff_on_cell (c : C) (x : Torus L)
    (hx : x ∈ localExchangeCell L (F.physicalOrigin c) (F.H c)) :
    coefficient F none (Sum.inl x : Point) = (Real.cos (physicalAngle F c x) : ℂ) := by
  have hZero (e : C) (he : e ≠ c) : cosineChange F e (Sum.inl x : Point) = 0 := by
    have hOut := (Set.disjoint_left.mp (F.physicalDisjoint he.symm) hx)
    have h0 : physicalAngle F e x = 0 := by
      by_contra hA
      exact hOut (localExchangeInset_subset (F.margin_pos e) (F.support_angle e hA))
    simp only [cosineChange, Sum.elim_inl, h0, Real.cos_zero, sub_self, Complex.ofReal_zero]
  change 1 + (∑ e, cosineChange F e (Sum.inl x : Point)) = _
  rw [Finset.sum_eq_single c (fun e _ ↦ hZero e) (by simp)]
  simp [cosineChange]

/-- The physical stay amplitude of the simultaneous rotation is bounded by one. -/
theorem physicalStayCoeff_norm_le_one (x : Torus L) : ‖coefficient F none (Sum.inl x : Point)‖ ≤ 1 := by
  classical
  by_cases h : ∃ c, x ∈ localExchangeCell L (F.physicalOrigin c) (F.H c)
  · obtain ⟨c, hc⟩ := h
    rw [F.physicalStayCoeff_on_cell c x hc, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hZero (c : C) : cosineChange F c (Sum.inl x : Point) = 0 := by
    have h0 : physicalAngle F c x = 0 := by
      by_contra hA
      exact h ⟨c, localExchangeInset_subset (F.margin_pos c) (F.support_angle c hA)⟩
    simp only [cosineChange, Sum.elim_inl, h0, Real.cos_zero, sub_self, Complex.ofReal_zero]
  simp [coefficient, hZero]

/-- Every canonical plateau point has zero physical stay amplitude in
the simultaneous native rotation. -/
theorem canonicalUpper_physicalStayCoeff_eq_zero {K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K)
    (c : C) {x : Torus L} (hx : localExchangeLift L (F.physicalOrigin c) x ∈ localExchangeInset (5 * K) (3 * K / 2)) :
    coefficient F none (Sum.inl x : Point) = 0 := by
  have hCell : x ∈ localExchangeCell L (F.physicalOrigin c) (F.H c) := by
    rw [hF.1 c]
    exact localExchangeInset_subset (by positivity) hx
  rw [F.physicalStayCoeff_on_cell c x hCell]
  have hCos : Real.cos (physicalAngle F c x) = 0 := by
    change Real.cos (F.angle c (localExchangeLift L (F.physicalOrigin c) x)) = 0
    rw [hF.2 c, canonicalExchangeRotationAngle_eq_pi_div_two_of_mem (by linarith : K / 2 < 3 * K / 2) hx,
      Real.cos_pi_div_two]
  rw [hCos, Complex.ofReal_zero]

variable [MeasurableSpace C] [MeasurableSingletonClass C] {m : ℕ}

local notation "μ" => Measure.pi (fun _ : Fin (m + 1) ↦ pointVolume C L M)

set_option maxHeartbeats 1500000 in
/-- The canonical simultaneous chart rotation has the exact stay-probability
pair readout as soon as its pre-rotation routed wave has the completed test zeros. -/
theorem lintegral_canonicalUpper_physicalPair_eq_stay {K d r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalUpper K) (hRange : 3 * r ≤ K / 4) (hdr : d ≤ 2 * r)
    {a b : Fin (m + 1)} (hab : a ≠ b) (order : List (Fin (m + 1))) (hOrder : order.Nodup)
    (ha : a ∈ order) (hb : b ∈ order) (V : (Fin (m + 1) → Point) → ℂ) (hV : Measurable V)
    (w : Torus L → Torus L → ℝ≥0∞) (hw : Measurable (Function.uncurry w))
    (hNear : ∀ x y, w x y ≠ 0 → torusDistance L x y ≤ d)
    (hScreen : ∀ z i j c y, i ≠ j → z i = .inr (c, false, y) →
      F.upperPairScreen K r c y (originalPoint (z j)) = 1 → V z = 0) :
    (∫⁻ x, ENNReal.ofReal (‖F.rotate order V x‖ ^ 2) * physicalPairWeight w (x a) (x b) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (‖V x‖ ^ 2) *
        (ENNReal.ofReal (‖coefficient F none (x a) * coefficient F none (x b)‖ ^ 2) *
          physicalPairWeight w (x a) (x b)) ∂μ := by
  refine F.lintegral_pair_rotate_eq_stay hab order hOrder ha hb V hV (Function.uncurry (physicalPairWeight w))
    (measurable_physicalPairWeight w hw) ?_
  intro x k l hW hMoved
  let t := Function.update (Function.update x a (destination F k (x a))) b (destination F l (x b))
  have ha' : t a = destination F k (x a) := by simp [t, Function.update_of_ne hab]
  have hb' : t b = destination F l (x b) := by simp [t]
  rcases hA : x a with (u | u) <;> rcases hB : x b with (v | v) <;>
    try exact (hW (by rw [hA, hB]; rfl)).elim
  have hDist : torusDistance L u v ≤ d := hNear u v (by simpa only [Function.uncurry, hA, hB, physicalPairWeight] using hW)
  have hx c (h : k = some c) : t a = .inr (c, false,
      localExchangeTransport L M (F.physicalOrigin c) (F.auxiliaryOrigin c) u) := by
    rw [ha', hA, h]
    rfl
  have hy c (h : l = some c) : t b = .inr (c, false,
      localExchangeTransport L M (F.physicalOrigin c) (F.auxiliaryOrigin c) v) := by
    rw [hb', hB, h]
    rfl
  have hT : t = Function.update (Function.update x a (destination F k (.inl u))) b (destination F l (.inl v)) := by
    unfold t
    rw [hA, hB]
  rw [← hT]
  by_cases hk : coefficient F k (.inl u) = 0
  · simp [hk]
  by_cases hl : coefficient F l (.inl v) = 0
  · simp [hl]
  suffices h0 : V t = 0 by rw [h0, mul_zero]
  rcases k with (_ | c) <;> rcases l with (_ | e)
  · exact (hMoved.elim (fun h ↦ h rfl) (fun h ↦ h rfl)).elim
  · have ht : t a = .inl u := by rw [ha', hA]; rfl
    have hNear' : torusDistance L v u ≤ d := by rwa [torusDistance_comm]
    refine hScreen t b a e _ hab.symm (hy e rfl) ?_
    rw [ht]
    exact F.canonicalUpper_screen_mixed_physicalPair hK hr hF hRange hdr e hNear' hl
  · have ht : t b = .inl v := by rw [hb', hB]; rfl
    refine hScreen t a b c _ hab (hx c rfl) ?_
    rw [ht]
    exact F.canonicalUpper_screen_mixed_physicalPair hK hr hF hRange hdr c hDist hk
  · have hd : d < K / 2 := by linarith
    have he : c = e := F.canonicalUpper_near_sine_sameChart hK hF hd hDist hk hl
    subst e
    refine hScreen t a b c _ hab (hx c rfl) ?_
    rw [hy c rfl]
    exact F.canonicalUpper_screen_double_physicalPair hK hr hF hd hdr c hDist hk hl

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
