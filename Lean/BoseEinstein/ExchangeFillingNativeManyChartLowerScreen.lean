import BoseEinstein.ExchangeFillingNativeManyChartPairContraction
import BoseEinstein.ExchangeFillingNativeManyChartPositionLaw

/-! Native lower screening and live pair weights on every chart. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped ENNReal
noncomputable section

open private coefficient physicalAngle auxiliaryAngle sineCoefficient cosineChange
  from BoseEinstein.ExchangeFillingNativeManyChartLabelled
open private physicalStayCoeff_on_cell from BoseEinstein.ExchangeFillingNativeManyChartUpperPairs

variable {C ι : Type*} [Fintype C] [DecidableEq C] {L M : SideLength}
variable (F : ExchangeFillingNativeChartFamily C L M)

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation:max "lowerAngle" H:arg K:arg => (canonicalExchangeRotationAngle H K (3 * K))

/-- Common lower-count geometry for a simultaneous family of disjoint charts. -/
def IsCanonicalLower (H K : ℝ) : Prop :=
  (∀ c, F.H c = H) ∧ ∀ c, F.angle c = lowerAngle H K

/-- The lower construction screens each auxiliary particle only against
nearby physical particles in the prescribed lower collar. -/
def lowerPairScreen (H K r : ℝ) (c : C) (y : Torus M) : InputPoint → ℝ
  | .inl x => exchangeFillingCrossTorusPairTest L M (F.physicalOrigin c) (F.auxiliaryOrigin c) r
    (canonicalExchangeLowerScreen H K) x y
  | .inr _ => 0

/-- A simultaneous lower screen, with independent auxiliary tori. -/
def lowerScreenAngle [Fintype ι] [DecidableEq ι] (H K r : ℝ) (a : ι) (x : ι → InputPoint) : ℝ :=
  match x a with
  | .inl _ => 0
  | .inr (c, y) => exchangeScreenAngle Finset.univ
    (fun i ↦ if i = a then 0 else F.lowerPairScreen H K r c y (x i))

omit [Fintype C] [DecidableEq C] in
/-- Completion of a genuine lower proximity test annuls its routed component. -/
theorem lowerRoutingValue_eq_zero_of_complete [Fintype ι] [DecidableEq ι]
    {H K r : ℝ} (U : (ι → InputPoint) → ℂ) (z : ι → Point) {a i : ι} {c : C} {y : Torus M}
    (ha : z a = .inr (c, false, y)) (hi : i ≠ a)
    (hComplete : F.lowerPairScreen H K r c y (forgetRoute (z i)) = 1) :
    routingValue (F.lowerScreenAngle H K r) U z = 0 := by
  let x (j : ι) := forgetRoute (z j)
  let d (j : ι) := readRoute (z j)
  have hXa : x a = .inr (c, y) := by unfold x; rw [ha]; rfl
  have hDa : d a = false := by unfold d; rw [ha]; rfl
  have hCos : Real.cos (F.lowerScreenAngle H K r a x) = 0 := by
    rw [lowerScreenAngle, hXa]
    exact exchangeScreenAngle_cos_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi, hComplete])
  have hA := exchangeScreenAssignmentAmplitude_eq_zero (fun j ↦ F.lowerScreenAngle H K r j x) d a hDa hCos
  change (exchangeScreenAssignmentAmplitude (fun j ↦ F.lowerScreenAngle H K r j x) d : ℂ) * U x = 0
  rw [hA, Complex.ofReal_zero, zero_mul]

private theorem lowerPhysicalSine_inset {H K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalLower H K) (c : C)
    (x : Torus L) (hx : coefficient F (some c) (Sum.inl x : Point) ≠ 0) :
    localExchangeLift L (F.physicalOrigin c) x ∈ localExchangeInset H K := by
  apply support_canonicalExchangeRotationAngle_subset (by linarith : K < 3 * K)
  intro h0
  apply hx
  change (Real.sin (F.angle c (localExchangeLift L (F.physicalOrigin c) x)) : ℂ) = 0
  rw [hF.2 c, h0, Real.sin_zero, Complex.ofReal_zero]

private theorem lowerAuxiliarySine_inset {H K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalLower H K) (c : C)
    (x : Torus M) (hx : coefficient F (some c) (Sum.inr (c, false, x) : Point) ≠ 0) :
    localExchangeLift M (F.auxiliaryOrigin c) x ∈ localExchangeInset H K := by
  apply support_canonicalExchangeRotationAngle_subset (by linarith : K < 3 * K)
  intro h0
  apply hx
  simp only [coefficient, sineCoefficient, Sum.elim_inr, and_self, ite_true]
  change -(Real.sin (F.angle c (localExchangeLift M (F.auxiliaryOrigin c) x)) : ℂ) = 0
  rw [hF.2 c, h0, Real.sin_zero, Complex.ofReal_zero, neg_zero]

private theorem auxiliaryStayCoeff (c : C) (y : Torus M) :
    coefficient F none (Sum.inr (c, false, y) : Point) = (Real.cos (auxiliaryAngle F c y) : ℂ) := by
  change 1 + (∑ e, cosineChange F e (Sum.inr (c, false, y) : Point)) = _
  rw [Finset.sum_eq_single c]
  · simp [cosineChange]
  · intro e _ he
    simp [cosineChange, he.symm]
  · simp

set_option maxHeartbeats 1300000 in
/-- A one-endpoint transfer into the physical arm of a lower rotation
completes the real lower mixed-pair test. -/
theorem canonicalLower_screen_physicalPair {H K d r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalLower H K) (hd : d ≤ K / 2) (hdr : d ≤ 2 * r) (c : C)
    {x y : Torus L} (hNear : torusDistance L y x ≤ d)
    (hCoeff : coefficient F (some c) (Sum.inl x : Point) * coefficient F none (Sum.inl y) ≠ 0) :
    F.lowerPairScreen H K r c (localExchangeTransport L M (F.physicalOrigin c) (F.auxiliaryOrigin c) x) (.inl y) = 1 := by
  let o := F.physicalOrigin c
  let p := F.auxiliaryOrigin c
  have hL : H ≤ L.val := hF.1 c ▸ F.physicalFits c
  have hM : H ≤ M.val := hF.1 c ▸ F.auxiliaryFits c
  have hx := F.lowerPhysicalSine_inset hK hF c x (left_ne_zero_of_mul hCoeff)
  have hxCell : x ∈ localExchangeCell L o H := localExchangeInset_subset hK hx
  have hyCell : y ∈ localExchangeCell L o H := localExchangeCell_mem_of_torusDistance_le L o hL
    (by linarith : d < K) hx (by rwa [torusDistance_comm])
  have hStay := physicalStayCoeff_on_cell F c y (by rwa [hF.1 c])
  let x' := localExchangeTransport L M o p x
  have hX : x' ∈ localExchangeCell M p H := localExchangeTransport_mem L M o p hM hxCell
  have hInv : localExchangeTransport M L p o x' = x := localExchangeTransport_inverse L M o p hM hxCell
  have hAngle : localExchangeCoefficient (localExchangeAngle L o (lowerAngle H K) y) false false *
      localExchangeCoefficient (localExchangeAngle L o (lowerAngle H K) x) false true ≠ 0 := by
    intro h0
    apply hCoeff
    rw [hStay]
    change ((Real.sin (physicalAngle F c x) : ℝ) : ℂ) * (Real.cos (physicalAngle F c y) : ℂ) = 0
    change Real.cos (localExchangeAngle L o (lowerAngle H K) y) * Real.sin (localExchangeAngle L o (lowerAngle H K) x) = 0 at h0
    rw [← Complex.ofReal_mul, mul_comm]
    unfold physicalAngle
    rw [hF.2 c]
    exact congrArg Complex.ofReal h0
  exact exchangeFillingNativeCrossTorus_lower_physical_eq_one L M o p hK hr hL hM hd hdr
    (x := y) hX (by rwa [hInv]) (by rwa [hInv])

set_option maxHeartbeats 1300000 in
/-- A one-endpoint transfer into any retained auxiliary arm of a lower
rotation completes the real lower mixed-pair test. -/
theorem canonicalLower_screen_auxiliaryPair {H K d r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalLower H K) (hd : d ≤ K / 2) (hdr : d ≤ 2 * r) (c : C)
    {x y : Torus M} (hNear : torusDistance M x y ≤ d)
    (hCoeff : coefficient F (some c) (Sum.inr (c, false, x) : Point) * coefficient F none (Sum.inr (c, false, y)) ≠ 0) :
    F.lowerPairScreen H K r c y (.inl (localExchangeTransport M L (F.auxiliaryOrigin c) (F.physicalOrigin c) x)) = 1 := by
  let o := F.physicalOrigin c
  let p := F.auxiliaryOrigin c
  have hL : H ≤ L.val := hF.1 c ▸ F.physicalFits c
  have hM : H ≤ M.val := hF.1 c ▸ F.auxiliaryFits c
  have hx := F.lowerAuxiliarySine_inset hK hF c x (left_ne_zero_of_mul hCoeff)
  have hxCell : x ∈ localExchangeCell M p H := localExchangeInset_subset hK hx
  let x' := localExchangeTransport M L p o x
  have hX : x' ∈ localExchangeCell L o H := localExchangeTransport_mem M L p o hL hxCell
  have hInv : localExchangeTransport L M o p x' = x := localExchangeTransport_inverse M L p o hL hxCell
  have hAngle : localExchangeCoefficient (localExchangeAngle M p (lowerAngle H K) x) true false *
      localExchangeCoefficient (localExchangeAngle M p (lowerAngle H K) y) true true ≠ 0 := by
    intro h0
    apply hCoeff
    rw [F.auxiliaryStayCoeff]
    simp only [coefficient, sineCoefficient, Sum.elim_inr, and_self, ite_true]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul]
    unfold auxiliaryAngle
    rw [hF.2 c]
    exact congrArg Complex.ofReal h0
  exact exchangeFillingNativeCrossTorus_lower_auxiliary_eq_one L M o p hK hr hL hM hd hdr
    hX (y := y) (by rwa [hInv]) (by rwa [hInv])

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
