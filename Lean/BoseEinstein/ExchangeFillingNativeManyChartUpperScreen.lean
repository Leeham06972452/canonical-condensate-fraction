import BoseEinstein.ExchangeFillingNativeManyChartLabelled
import BoseEinstein.ExchangeFillingNativeScreenGeometry

/-! The canonical upper screening geometry for all disjoint exchange charts. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped ENNReal
noncomputable section

open private coefficient sineCoefficient destination partner physicalAngle from BoseEinstein.ExchangeFillingNativeManyChartLabelled

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => Torus L ⊕ (C × Torus M)
local notation:max "upperAngle" K:arg => (canonicalExchangeRotationAngle (5 * K) (K / 2) (3 * K / 2))
local notation:max "upperZone" K:arg => (canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4))

/-- Canonical upper chart dimensions and rotation angles, with arbitrary
origins satisfying the disjoint physical cells of the native family. -/
def IsCanonicalUpper (K : ℝ) : Prop :=
  (∀ c, F.H c = 5 * K) ∧ ∀ c, F.angle c = upperAngle K

/-- The true finite upper cutoff on the indicated torus. Other
auxiliary tori never enter this proximity test. -/
def upperPairScreen (K r : ℝ) (c : C) (y : Torus M) : InputPoint → ℝ
  | .inl x => exchangeFillingCrossTorusPairTest L M (F.physicalOrigin c) (F.auxiliaryOrigin c) r (upperZone K) x y
  | .inr (d, z) => if d = c then exchangeTorusPairTest M r
      (localExchangeAngle M (F.auxiliaryOrigin c) (upperZone K)) z y else 0

/-- Simultaneous upper screen angles on the labelled physical and
independent auxiliary input tori. -/
def upperScreenAngle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K r : ℝ) (a : ι) (x : ι → InputPoint) : ℝ :=
  match x a with
  | .inl _ => 0
  | .inr (c, y) => exchangeScreenAngle Finset.univ
    (fun i ↦ if i = a then 0 else F.upperPairScreen K r c y (x i))

private theorem upper_physical_sine_nonzero {K : ℝ} (hF : F.IsCanonicalUpper K) (c : C) (x : Torus L)
    (hx : coefficient F (some c) (Sum.inl x : Point) ≠ 0) :
    localExchangeCoefficient (localExchangeAngle L (F.physicalOrigin c) (upperAngle K) x) false true ≠ 0 := by
  intro hz
  apply hx
  simp only [coefficient, sineCoefficient, Sum.elim_inl, physicalAngle, hF.2 c]
  change Real.sin (localExchangeAngle L (F.physicalOrigin c) (upperAngle K) x) = 0 at hz
  rw [hz, Complex.ofReal_zero]

private theorem upper_physical_sine_inset {K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K) (c : C)
    (x : Torus L) (hx : coefficient F (some c) (Sum.inl x : Point) ≠ 0) :
    localExchangeLift L (F.physicalOrigin c) x ∈ localExchangeInset (5 * K) (K / 2) := by
  apply support_canonicalExchangeRotationAngle_subset (by linarith : K / 2 < 3 * K / 2)
  intro h0
  have h := F.upper_physical_sine_nonzero hF c x hx
  change Real.sin ((upperAngle K) (localExchangeLift L (F.physicalOrigin c) x)) ≠ 0 at h
  exact h (by rw [h0, Real.sin_zero])

/-- Nearby incoming physical pair endpoints cannot belong to different
rotation charts. The angle inset and physical disjointness suffice. -/
theorem canonicalUpper_near_sine_sameChart {K d : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K)
    (hd : d < K / 2) {c e : C} {x y : Torus L} (hNear : torusDistance L x y ≤ d)
    (hx : coefficient F (some c) (Sum.inl x : Point) ≠ 0)
    (hy : coefficient F (some e) (Sum.inl y : Point) ≠ 0) : c = e := by
  by_contra hce
  have hx' := F.upper_physical_sine_inset hK hF c x hx
  have hy' := F.upper_physical_sine_inset hK hF e y hy
  have hL (c : C) : 5 * K ≤ L.val := hF.1 c ▸ F.physicalFits c
  have hYc := localExchangeCell_mem_of_torusDistance_le L (F.physicalOrigin c) (hL c) hd hx' hNear
  have hYe : y ∈ localExchangeCell L (F.physicalOrigin e) (5 * K) :=
    localExchangeInset_subset (by positivity : 0 < K / 2) hy'
  rw [← hF.1 c] at hYc
  rw [← hF.1 e] at hYe
  exact Set.disjoint_left.mp (F.physicalDisjoint hce) hYc hYe

/-- A physical endpoint moved back to its auxiliary torus is screened
against a nearby endpoint that remained physical. -/
theorem canonicalUpper_screen_mixed_physicalPair {K d r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalUpper K) (hRange : 3 * r ≤ K / 4) (hdr : d ≤ 2 * r)
    (c : C) {x y : Torus L} (hNear : torusDistance L x y ≤ d)
    (hx : coefficient F (some c) (Sum.inl x : Point) ≠ 0) :
    F.upperPairScreen K r c (localExchangeTransport L M (F.physicalOrigin c) (F.auxiliaryOrigin c) x) (.inl y) = 1 := by
  let o := F.physicalOrigin c
  let p := F.auxiliaryOrigin c
  have hL : 5 * K ≤ L.val := hF.1 c ▸ F.physicalFits c
  have hM : 5 * K ≤ M.val := hF.1 c ▸ F.auxiliaryFits c
  have hx' : x ∈ localExchangeCell L o (5 * K) :=
    localExchangeInset_subset (by positivity : 0 < K / 2) (F.upper_physical_sine_inset hK hF c x hx)
  let x' := localExchangeTransport L M o p x
  have hX' : x' ∈ localExchangeCell M p (5 * K) := localExchangeTransport_mem L M o p hM hx'
  have hFlip : localExchangeTransport M L p o x' = x := localExchangeTransport_inverse L M o p hM hx'
  have hSine := F.upper_physical_sine_nonzero hF c x hx
  change exchangeFillingCrossTorusPairTest L M o p r (upperZone K) y x' = 1
  exact exchangeFillingNativeCrossTorus_upper_physical_eq_one L M o p hK hr hL hM hRange hdr
    (x := y) hX' (by rwa [hFlip, torusDistance_comm]) (by rwa [hFlip])

/-- Both incoming auxiliary labels in the same chart are separated by
the actual periodic auxiliary screen. -/
theorem canonicalUpper_screen_double_physicalPair {K d r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalUpper K) (hd : d < K / 2) (hdr : d ≤ 2 * r)
    (c : C) {x y : Torus L} (hNear : torusDistance L x y ≤ d)
    (hx : coefficient F (some c) (Sum.inl x : Point) ≠ 0)
    (hy : coefficient F (some c) (Sum.inl y : Point) ≠ 0) :
    let o := F.physicalOrigin c
    let p := F.auxiliaryOrigin c
    F.upperPairScreen K r c (localExchangeTransport L M o p x) (.inr (c, localExchangeTransport L M o p y)) = 1 := by
  intro o p
  let x' := localExchangeTransport L M o p x
  let y' := localExchangeTransport L M o p y
  have hL : 5 * K ≤ L.val := hF.1 c ▸ F.physicalFits c
  have hM : 5 * K ≤ M.val := hF.1 c ▸ F.auxiliaryFits c
  have hx' := F.upper_physical_sine_inset hK hF c x hx
  have hy' := F.upper_physical_sine_inset hK hF c y hy
  have hxCell : x ∈ localExchangeCell L o (5 * K) := localExchangeInset_subset (by positivity : 0 < K / 2) hx'
  have hyCell : y ∈ localExchangeCell L o (5 * K) := localExchangeInset_subset (by positivity : 0 < K / 2) hy'
  have hD : torusDistance M x' y' ≤ d := (localExchangeTransport_torusDistance_le_iff L M o p hL hM hd hx' hyCell).mpr hNear
  have hZ : localExchangeAngle M p (upperZone K) x' = 1 := by
    change (upperZone K) (localExchangeLift M p (localExchangeTransport L M o p x)) = 1
    rw [localExchangeLift_transport L M o p hM hxCell]
    apply canonicalExchangeInsetCutoff_eq_one_of_mem (by linarith : K / 8 < K / 4)
    intro j hj
    obtain ⟨h1, h2⟩ := hx' j hj
    exact ⟨by linarith, by linarith⟩
  change (if c = c then exchangeTorusPairTest M r (localExchangeAngle M p (upperZone K)) y' x' else 0) = 1
  rw [ite_eq_left rfl]
  exact exchangeTorusPairTest_eq_one M hr _ hZ (hD.trans hdr)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
