import BoseEinstein.ExchangeFillingNativeManyChartPlateauPositions
import BoseEinstein.ExchangeFillingManyChartIdealBoundedPairBudget
import BoseEinstein.ExchangeCoarseUpperPlateauGeometry
import BoseEinstein.ExchangeFillingOutputPairReadout

/-! Bounded pair tests of the exact retained exchange plateau. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

open private sum_ordered_pairs_eq_two_mul localTorusGridPeriodizedPair localTorusGridPeriodizedPair_comm
  from BoseEinstein.LocalTorusPhysicalBound

variable {C : Type*} {L M : SideLength}

local notation "Coord" => Fin 3 → ℝ
local notation "I" => localExchangeInset

/-- Input positions whose exact same coordinate appears in a live output. -/
def upperPhysicalPlateau (F : ExchangeFillingNativeChartFamily C L M) (K : ℝ) (c : C) : Set (Torus L) :=
  localExchangeLift L (F.physicalOrigin c) ⁻¹' I (5 * K) (3 * K / 2)

theorem measurableSet_upperPhysicalPlateau (F : ExchangeFillingNativeChartFamily C L M) (K : ℝ) (c : C) :
    MeasurableSet (F.upperPhysicalPlateau K c) :=
  (measurePreserving_localExchangeLift L (F.physicalOrigin c)).measurable (measurableSet_localExchangeInset _ _)

/-- Repulsion tested only on the exact live auxiliary plateau. -/
def upperPlateauPairWeight (v : BoundedRepulsion) (M : SideLength) (o : Torus M) (K : ℝ)
    (x y : Torus M) : ℝ≥0∞ :=
  if localExchangeLift M o x ∈ I (5 * K) (3 * K / 2) ∧ localExchangeLift M o y ∈ I (5 * K) (3 * K / 2) then
    ENNReal.ofReal (v.periodize M (x - y)) else 0

theorem measurable_upperPlateauPairWeight (v : BoundedRepulsion) (M : SideLength) (o : Torus M) (K : ℝ) :
    Measurable (Function.uncurry (upperPlateauPairWeight v M o K)) := by
  have hA := (measurePreserving_localExchangeLift M o).measurable (measurableSet_localExchangeInset (5 * K) (3 * K / 2))
  exact Measurable.ite (hA.prod hA) (ENNReal.measurable_ofReal.comp ((v.measurable_periodize M).comp
    (measurable_fst.sub measurable_snd))) measurable_const

theorem upperPlateauPairWeight_le_periodize (v : BoundedRepulsion) (M : SideLength) (o : Torus M) (K : ℝ)
    (x y : Torus M) : upperPlateauPairWeight v M o K x y ≤ ENNReal.ofReal (v.periodize M (x - y)) := by
  unfold upperPlateauPairWeight
  split <;> simp

theorem upperPlateauPairWeight_comm (v : BoundedRepulsion) (M : SideLength) (o : Torus M) (K : ℝ)
    (x y : Torus M) : upperPlateauPairWeight v M o K x y = upperPlateauPairWeight v M o K y x := by
  unfold upperPlateauPairWeight
  rw [← neg_sub y x, v.periodize_neg]
  simp only [and_comm]

private def plateauCoordinatePair (v : BoundedRepulsion) : Unit ⊕ Coord → Unit ⊕ Coord → ℝ
  | .inr x, .inr y => v.value (WithLp.toLp 2 (x - y))
  | _, _ => 0

private theorem plateauCoordinatePair_inl_left (v : BoundedRepulsion) (x : Unit ⊕ Coord) :
    plateauCoordinatePair v (.inl ()) x = 0 := by cases x <;> rfl

private theorem plateauCoordinatePair_inl_right (v : BoundedRepulsion) (x : Unit ⊕ Coord) :
    plateauCoordinatePair v x (.inl ()) = 0 := by cases x <;> rfl

private theorem plateauCoordinatePair_nonneg (v : BoundedRepulsion) (x y : Unit ⊕ Coord) :
    0 ≤ plateauCoordinatePair v x y := by
  rcases x with (_ | x) <;> rcases y with (_ | y) <;> first | exact le_rfl | exact v.nonnegative _

private theorem measurable_plateauCoordinatePair (v : BoundedRepulsion) :
    Measurable (Function.uncurry (plateauCoordinatePair v)) := by
  let e := (MeasurableEquiv.sumProdDistrib Unit Coord (Unit ⊕ Coord)).trans
    (MeasurableEquiv.sumCongr (MeasurableEquiv.refl _) (MeasurableEquiv.prodSumDistrib Coord Unit Coord))
  let f : (Unit × (Unit ⊕ Coord)) ⊕ ((Coord × Unit) ⊕ (Coord × Coord)) → ℝ :=
    Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (fun xy ↦ v.value (WithLp.toLp 2 (xy.1 - xy.2))))
  have hf : Measurable f := Measurable.sumElim measurable_const (Measurable.sumElim measurable_const
    (v.measurable.comp ((WithLp.measurable_toLp 2 _).comp (measurable_fst.sub measurable_snd))))
  rw [show Function.uncurry (plateauCoordinatePair v) = f ∘ e from funext (fun xy ↦ by
    rcases xy with ⟨_ | _, _ | _⟩ <;> rfl)]
  exact hf.comp e.measurable

private theorem periodize_eq_plateauCoordinatePair (v : BoundedRepulsion) (M : SideLength) (o : Torus M)
    {K : ℝ} (hK : 0 < K) (hM : 5 * K ≤ M.val) (hRange : v.range < 3 * K / 2)
    {x y : Torus M} (hx : localExchangeLift M o x ∈ I (5 * K) (3 * K / 2))
    (hy : localExchangeLift M o y ∈ I (5 * K) (3 * K / 2)) :
    v.periodize M (x - y) = plateauCoordinatePair v
      (.inr (localExchangeLift M o x)) (.inr (localExchangeLift M o y)) := by
  have h := localExchangeProject_periodize_eq M o v hM hRange hx
    (localExchangeInset_subset (by positivity : 0 < 3 * K / 2) hy)
  simpa only [localExchangeProject_lift, plateauCoordinatePair] using h

section Tagged

variable [Fintype C] [DecidableEq C] (F : ExchangeFillingNativeChartFamily C L M)

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M

open private boundedTorusPairWeight from BoseEinstein.ExchangeFillingNativeManyChartInteractions

omit [DecidableEq C] in
private theorem toReal_inputPlateauWeight_eq_coordinates (v : BoundedRepulsion) {K : ℝ}
    (hK : 0 < K) (hL : 5 * K ≤ L.val) (hRange : v.range < 3 * K / 2) (x y : InputPoint) :
    (inputPhysicalPairWeight (plateauPairWeight (F.upperPhysicalPlateau K) (boundedTorusPairWeight v L)) x y).toReal =
      ∑ c, plateauCoordinatePair v (F.upperInputPlateauPosition c (I (5 * K) (3 * K / 2)) x)
        (F.upperInputPlateauPosition c (I (5 * K) (3 * K / 2)) y) := by
  rcases x with (_ | _) <;> rcases y with (_ | _) <;> try solve
    | simp [inputPhysicalPairWeight, physicalPairWeight, tagRoute, upperInputPlateauPosition,
        plateauCoordinatePair_inl_left, plateauCoordinatePair_inl_right]
  rename_i x y
  unfold inputPhysicalPairWeight
  change (plateauPairWeight (F.upperPhysicalPlateau K) (boundedTorusPairWeight v L) x y).toReal = _
  unfold plateauPairWeight
  rw [ENNReal.toReal_sum (fun c _ ↦ by split <;> simp [boundedTorusPairWeight])]
  apply Finset.sum_congr rfl
  intro c _
  simp only [upperPhysicalPlateau, mem_preimage, upperInputPlateauPosition]
  by_cases hx : localExchangeLift L (F.physicalOrigin c) x ∈ I (5 * K) (3 * K / 2) <;>
    by_cases hy : localExchangeLift L (F.physicalOrigin c) y ∈ I (5 * K) (3 * K / 2)
  · simpa only [hx, hy, and_self, ite_true, boundedTorusPairWeight, ENNReal.toReal_ofReal (v.periodize_nonneg _ _)]
      using periodize_eq_plateauCoordinatePair v L (F.physicalOrigin c) hK hL hRange hx hy
  · simp [hx, hy, plateauCoordinatePair]
  · simp [hx, hy, plateauCoordinatePair]
  · simp [hx, hy, plateauCoordinatePair]

private theorem toReal_outputPlateauWeight_eq_coordinates (v : BoundedRepulsion) {K : ℝ} {o : Torus M}
    (hOrig : ∀ c, F.auxiliaryOrigin c = o) (hK : 0 < K) (hM : 5 * K ≤ M.val)
    (hRange : v.range < 3 * K / 2) (x y : Point) :
    (livePairWeight (fun _ _ ↦ 0) (upperPlateauPairWeight v M o K) x y).toReal =
      ∑ c, plateauCoordinatePair v (F.upperOutputPlateauPosition c (I (5 * K) (3 * K / 2)) x)
        (F.upperOutputPlateauPosition c (I (5 * K) (3 * K / 2)) y) := by
  rcases x with (_ | ⟨c, (_ | _), x⟩) <;> rcases y with (_ | ⟨d, (_ | _), y⟩) <;> try solve
    | simp [livePairWeight, upperOutputPlateauPosition, plateauCoordinatePair]
  by_cases hcd : c = d
  · subst d
    simp only [livePairWeight, ite_true, eq_self]
    rw [Finset.sum_eq_single c _ (fun h ↦ (h (Finset.mem_univ c)).elim)]
    · simp only [upperOutputPlateauPosition, hOrig, eq_self, true_and]
      by_cases hx : localExchangeLift M o x ∈ I (5 * K) (3 * K / 2) <;>
        by_cases hy : localExchangeLift M o y ∈ I (5 * K) (3 * K / 2)
      · simpa only [upperPlateauPairWeight, hx, hy, and_self, ite_true,
          ENNReal.toReal_ofReal (v.periodize_nonneg _ _)] using periodize_eq_plateauCoordinatePair v M o hK hM hRange hx hy
      all_goals simp [upperPlateauPairWeight, hx, hy, plateauCoordinatePair]
    · intro e _ he
      simp [upperOutputPlateauPosition, Ne.symm he, plateauCoordinatePair]
  · simp only [livePairWeight, hcd, ite_false, ENNReal.toReal_zero]
    symm
    apply Finset.sum_eq_zero
    intro e _
    by_cases hc : c = e
    · subst e
      simp [upperOutputPlateauPosition, Ne.symm hcd, plateauCoordinatePair]
    · simp [upperOutputPlateauPosition, hc, plateauCoordinatePair]

end Tagged

/-- Every selected fine-grid pair lies in the exact plateau and costs at
most the full bounded interaction on that plateau. -/
theorem two_localTorusGridPairEnergy_le_orderedPlateau (v : BoundedRepulsion) (M : SideLength)
    {K d l : ℝ} {n q : ℕ} (hK : 0 < K) (hM : 5 * K ≤ M.val) (hl : 0 < l)
    (hd : d ≤ 2 * K) (hn : l * (n : ℝ) = d) (x : Configuration ⟨q, M⟩) :
    let base : Coord := fun _ ↦ (M.val - d) / 2
    let o := exchangeUpperAuxiliaryChartCorner M K
    2 * localTorusGridPairEnergy ⟨q, M⟩ base l (localSubdivisionFinset n) (.bounded v) x ≤
      exchangeFillingOrderedPairs (fun y z ↦ (upperPlateauPairWeight v M o K y z).toReal) x := by
  intro base o
  let b : Box := ⟨q, M⟩
  let T := localTorusGridPeriodizedPair b base l (localSubdivisionFinset n) v
  have hOrdered := sum_ordered_pairs_eq_two_mul (T · · x)
    (fun i j ↦ localTorusGridPeriodizedPair_comm b base l (localSubdivisionFinset n) v i j x)
  change (∑ i : Fin q, ∑ j ∈ Finset.univ.erase i, T i j x) =
    2 * localTorusGridPairEnergy b base l (localSubdivisionFinset n) (.bounded v) x at hOrdered
  rw [← hOrdered]
  unfold exchangeFillingOrderedPairs
  apply Finset.sum_le_sum
  intro i _
  rw [show (Finset.univ : Finset (Fin q)).erase i = Finset.univ.filter (fun j ↦ j ≠ i) by ext j; simp,
    Finset.sum_filter]
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : i = j
  · simp [hij]
  rw [ite_eq_left (Ne.symm hij), ite_eq_right hij]
  by_cases hPair : x ∈ localTorusGridPairSupport b base l (localSubdivisionFinset n) i j
  · obtain ⟨k, hk, hi, hj⟩ := mem_iUnion₂.mp hPair
    have hCell := exchangeUpperAuxiliaryChart_subcell_eq_grid M hK hM hl hd hn hk
    have hIn : ∀ z ∈ localTorusPositionLift M ⁻¹' localHalfOpenCube (localGridOrigin base l k) l,
        localExchangeLift M o z ∈ I (5 * K) (3 * K / 2) := by
      intro z hz
      apply exchangeUpperPlateauSubcell_subset_inset hl hd hn hk
      change z ∈ localExchangeLift M (exchangeUpperAuxiliaryChartCorner M K) ⁻¹' exchangeUpperPlateauSubcell K d l k
      rwa [hCell]
    have h₁ := hIn _ hi
    have h₂ := hIn _ hj
    simp only [T, localTorusGridPeriodizedPair, indicator_of_mem hPair, upperPlateauPairWeight,
      ite_eq_left (And.intro h₁ h₂), ENNReal.toReal_ofReal (v.periodize_nonneg _ _), b, le_refl]
  · dsimp only [T, localTorusGridPeriodizedPair]
    rw [indicator_of_notMem hPair]
    exact ENNReal.toReal_nonneg

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
