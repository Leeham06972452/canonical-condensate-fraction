import BoseEinstein.ExchangeFillingNativeManyChartLowerOccupations
import BoseEinstein.ExchangeFillingNativeManyChartOccupationPosition
import BoseEinstein.ExchangeFillingOccupationColumnPairEnergy

/-! Exact true simultaneous occupation energy of the interacting arms. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

open private exchangeFibresFin exchangeFibresFin_species exchangeJoinSector_apply_equiv
  from BoseEinstein.ExchangeFillingFockReblockingWave

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) {m : ℕ}

local notation "S" => Option (C × Bool)
local notation "Species" => outputTorus L M (C := C)
local notation "SpeciesVolume" => outputSpeciesVolume L M (C := C)
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "Idx" => Fin (m + 1)
local notation "Θ" => Idx → (Idx → InputPoint) → ℝ
local notation "ν" => Measure.pi (fun _ : Idx ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : Idx ↦ pointVolume C L M)
local notation "Occ" => ExchangeOccupations S (Fintype.card Idx)

local instance manyChartOccupationPairsFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

/-- Original ordered pair energy in the native physical and live auxiliary positions. -/
def nativeOrderedLivePairEnergy (wL : Torus L → Torus L → ℝ≥0∞) (wM : Torus M → Torus M → ℝ≥0∞)
    (x : Idx → Point) : ℝ := exchangeFillingOrderedPairs (fun y z ↦ (livePairWeight wL wM y z).toReal) x

private def occupationSpeciesPair (wL : Torus L → Torus L → ℝ≥0∞) (wM : Torus M → Torus M → ℝ≥0∞) :
    ∀ s : S, Species s → Species s → ℝ
  | none, y, z => (wL y z).toReal
  | some (_, false), y, z => (wM y z).toReal
  | some (_, true), _, _ => 0

/-- The genuine same-species ordered interaction in an occupation sector. -/
def occupationOrderedLivePairEnergy (wL : Torus L → Torus L → ℝ≥0∞) (wM : Torus M → Torus M → ℝ≥0∞)
    (k : Occ) (x : ExchangeSectorPositions Species k.val) : ℝ :=
  ∑ s : S, exchangeFillingOrderedPairs (occupationSpeciesPair wL wM s) (x s)

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem livePairWeight_eq_zero_of_species_ne (wL : Torus L → Torus L → ℝ≥0∞) (wM : Torus M → Torus M → ℝ≥0∞)
    {s t : S} (hst : s ≠ t) (x : Species s) (y : Species t) :
    livePairWeight wL wM (outputPointOfSpecies L M ⟨s, x⟩) (outputPointOfSpecies L M ⟨t, y⟩) = 0 := by
  rcases s with (_ | ⟨i, (_ | _)⟩) <;> rcases t with (_ | ⟨j, (_ | _)⟩) <;> try rfl
  · exact (hst rfl).elim
  · have hij : i ≠ j := fun h ↦ hst (h ▸ rfl)
    simp [outputPointOfSpecies, auxiliaryPoint, livePairWeight, hij]

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem livePairWeight_toReal_same_species (wL : Torus L → Torus L → ℝ≥0∞) (wM : Torus M → Torus M → ℝ≥0∞)
    (s : S) (x y : Species s) :
    (livePairWeight wL wM (outputPointOfSpecies L M ⟨s, x⟩) (outputPointOfSpecies L M ⟨s, y⟩)).toReal =
      occupationSpeciesPair wL wM s x y := by
  rcases s with (_ | ⟨i, (_ | _)⟩) <;> simp [outputPointOfSpecies, auxiliaryPoint, livePairWeight, occupationSpeciesPair]

set_option maxHeartbeats 1300000 in
omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem nativeOrderedLivePairEnergy_join
    (wL : Torus L → Torus L → ℝ≥0∞) (wM : Torus M → Torus M → ℝ≥0∞)
    (a : Idx → S) (k : Occ) (ha : exchangeOccupation a = k) (x : ExchangeSectorPositions Species k.val) :
    nativeOrderedLivePairEnergy wL wM (fun j ↦ outputPointOfSpecies L M
      (exchangeAssignmentInjection a (exchangeJoinSector a k ha x) j)) = occupationOrderedLivePairEnergy wL wM k x := by
  let e := exchangeFibresFin a k ha
  let J := fun i ↦ exchangeAssignmentInjection a (exchangeJoinSector a k ha x) i
  let P (z : Σ s, Fin (k.val s)) : Σ s, Species s := ⟨z.1, x z.1 z.2⟩
  have hTag (j : Σ s, Fin (k.val s)) : J (e j) = P j := by
    apply Sigma.ext (exchangeFibresFin_species a k ha j)
    change HEq (exchangeJoinSector a k ha x (e j)) (x j.1 j.2)
    rw [exchangeJoinSector_apply_equiv, eqRec_eq_cast]
    exact cast_heq _ _
  let f (y z : Σ s, Fin (k.val s)) := if y = z then (0 : ℝ) else
    (livePairWeight wL wM (outputPointOfSpecies L M (P y)) (outputPointOfSpecies L M (P z))).toReal
  unfold nativeOrderedLivePairEnergy exchangeFillingOrderedPairs
  calc
    _ = ∑ y, ∑ z, f y z := by
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl
      intro y _
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl
      intro z _
      simp only [hTag, e.injective.eq_iff, f, J]
    _ = _ := by
      rw [Fintype.sum_sigma]
      unfold occupationOrderedLivePairEnergy exchangeFillingOrderedPairs
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_sigma]
      calc
        _ = ∑ j : Fin (k.val s), f ⟨s, i⟩ ⟨s, j⟩ := by
          apply Finset.sum_eq_single s
          · intro t _ ht
            apply Finset.sum_eq_zero
            intro j _
            have h := livePairWeight_eq_zero_of_species_ne wL wM ht.symm (x s i) (x t j)
            simp [f, P, h]
          · exact fun h ↦ (h (Finset.mem_univ s)).elim
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          simp [f, P, livePairWeight_toReal_same_species]

set_option maxHeartbeats 1500000 in
/-- The original simultaneous pair energy has exactly the same trace
after occupation reblocking, including the weight of each bosonic sector. -/
theorem integral_jointOccupations_orderedLivePairEnergy
    (θ : Θ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a t, x a = Sum.inl t → θ a x = 0)
    (hEqv : ∀ (σ : Equiv.Perm Idx) x a, θ a (x ∘ σ) = θ (σ a) x)
    (u : Lp ℂ 2 ν) (U : (Idx → InputPoint) → ℂ) (hU : Measurable U)
    (hRep : u =ᵐ[ν] U) (hSym : ∀ (σ : Equiv.Perm Idx) x, U (x ∘ σ) = U x)
    (wL : Torus L → Torus L → ℝ≥0∞) (wM : Torus M → Torus M → ℝ≥0∞)
    (hwL : Measurable (Function.uncurry wL)) (hwM : Measurable (Function.uncurry wM))
    {D : ℝ} (hD : 0 ≤ D) (hL : ∀ x y, (wL x y).toReal ≤ D) (hM : ∀ x y, (wM x y).toReal ≤ D) :
    (∑ k : Occ, ∫ x, occupationOrderedLivePairEnergy wL wM k x *
      ‖(F.jointOccupations θ hθ hPhysical hEqv u U hU hRep hSym k).val x‖ ^ 2
        ∂exchangeSectorMeasure SpeciesVolume k.val) =
      ∫ z, nativeOrderedLivePairEnergy wL wM z * ‖F.jointValue θ U z‖ ^ 2 ∂μ := by
  let G := nativeOrderedLivePairEnergy (C := C) (m := m) wL wM
  have hg : Measurable G := by
    unfold G nativeOrderedLivePairEnergy exchangeFillingOrderedPairs
    apply Finset.measurable_sum _
    intro i _
    apply Finset.measurable_sum _
    intro j _
    by_cases h : i = j
    · simp [h]
    · simp only [h, ite_false]
      have hEval : Measurable (fun x : Idx → Point ↦ (x i, x j)) := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact ENNReal.measurable_toReal.comp ((measurable_livePairWeight wL wM hwL hwM).comp hEval)
  have hg₀ (z : Idx → Point) : 0 ≤ G z := by
    unfold G nativeOrderedLivePairEnergy exchangeFillingOrderedPairs
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by split <;> positivity
  have hBound (x y : Point) : (livePairWeight wL wM x y).toReal ≤ D := by
    rcases x with (x | ⟨i, (_ | _), x⟩) <;> rcases y with (y | ⟨j, (_ | _), y⟩) <;>
      try exact hD
    · exact hL x y
    · by_cases hij : i = j <;> simp [livePairWeight, hij, hM, hD]
  have hgD (z : Idx → Point) : G z ≤ ∑ _ : Idx, ∑ _ : Idx, D := by
    unfold G nativeOrderedLivePairEnergy exchangeFillingOrderedPairs
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by split <;> first | exact hD | exact hBound _ _
  have hgRel (σ : Equiv.Perm Idx) (z : Idx → Point) : G (z ∘ σ) = G z := by
    let f (i j : Idx) := if i = j then (0 : ℝ) else (livePairWeight wL wM (z i) (z j)).toReal
    have h (i j : Idx) : (if i = j then (0 : ℝ) else (livePairWeight wL wM (z (σ i)) (z (σ j))).toReal) =
        f (σ i) (σ j) := by simp [f, σ.injective.eq_iff]
    unfold G nativeOrderedLivePairEnergy exchangeFillingOrderedPairs
    simp only [Function.comp_apply, h]
    calc
      _ = ∑ i, ∑ j, f (σ i) j := Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp σ (f (σ i))
      _ = _ := Equiv.sum_comp σ (fun i ↦ ∑ j, f i j)
  exact F.integral_jointOccupations_positionTest θ hθ hPhysical hEqv u U hU hRep hSym G hg hg₀ hgD hgRel
    (occupationOrderedLivePairEnergy wL wM) (nativeOrderedLivePairEnergy_join wL wM)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
