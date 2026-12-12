import BoseEinstein.ExchangeFillingNativeManyChartOccupationPosition
import BoseEinstein.ExchangeFillingNativeManyChartPhysicalGrid

/-! All upper plateau multiple counts in the actual simultaneous species occupations. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set GoodSiteRouting
open scoped Classical ENNReal BigOperators

open private exchangeFibresFin exchangeJoinSector_apply_equiv exchangeFibresFin_species
  from BoseEinstein.ExchangeFillingFockReblockingWave
open private sum_indicator_eq_card_localCellLabels from BoseEinstein.ExchangeFillingNativeManyChartPlateauCount

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
variable {m : ℕ}

local notation "Label" => Fin (m + 1)
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "ν" => Measure.pi (fun _ : Label ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : Label ↦ pointVolume C L M)
local notation "S" => Option (C × Bool)
local notation "Tagged" => (Σ s, outputTorus L M (C := C) s)
local notation "SpeciesVolume" => outputSpeciesVolume L M (C := C)
local notation "K" => ExchangeOccupations S (Fintype.card Label)

local instance manyChartGridOccupationsFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

omit [Fintype C] in
theorem measurableSet_upperOutputPlateauSet (c : C) {P : Set (Fin 3 → ℝ)} (hP : MeasurableSet P) :
    MeasurableSet (F.upperOutputPlateauSet c P) := by
  apply measurableSet_sum_iff.mpr
  refine ⟨?_, ?_⟩
  · rw [show Sum.inl ⁻¹' F.upperOutputPlateauSet c P = (∅ : Set (Torus L)) from
      Set.eq_empty_iff_forall_notMem.mpr (F.notMem_upperOutputPlateauSet_physical c P)]
    exact MeasurableSet.empty
  have hC : MeasurableSet {z : C × Bool × Torus M | z.1 = c} := measurable_fst (measurableSet_singleton c)
  have hR : MeasurableSet {z : C × Bool × Torus M | z.2.1 = false} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton false)
  have hV : MeasurableSet {z : C × Bool × Torus M | localExchangeLift M (F.auxiliaryOrigin c) z.2.2 ∈ P} :=
    ((measurePreserving_localExchangeLift M (F.auxiliaryOrigin c)).measurable.comp
      (measurable_snd.comp measurable_snd)) hP
  convert hC.inter (hR.inter hV) using 1
  ext z
  obtain ⟨d, e, x⟩ := z
  exact F.mem_upperOutputPlateauSet_auxiliary c P d e x

private theorem localMultipleCount_comp_perm {X ι : Type*} [Fintype ι]
    (Q : Set X) (σ : Equiv.Perm ι) (x : ι → X) :
    localMultipleCount Q (x ∘ σ) = localMultipleCount Q x := by
  simp only [localMultipleCount, ← sum_indicator_eq_card_localCellLabels]
  rw [show (∑ i, if (x ∘ σ) i ∈ Q then (1 : ℕ) else 0) = ∑ i, if x i ∈ Q then 1 else 0 from
    Equiv.sum_comp σ (fun i ↦ if x i ∈ Q then (1 : ℕ) else 0)]

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
set_option backward.isDefEq.respectTransparency false in
private theorem output_plateau_multipleCount_join (c : C) (P : Set (Fin 3 → ℝ))
    (a : Label → S) (k : K) (ha : exchangeOccupation a = k)
    (x : ExchangeSectorPositions (outputTorus L M) k.val) :
    localMultipleCount (F.upperOutputPlateauSet c P)
        (fun j ↦ outputPointOfSpecies L M (exchangeAssignmentInjection a (exchangeJoinSector a k ha x) j)) =
      localMultipleCount (localExchangeLift M (F.auxiliaryOrigin c) ⁻¹' P) (x (some (c, false))) := by
  let f (j : Label) : Point := outputPointOfSpecies L M (exchangeAssignmentInjection a (exchangeJoinSector a k ha x) j)
  let Q := F.upperOutputPlateauSet c P
  let e := exchangeFibresFin a k ha
  let g (j : Label) : ℕ := if f j ∈ Q then 1 else 0
  have hTag (z : Σ s, Fin (k.val s)) : f (e z) = outputPointOfSpecies L M (⟨z.1, x z.1 z.2⟩ : Tagged) := by
    have hEqual (s t : S) (h : s = t) (y : outputTorus L M s) : (⟨t, h ▸ y⟩ : Tagged) = ⟨s, y⟩ := by
      subst t
      rfl
    unfold f exchangeAssignmentInjection
    rw [exchangeJoinSector_apply_equiv]
    exact congrArg (outputPointOfSpecies L M) (hEqual _ _ (exchangeFibresFin_species a k ha z).symm (x z.1 z.2))
  have hCounts : (localCellLabels Q f).card =
      (localCellLabels (localExchangeLift M (F.auxiliaryOrigin c) ⁻¹' P) (x (some (c, false)))).card := by
    rw [← sum_indicator_eq_card_localCellLabels Q f,
      ← sum_indicator_eq_card_localCellLabels (localExchangeLift M (F.auxiliaryOrigin c) ⁻¹' P)
        (x (some (c, false)) : Fin (k.val (some (c, false))) → Torus M)]
    change (∑ j, g j) = _
    rw [← e.sum_comp g, Fintype.sum_sigma]
    rw [Finset.sum_eq_single (some (c, false))]
    · apply Finset.sum_congr rfl
      intro i _
      simp [g, hTag, Q, outputPointOfSpecies, auxiliaryPoint]
    · intro s _ hs
      apply Finset.sum_eq_zero
      intro i _
      rw [show g (e ⟨s, i⟩) = (if outputPointOfSpecies L M (⟨s, x s i⟩ : Tagged) ∈ Q then 1 else 0) from by simp [g, hTag]]
      rcases s with _ | ⟨d, b⟩
      · simp [Q, outputPointOfSpecies]
      · have hn : ¬(d = c ∧ b = false) := by
          rintro ⟨rfl, rfl⟩
          exact hs rfl
        simp only [Q, outputPointOfSpecies, auxiliaryPoint, mem_upperOutputPlateauSet_auxiliary]
        exact ite_eq_right (fun h ↦ (hn ⟨h.1, h.2.1⟩).elim)
    · simp
  change localMultipleCount Q f = _
  simp only [localMultipleCount, hCounts]

variable {J : Type*} [Fintype J]

set_option maxHeartbeats 2200000 in
/-- Every actual occupation output yields the expected sum of its live
auxiliary grid multiple counts, exactly equal to the native joint readout. -/
theorem integral_upperOccupations_plateauMultipleCount
    (chart : J → C) (P : J → Set (Fin 3 → ℝ)) (hPm : ∀ j, MeasurableSet (P j)) (κ r : ℝ)
    (u : Lp ℂ 2 ν) (U : (Label → InputPoint) → ℂ) (hU : Measurable U)
    (hRep : u =ᵐ[ν] U) (hSym : ∀ (σ : Equiv.Perm Label) x, U (x ∘ σ) = U x) :
    (∑ k : K, ∫ x,
      (∑ j, (localMultipleCount (localExchangeLift M (F.auxiliaryOrigin (chart j)) ⁻¹' P j)
        (x (some (chart j, false))) : ℝ)) * ‖(F.upperOccupations κ r u U hU hRep hSym k).val x‖ ^ 2
        ∂exchangeSectorMeasure SpeciesVolume k.val) =
    ∫ z, (∑ j, (localMultipleCount (F.upperOutputPlateauSet (chart j) (P j)) z : ℝ)) *
      ‖F.jointValue (F.upperScreenAngle κ r) U z‖ ^ 2 ∂μ := by
  let G (z : Label → Point) : ℝ := ∑ j, (localMultipleCount (F.upperOutputPlateauSet (chart j) (P j)) z : ℝ)
  have hG : Measurable G := Finset.measurable_fun_sum _ (fun j _ ↦
    measurable_localMultipleCount_real (F.measurableSet_upperOutputPlateauSet (chart j) (hPm j)))
  have hGB (z : Label → Point) : G z ≤ (Fintype.card J : ℝ) * Fintype.card Label := by
    calc
      _ ≤ ∑ _ : J, (Fintype.card Label : ℝ) := Finset.sum_le_sum (fun j _ ↦
        Nat.cast_le.mpr (localMultipleCount_le_labels (F.upperOutputPlateauSet (chart j) (P j)) z))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine F.integral_jointOccupations_positionTest (F.upperScreenAngle κ r) (F.measurable_upperScreenAngle κ r)
    (F.upperScreenAngle_physical_zero κ r) (F.upperScreenAngle_relabel κ r) u U hU hRep hSym G hG
    (fun _ ↦ Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)) hGB ?_ _ ?_
  · intro σ x
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun k : ℕ ↦ (k : ℝ))
      (localMultipleCount_comp_perm (F.upperOutputPlateauSet (chart j) (P j)) σ x)
  · intro a k ha x
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun k : ℕ ↦ (k : ℝ))
      (F.output_plateau_multipleCount_join (chart j) (P j) a k ha x)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
