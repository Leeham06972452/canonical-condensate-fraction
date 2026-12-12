import BoseEinstein.ExchangeFillingNativeManyChartGridOccupations

/-! The actual many-chart occupation output reads the physical refined mesh counts. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting ExchangeFillingNativeChartFamily
open scoped Classical ENNReal BigOperators

open private exchangePositionIntegrable from BoseEinstein.LocalExchangeOutputMarginalPosition

noncomputable section

private theorem measurableSet_taggedPhysicalRegion {C : Type*} [MeasurableSpace C] {L M : SideLength}
    {Q : Set (Torus L)} (hQ : MeasurableSet Q) : MeasurableSet (inputPhysicalRegion (C := C) (M := M) Q) :=
  measurableSet_sum_iff.mpr ⟨hQ, MeasurableSet.empty⟩

private theorem ofReal_integral_exchange_count {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : Lp ℂ 2 μ) {U : X → ℂ} (hU : u =ᵐ[μ] U)
    (G : X → ℝ) (hG : Measurable G) (hG₀ : ∀ x, 0 ≤ G x) {D : ℝ} (hD : ∀ x, G x ≤ D) :
    ENNReal.ofReal (∫ x, G x * ‖U x‖ ^ 2 ∂μ) = ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * ENNReal.ofReal (G x) ∂μ := by
  have hInt : Integrable (fun x ↦ G x * ‖U x‖ ^ 2) μ := (exchangePositionIntegrable u hG hG₀ hD).congr
    (hU.mono (fun x hx ↦ congrArg (fun z : ℂ ↦ G x * ‖z‖ ^ 2) hx))
  rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall (fun x ↦ mul_nonneg (hG₀ x) (sq_nonneg _)))]
  exact lintegral_congr (fun x ↦ by rw [ENNReal.ofReal_mul (hG₀ x), mul_comm])

set_option maxHeartbeats 2500000 in
/-- On a separated family of rounded physical coarse cells, the exact canonical
upper occupation output preserves the whole refined physical multiple count. -/
theorem exchangeUpperCoarseNativeChartFamily_integral_occupations_gridMultipleCount
    (L M : SideLength) {p n m : ℕ} [NeZero p] (hn : 0 < n)
    {κ : ℝ} (hK : 0 < κ) (hL : 5 * κ ≤ L.val) (hM : 5 * κ ≤ M.val)
    (hWidth : torusMeshWidth L p ≤ 2 * κ) (cells : Finset (Child p))
    (hSep : ∀ i ∈ cells, ∀ j ∈ cells, i ≠ j →
      Disjoint (exchangeCoarseAuxiliaryBox L i κ) (exchangeCoarseAuxiliaryBox L j κ)) (r : ℝ) :
    let C := {c // c ∈ cells}
    letI : MeasurableSpace C := ⊤
    letI : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
    let F := exchangeUpperCoarseNativeChartFamily L M cells hK hL hM hSep
    let X := ExchangeFillingManyChartInputPoint C L M
    let μ := Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)
    let S := exchangeCoarseMeshRefinement hn cells
    let parent (i : {i // i ∈ S}) : C := ⟨shiftedMeshParent hn i.val, (Finset.mem_filter.mp i.property).2⟩
    let d := torusMeshWidth L p
    let l := torusMeshWidth L (p * n)
    let base : Fin 3 → ℝ := fun _ ↦ (M.val - d) / 2
    let W := outputSpeciesVolume L M (C := C)
    let K := ExchangeOccupations (Option (C × Bool)) (Fintype.card (Fin (m + 1)))
    letI : Fintype K := Fintype.ofFinite _
    ∀ (u : Lp ℂ 2 μ) (U : (Fin (m + 1) → X) → ℂ) (hU : Measurable U) (hRep : u =ᵐ[μ] U)
      (hSym : ∀ (σ : Equiv.Perm (Fin (m + 1))) x, U (x ∘ σ) = U x),
      (∑ k : K, ∫ x,
        (∑ i : {i // i ∈ S}, (localMultipleCount
          (localTorusPositionLift M ⁻¹' localHalfOpenCube
            (localGridOrigin base l (localSubdivisionIndex n (shiftedMeshChild hn i.val))) l)
          (x (some (parent i, false))) : ℝ)) * ‖(F.upperOccupations κ r u U hU hRep hSym k).val x‖ ^ 2
          ∂exchangeSectorMeasure W k.val) =
      ∫ z, (∑ i ∈ S, (localMultipleCount (inputPhysicalRegion (torusMeshCell L i)) z : ℝ)) * ‖U z‖ ^ 2 ∂μ := by
  intro C F X μ S parent d l base W K u U hU hRep hSym
  let : MeasurableSpace C := ⊤
  let : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
  let θ : Fin (m + 1) → (Fin (m + 1) → X) → ℝ := F.upperScreenAngle κ r
  let P (i : {i // i ∈ S}) := exchangeUpperPlateauSubcell κ d l (localSubdivisionIndex n (shiftedMeshChild hn i.val))
  let G (z : Fin (m + 1) → ExchangeFillingManyChartPoint C L M) :=
    ∑ i : {i // i ∈ S}, (localMultipleCount (F.upperOutputPlateauSet (parent i) (P i)) z : ℝ)
  let D (z : Fin (m + 1) → X) := ∑ i ∈ S, (localMultipleCount (inputPhysicalRegion (torusMeshCell L i)) z : ℝ)
  have hPm (i : {i // i ∈ S}) : MeasurableSet (P i) := measurableSet_localHalfOpenCube _ _
  have hD : Measurable D := Finset.measurable_fun_sum _ (fun i _ ↦ measurable_localMultipleCount_real
    (measurableSet_taggedPhysicalRegion (measurableSet_torusMeshCell L i)))
  have hG : Measurable G := Finset.measurable_fun_sum _ (fun i _ ↦ measurable_localMultipleCount_real
    (F.measurableSet_upperOutputPlateauSet (parent i) (hPm i)))
  have hD₀ (z : Fin (m + 1) → X) : 0 ≤ D z := Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)
  have hG₀ (z : Fin (m + 1) → ExchangeFillingManyChartPoint C L M) : 0 ≤ G z :=
    Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)
  have hD' (z : Fin (m + 1) → X) : D z ≤ (S.card : ℝ) * Fintype.card (Fin (m + 1)) := by
    calc
      _ ≤ ∑ _ ∈ S, (Fintype.card (Fin (m + 1)) : ℝ) := Finset.sum_le_sum (fun i _ ↦
        Nat.cast_le.mpr (localMultipleCount_le_labels (inputPhysicalRegion (torusMeshCell L i)) z))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hG' (z : Fin (m + 1) → ExchangeFillingManyChartPoint C L M) :
      G z ≤ (Fintype.card {i // i ∈ S} : ℝ) * Fintype.card (Fin (m + 1)) := by
    calc
      _ ≤ ∑ _ : {i // i ∈ S}, (Fintype.card (Fin (m + 1)) : ℝ) := Finset.sum_le_sum (fun i _ ↦
        Nat.cast_le.mpr (localMultipleCount_le_labels (F.upperOutputPlateauSet (parent i) (P i)) z))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hRaw := F.lintegral_canonicalUpper_joint_physicalGridMultipleCount hn hK hL
    (exchangeUpperCoarseNativeChartFamily_isCanonicalUpper L M cells hK hL hM hSep) hWidth cells id
    (fun _ ↦ rfl) θ (F.measurable_upperScreenAngle κ r) (F.upperScreenAngle_physical_zero κ r) U hU
  have hUV := F.jointIsometry_ae θ (F.measurable_upperScreenAngle κ r)
    (F.upperScreenAngle_physical_zero κ r) u U hU hRep
  have hEq : (∫ z, G z * ‖F.jointValue θ U z‖ ^ 2 ∂(Measure.pi (fun _ : Fin (m + 1) ↦ pointVolume C L M))) =
      ∫ z, D z * ‖U z‖ ^ 2 ∂μ := by
    apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun z ↦ mul_nonneg (hG₀ z) (sq_nonneg _)))
      (integral_nonneg (fun z ↦ mul_nonneg (hD₀ z) (sq_nonneg _)))).mp
    rw [ofReal_integral_exchange_count _ hUV G hG hG₀ hG',
      ofReal_integral_exchange_count u hRep D hD hD₀ hD']
    exact hRaw
  have hl : 0 < l := div_pos L.property (Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos p) hn))
  have hld : l * (n : ℝ) = d := by
    dsimp only [l, d, torusMeshWidth]
    rw [Nat.cast_mul, ← div_div, div_mul_cancel₀ _ ((Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne')]
  have hCell (i : {i // i ∈ S}) : localExchangeLift M (F.auxiliaryOrigin (parent i)) ⁻¹' P i =
      localTorusPositionLift M ⁻¹' localHalfOpenCube
        (localGridOrigin base l (localSubdivisionIndex n (shiftedMeshChild hn i.val))) l :=
    exchangeUpperAuxiliaryChart_subcell_eq_grid M hK hM hl hWidth hld
      (Finset.mem_map.mpr ⟨shiftedMeshChild hn i.val, Finset.mem_univ _, rfl⟩)
  have hOcc := F.integral_upperOccupations_plateauMultipleCount parent P hPm κ r u U hU hRep hSym
  simp_rw [hCell] at hOcc
  exact hOcc.trans hEq

end
end BoseEinstein
