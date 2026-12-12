import BoseEinstein.ExchangeFillingNativeManyChartPlateauCount

/-! The true simultaneous chart law reads the prescribed refined physical mesh. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set GoodSiteRouting
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M

/-- Keep the physical part of a position test on the original native tagged torus. -/
def inputPhysicalRegion (Q : Set (Torus L)) : Set InputPoint := Sum.elim (· ∈ Q) (fun _ ↦ False)

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem inputPlateauSet_eq_inputPhysicalRegion (c : C) (P : Set (Fin 3 → ℝ)) :
    F.upperInputPlateauSet c P = inputPhysicalRegion (localExchangeLift L (F.physicalOrigin c) ⁻¹' P) := by
  ext z
  rcases z with x | ⟨d, y⟩
  · exact F.mem_upperInputPlateauSet_physical c P x
  · exact iff_false_intro (F.notMem_upperInputPlateauSet_auxiliary c P d y)

omit [DecidableEq C] [MeasurableSingletonClass C] in
private theorem inputPhysicalRegion_ae_eq {Q R : Set (Torus L)} (hQ : MeasurableSet Q) (hR : MeasurableSet R)
    (h : Q =ᵐ[(volume : Measure (Torus L))] R) :
    inputPhysicalRegion (C := C) (M := M) Q =ᵐ[inputVolume C L M] inputPhysicalRegion R := by
  let E (z : InputPoint) := z ∈ inputPhysicalRegion (C := C) (M := M) Q ↔ z ∈ inputPhysicalRegion R
  have hm : MeasurableSet {z | E z} := by
    apply measurableSet_sum_iff.mpr
    change MeasurableSet {x : Torus L | x ∈ Q ↔ x ∈ R} ∧ MeasurableSet {x : C × Torus M | False ↔ False}
    exact ⟨hQ.iff hR, MeasurableSet.const _⟩
  have hE : ∀ᵐ z ∂inputVolume C L M, E z := by
    rw [inputVolume, exchangeFillingWithSpectatorMeasure, ae_add_measure_iff]
    refine ⟨(ae_map_iff measurable_inl.aemeasurable hm).mpr (h.mono fun _ hz ↦ Iff.of_eq hz),
      (ae_map_iff measurable_inr.aemeasurable hm).mpr (Eventually.of_forall fun _ ↦ Iff.rfl)⟩
  exact hE.mono (fun _ hz ↦ propext hz)

private theorem localMultipleCount_ae_eq_under_product
    {X I : Type*} [MeasurableSpace X] [Fintype I] (η : Measure X) [IsFiniteMeasure η]
    {Q R : Set X} (hQR : Q =ᵐ[η] R) :
    (fun X : I → X ↦ localMultipleCount Q X) =ᵐ[Measure.pi (fun _ : I ↦ η)]
      fun X ↦ localMultipleCount R X := by
  have h (i : I) : ∀ᵐ x : I → X ∂(Measure.pi (fun _ : I ↦ η)), x i ∈ Q ↔ x i ∈ R :=
    (Measure.quasiMeasurePreserving_eval (fun _ : I ↦ η) i).ae (hQR.mono fun _ hz ↦ Iff.of_eq hz)
  filter_upwards [ae_all_iff.mpr h] with x hx
  have he : localCellLabels Q x = localCellLabels R x := by
    ext i
    simpa only [mem_localCellLabels] using hx i
  simp only [localMultipleCount, he]

set_option maxHeartbeats 1400000 in
/-- The true simultaneous upper wave on its native product measure reads
all physical multiple counts of the exact coarse mesh refinement. -/
theorem lintegral_canonicalUpper_joint_physicalGridMultipleCount
    {p n m : ℕ} [NeZero p] (hn : 0 < n) {K : ℝ} (hK : 0 < K) (hL : 5 * K ≤ L.val)
    (hF : F.IsCanonicalUpper K) (hWidth : torusMeshWidth L p ≤ 2 * K)
    (cells : Finset (Child p)) (chart : {c // c ∈ cells} → C)
    (hOrigin : ∀ c, F.physicalOrigin (chart c) = exchangeUpperPhysicalChartCorner L K c.val)
    (θ : Fin (m + 1) → (Fin (m + 1) → InputPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a t, x a = Sum.inl t → θ a x = 0)
    (U : (Fin (m + 1) → InputPoint) → ℂ) (hU : Measurable U) :
    let d := torusMeshWidth L p
    let l := torusMeshWidth L (p * n)
    let S := exchangeCoarseMeshRefinement hn cells
    let parent (i : {i // i ∈ S}) : {c // c ∈ cells} := ⟨shiftedMeshParent hn i.val, (Finset.mem_filter.mp i.property).2⟩
    let P (i : {i // i ∈ S}) := exchangeUpperPlateauSubcell K d l (localSubdivisionIndex n (shiftedMeshChild hn i.val))
    (∫⁻ z, ENNReal.ofReal (‖F.jointValue θ U z‖ ^ 2) *
      ENNReal.ofReal (∑ i : {i // i ∈ S}, (localMultipleCount (F.upperOutputPlateauSet (chart (parent i)) (P i)) z : ℝ))
      ∂(Measure.pi (fun _ : Fin (m + 1) ↦ pointVolume C L M))) =
      ∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) *
        ENNReal.ofReal (∑ i ∈ S, (localMultipleCount (inputPhysicalRegion (torusMeshCell L i)) z : ℝ))
        ∂(Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)) := by
  intro d l S parent P
  have hl : 0 < l := div_pos L.property (Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos p) hn))
  have hld : l * (n : ℝ) = d := by
    dsimp only [l, d, torusMeshWidth]
    rw [Nat.cast_mul, ← div_div, div_mul_cancel₀ _ ((Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne')]
  have hP (i : {i // i ∈ S}) : P i ⊆ localExchangeInset (5 * K) (3 * K / 2) :=
    exchangeUpperPlateauSubcell_subset_inset hl hWidth hld
      (Finset.mem_map.mpr ⟨shiftedMeshChild hn i.val, Finset.mem_univ _, rfl⟩)
  have hPm (i : {i // i ∈ S}) : MeasurableSet (P i) := measurableSet_localHalfOpenCube _ _
  refine (F.lintegral_canonicalUpper_joint_plateauMultipleCount hK hF
    (fun i ↦ chart (parent i)) P hP hPm θ hθ hPhysical U hU).trans ?_
  have h (i : {i // i ∈ S}) : (fun z : Fin (m + 1) → InputPoint ↦
      localMultipleCount (F.upperInputPlateauSet (chart (parent i)) (P i)) z) =ᵐ[Measure.pi (fun _ ↦ inputVolume C L M)]
      fun z ↦ localMultipleCount (inputPhysicalRegion (torusMeshCell L i.val)) z := by
    apply localMultipleCount_ae_eq_under_product
    rw [F.inputPlateauSet_eq_inputPhysicalRegion, hOrigin]
    exact inputPhysicalRegion_ae_eq ((measurePreserving_localExchangeLift L _).measurable (hPm i))
      (measurableSet_torusMeshCell L i.val) (exchangeUpperPhysicalChart_subcell_ae_eq L hn hK hL hWidth i.val)
  apply lintegral_congr_ae
  filter_upwards [ae_all_iff.mpr h] with x hx
  apply congrArg (ENNReal.ofReal (‖U x‖ ^ 2) * ·)
  congr 1
  rw [← Finset.sum_attach S (fun i ↦ (localMultipleCount (inputPhysicalRegion (torusMeshCell L i)) x : ℝ))]
  exact Finset.sum_congr rfl (fun i _ ↦ congrArg (fun k : ℕ ↦ (k : ℝ)) (hx i))

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
