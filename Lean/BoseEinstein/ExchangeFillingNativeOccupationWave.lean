import BoseEinstein.ExchangeFillingNativeSymmetryWave
import BoseEinstein.ExchangeFillingSpeciesDisintegrationWave

/-! Reblock the actual joint position wave into bosonic occupation sectors. -/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (L M : SideLength)

/-- The two living tori and the independent discarded copy of the
auxiliary torus, indexed by their output species. -/
def exchangeFillingOutputTorus : Option Bool → Type
  | some false => Torus L
  | some true | none => Torus M

instance (s : Option Bool) : MeasurableSpace (exchangeFillingOutputTorus L M s) := by
  cases s with
  | none => exact inferInstanceAs (MeasurableSpace (Torus M))
  | some b =>
    cases b
    · exact inferInstanceAs (MeasurableSpace (Torus L))
    · exact inferInstanceAs (MeasurableSpace (Torus M))

/-- The ordinary torus volume in each output species. -/
def exchangeFillingOutputSpeciesVolume (s : Option Bool) :
    Measure (exchangeFillingOutputTorus L M s) := by
  cases s with
  | none => exact (volume : Measure (Torus M))
  | some b =>
    cases b
    · exact (volume : Measure (Torus L))
    · exact (volume : Measure (Torus M))

instance (s : Option Bool) : IsFiniteMeasure (exchangeFillingOutputSpeciesVolume L M s) := by
  cases s with
  | none => exact inferInstanceAs (IsFiniteMeasure (volume : Measure (Torus M)))
  | some b =>
    cases b
    · exact inferInstanceAs (IsFiniteMeasure (volume : Measure (Torus L)))
    · exact inferInstanceAs (IsFiniteMeasure (volume : Measure (Torus M)))

local notation "SpeciesVolume" => exchangeFillingOutputSpeciesVolume L M
local notation "OutputPoint" => ExchangeFillingChartPoint L M M
local notation "TaggedPoint" => (Σ s, exchangeFillingOutputTorus L M s)
local notation "nativeVolume" => exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M)
  (volume : Measure (Torus M))
local notation "taggedVolume" => exchangeSpeciesSumMeasure SpeciesVolume
local notation "NativeWave" => Lp ℂ 2 (Measure.pi fun _ : ι ↦ nativeVolume)
local notation "TaggedWave" => Lp ℂ 2 (Measure.pi fun _ : ι ↦ taggedVolume)

/-- Send the species-indexed tag to the native position sum. -/
def exchangeFillingNativeOfTagged : TaggedPoint → OutputPoint
  | ⟨none, x⟩ => .inr x
  | ⟨some false, x⟩ => .inl (.inl x)
  | ⟨some true, x⟩ => .inl (.inr x)

theorem measurable_exchangeFillingNativeOfTagged : Measurable (exchangeFillingNativeOfTagged L M) := by
  rw [measurable_iff_comap_le]
  apply le_iInf
  intro s
  apply (MeasurableSpace.comap_le_iff_le_map).mp
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  cases s with
  | none => exact measurable_inr
  | some s =>
    cases s
    · exact measurable_inl.comp measurable_inl
    · exact measurable_inl.comp measurable_inr

set_option maxHeartbeats 700000 in
/-- The two notations for the three tagged tori carry the same volume. -/
theorem measurePreserving_exchangeFillingNativeOfTagged :
    MeasurePreserving (exchangeFillingNativeOfTagged L M) taggedVolume nativeVolume := by
  have h := measurable_exchangeFillingNativeOfTagged L M
  refine ⟨h, ?_⟩
  let p (s : Option Bool) : Measure TaggedPoint := (SpeciesVolume s).map (Sigma.mk s)
  have hMk (s : Option Bool) : Measurable (Sigma.mk s : exchangeFillingOutputTorus L M s → TaggedPoint) :=
    Measurable.of_le_map (iInf_le _ s)
  have hNone : (p none).map (exchangeFillingNativeOfTagged L M) = (volume : Measure (Torus M)).map Sum.inr := by
    unfold p
    rw [Measure.map_map h (hMk none)]
    rfl
  have hLeft : (p (some false)).map (exchangeFillingNativeOfTagged L M) =
      ((volume : Measure (Torus L)).map (Sum.inl : Torus L → Torus L ⊕ Torus M)).map Sum.inl := by
    unfold p
    rw [Measure.map_map h (hMk (some false)), Measure.map_map measurable_inl measurable_inl]
    rfl
  have hRight : (p (some true)).map (exchangeFillingNativeOfTagged L M) =
      ((volume : Measure (Torus M)).map (Sum.inr : Torus M → Torus L ⊕ Torus M)).map Sum.inl := by
    unfold p
    rw [Measure.map_map h (hMk (some true)), Measure.map_map measurable_inl measurable_inr]
    rfl
  change (∑ s, p s).map (exchangeFillingNativeOfTagged L M) = _
  rw [Fintype.sum_option, Fintype.sum_bool, Measure.map_add _ _ h, Measure.map_add _ _ h,
    hNone, hLeft, hRight, exchangeFillingWithSpectatorMeasure, localExchangeSumVolume,
    Measure.map_add _ _ measurable_inl]
  ac_rfl

omit [DecidableEq ι] in
private theorem measurePreserving_exchangeFillingNativeOfTagged_pi :
    MeasurePreserving (fun z : ι → TaggedPoint ↦ fun i ↦ exchangeFillingNativeOfTagged L M (z i))
      (Measure.pi fun _ : ι ↦ taggedVolume) (Measure.pi fun _ : ι ↦ nativeVolume) := by
  let _ : IsFiniteMeasure (localExchangeSumVolume L M) := by unfold localExchangeSumVolume; infer_instance
  let _ : IsFiniteMeasure nativeVolume := by unfold exchangeFillingWithSpectatorMeasure; infer_instance
  exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_exchangeFillingNativeOfTagged L M

/-- Pull back the native position wave into the dependent species notation. -/
def exchangeFillingNativeTagging : NativeWave →ₗᵢ[ℂ] TaggedWave :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_exchangeFillingNativeOfTagged_pi L M)

omit [DecidableEq ι] in
/-- The native-to-sigma pullback preserves bosonic symmetry. -/
theorem exchangeFillingNativeTagging_preserves_symmetry (u : NativeWave)
    (hSym : ∀ σ : Equiv.Perm ι, ∀ᵐ z ∂(Measure.pi fun _ : ι ↦ nativeVolume), u (z ∘ σ) = u z) :
    ∀ σ : Equiv.Perm ι, ∀ᵐ z ∂(Measure.pi fun _ : ι ↦ taggedVolume),
      exchangeFillingNativeTagging L M u (z ∘ σ) = exchangeFillingNativeTagging L M u z := by
  intro σ
  let f := fun z : ι → TaggedPoint ↦ fun i ↦ exchangeFillingNativeOfTagged L M (z i)
  have hf := measurePreserving_exchangeFillingNativeOfTagged_pi (ι := ι) L M
  have hπ : MeasurePreserving (fun z : ι → TaggedPoint ↦ z ∘ σ)
      (Measure.pi fun _ : ι ↦ taggedVolume) (Measure.pi fun _ : ι ↦ taggedVolume) :=
    (measurePreserving_piCongrLeft (fun _ : ι ↦ taggedVolume) σ).symm _
  have h := Lp.coeFn_compMeasurePreserving u hf
  filter_upwards [h, hπ.quasiMeasurePreserving.ae h, hf.quasiMeasurePreserving.ae (hSym σ)]
    with z hz hzσ hu
  change exchangeFillingNativeTagging L M u (z ∘ σ) = u (f z ∘ σ) at hzσ
  change exchangeFillingNativeTagging L M u z = u (f z) at hz
  exact hzσ.trans (hu.trans hz.symm)

/-- The actual occupation-sector output of both isometric exchange steps. -/
def exchangeFillingNativeOccupation (o : Torus L) (p : Torus M)
    {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (θ : ι → (ι → Torus L ⊕ Torus M) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (hEqv : ∀ (σ : Equiv.Perm ι) x a, θ a (x ∘ σ) = θ (σ a) x)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ)
    (hSupport : Function.support φ ⊆ localHalfOpenCube 0 H)
    (order : List ι) (hOrder : ∀ σ : Equiv.Perm ι, (order.map σ).Perm order)
    (u : Lp ℂ 2 (Measure.pi fun _ : ι ↦ localExchangeSumVolume L M))
    (hSym : ∀ σ : Equiv.Perm ι, ∀ᵐ x ∂(Measure.pi fun _ : ι ↦ localExchangeSumVolume L M),
      u (x ∘ σ) = u x) :
    ExchangeOccupationHilbertSum (I := ι) SpeciesVolume :=
  let V := exchangeFillingNativeJointRotation o p hL hM θ hθ hPhysical φ hφ hSupport order u
  let W := exchangeFillingNativeTagging L M V
  let hW := exchangeFillingNativeTagging_preserves_symmetry L M V
    (exchangeFillingNativeJointRotation_preserves_symmetry o p hL hM θ hθ hPhysical hEqv
      φ hφ hSupport order hOrder u hSym)
  exchangeBosonicReblock SpeciesVolume
    ⟨exchangeFillingAssignmentIsometry SpeciesVolume W,
      exchangeFillingAssignmentIsometry_mem_bosonic SpeciesVolume W hW⟩

/-- The native occupation output preserves the squared norm of the
input joint wave, hence preserves its total probability mass. -/
theorem norm_exchangeFillingNativeOccupation (o : Torus L) (p : Torus M)
    {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (θ : ι → (ι → Torus L ⊕ Torus M) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (hEqv : ∀ (σ : Equiv.Perm ι) x a, θ a (x ∘ σ) = θ (σ a) x)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ)
    (hSupport : Function.support φ ⊆ localHalfOpenCube 0 H)
    (order : List ι) (hOrder : ∀ σ : Equiv.Perm ι, (order.map σ).Perm order)
    (u : Lp ℂ 2 (Measure.pi fun _ : ι ↦ localExchangeSumVolume L M))
    (hSym : ∀ σ : Equiv.Perm ι, ∀ᵐ x ∂(Measure.pi fun _ : ι ↦ localExchangeSumVolume L M),
      u (x ∘ σ) = u x) :
    ‖exchangeFillingNativeOccupation L M o p hL hM θ hθ hPhysical hEqv
      φ hφ hSupport order hOrder u hSym‖ = ‖u‖ := by
  unfold exchangeFillingNativeOccupation
  rw [LinearIsometry.norm_map]
  change ‖exchangeFillingAssignmentIsometry SpeciesVolume
    (exchangeFillingNativeTagging L M
      (exchangeFillingNativeJointRotation o p hL hM θ hθ hPhysical φ hφ hSupport order u))‖ = _
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map, LinearIsometry.norm_map]

end
end BoseEinstein
