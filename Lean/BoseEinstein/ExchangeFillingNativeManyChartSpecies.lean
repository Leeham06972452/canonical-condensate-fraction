import BoseEinstein.ExchangeFillingNativeManyChartLp
import BoseEinstein.ExchangeFillingSpeciesDisintegrationWave

/-! Independent many-chart output tori in dependent species coordinates. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type*} {L M : SideLength}

/-- The physical species is `none`. Each auxiliary chart has live and discarded species. -/
def outputTorus (L M : SideLength) : Option (C × Bool) → Type
  | none => Torus L
  | some _ => Torus M

instance manyChartOutputTorus_measurableSpace (s : Option (C × Bool)) : MeasurableSpace (outputTorus L M s) := by
  cases s with
  | none => exact inferInstanceAs (MeasurableSpace (Torus L))
  | some _ => exact inferInstanceAs (MeasurableSpace (Torus M))

/-- Each true output species uses its own ordinary torus volume. -/
def outputSpeciesVolume (L M : SideLength) (s : Option (C × Bool)) : Measure (outputTorus L M s) := by
  cases s with
  | none => exact (volume : Measure (Torus L))
  | some _ => exact (volume : Measure (Torus M))

instance manyChartOutputSpeciesVolume_finite (s : Option (C × Bool)) :
    IsFiniteMeasure (outputSpeciesVolume L M s) := by
  cases s with
  | none => exact inferInstanceAs (IsFiniteMeasure (volume : Measure (Torus L)))
  | some _ => exact inferInstanceAs (IsFiniteMeasure (volume : Measure (Torus M)))

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "TaggedPoint" => (Σ s, outputTorus L M (C := C) s)
local notation "SpeciesVolume" => outputSpeciesVolume L M (C := C)

/-- Package a dependent species coordinate as a native tag and torus point. -/
def outputPointOfSpecies (L M : SideLength) :
    (Σ s, outputTorus L M (C := C) s) → ExchangeFillingManyChartPoint C L M
  | ⟨none, x⟩ => .inl x
  | ⟨some (c, b), y⟩ => auxiliaryPoint c b y

variable [Fintype C] [MeasurableSpace C]

omit [Fintype C] in
theorem measurable_outputPointOfSpecies : Measurable (outputPointOfSpecies L M (C := C)) := by
  rw [measurable_iff_comap_le]
  apply le_iInf
  intro s
  apply (MeasurableSpace.comap_le_iff_le_map).mp
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  rcases s with _ | ⟨c, d⟩
  · exact measurable_inl
  · exact measurable_auxiliaryPoint c d

/-- The dependent output species coordinates carry exactly the native volume. -/
theorem measurePreserving_outputPointOfSpecies :
    MeasurePreserving (outputPointOfSpecies L M (C := C)) (exchangeSpeciesSumMeasure SpeciesVolume)
      (pointVolume C L M) := by
  let f := outputPointOfSpecies L M (C := C)
  have hf := measurable_outputPointOfSpecies (C := C) (L := L) (M := M)
  refine ⟨hf, ?_⟩
  let A (s : Option (C × Bool)) := (SpeciesVolume s).map (Sigma.mk s)
  have hMk (s : Option (C × Bool)) : Measurable (Sigma.mk s : outputTorus L M s → TaggedPoint) :=
    Measurable.of_le_map (iInf_le _ s)
  have hNone : (A none).map f = (volume : Measure (Torus L)).map Sum.inl := by
    unfold A
    rw [Measure.map_map hf (hMk none)]
    rfl
  have hSome (c : C) (d : Bool) : (A (some (c, d))).map f =
      (volume : Measure (Torus M)).map (auxiliaryPoint c d) := by
    unfold A
    rw [Measure.map_map hf (hMk (some (c, d)))]
    rfl
  change (∑ s, A s).map f = _
  rw [Fintype.sum_option, Measure.map_add _ _ hf, hNone, Measure.map_finset_sum' hf.aemeasurable,
    Fintype.sum_prod_type, pointVolume]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [Fintype.sum_bool, hSome, hSome]
  ac_rfl

variable {ι : Type*} [Fintype ι]

/-- Pointwise species packaging also preserves volume on the full labelled wave. -/
theorem measurePreserving_outputPointOfSpecies_pi :
    MeasurePreserving (fun z : ι → TaggedPoint ↦ fun a ↦ outputPointOfSpecies L M (z a))
      (Measure.pi (fun _ : ι ↦ exchangeSpeciesSumMeasure SpeciesVolume))
      (Measure.pi (fun _ : ι ↦ pointVolume C L M)) :=
  measurePreserving_pi _ _ (fun _ ↦ measurePreserving_outputPointOfSpecies)

/-- Native output waves in the tagged coordinates used for occupation reblocking. -/
def outputTagging : Lp ℂ 2 (Measure.pi (fun _ : ι ↦ pointVolume C L M)) →ₗᵢ[ℂ]
    Lp ℂ 2 (Measure.pi (fun _ : ι ↦ exchangeSpeciesSumMeasure SpeciesVolume)) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ measurePreserving_outputPointOfSpecies_pi

/-- Native and species-packaged waves have identical labelled permutation symmetry. -/
theorem outputTagging_preserves_symmetry
    (U : Lp ℂ 2 (Measure.pi (fun _ : ι ↦ pointVolume C L M)))
    (hU : ∀ σ : Equiv.Perm ι, ∀ᵐ z ∂(Measure.pi (fun _ : ι ↦ pointVolume C L M)), U (z ∘ σ) = U z) :
    ∀ σ : Equiv.Perm ι, ∀ᵐ z ∂(Measure.pi (fun _ : ι ↦ exchangeSpeciesSumMeasure SpeciesVolume)),
      outputTagging U (z ∘ σ) = outputTagging U z := by
  intro σ
  let f (z : ι → TaggedPoint) := fun a ↦ outputPointOfSpecies L M (z a)
  have hf := measurePreserving_outputPointOfSpecies_pi (C := C) (L := L) (M := M) (ι := ι)
  have hπ : MeasurePreserving (fun z : ι → TaggedPoint ↦ z ∘ σ)
      (Measure.pi (fun _ : ι ↦ exchangeSpeciesSumMeasure SpeciesVolume))
      (Measure.pi (fun _ : ι ↦ exchangeSpeciesSumMeasure SpeciesVolume)) :=
    (measurePreserving_piCongrLeft (fun _ : ι ↦ exchangeSpeciesSumMeasure SpeciesVolume) σ).symm _
  have h := Lp.coeFn_compMeasurePreserving U hf
  filter_upwards [h, hπ.quasiMeasurePreserving.ae h, hf.quasiMeasurePreserving.ae (hU σ)] with z hz hσ hSym
  change outputTagging U (z ∘ σ) = U (f z ∘ σ) at hσ
  change outputTagging U z = U (f z) at hz
  exact hσ.trans (hSym.trans hz.symm)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
