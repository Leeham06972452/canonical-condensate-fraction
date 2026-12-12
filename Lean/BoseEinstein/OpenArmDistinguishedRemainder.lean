import BoseEinstein.CanonicalDeletionEndpointMeasure
import BoseEinstein.DeletionTransportSiteFubini
import BoseEinstein.OpenArmReconstruction

/-! # The common remainder measure of a distinguished closed mark -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {Ω M X : Type*} [Fintype M] [DecidableEq M] [MeasurableSpace Ω] [MeasurableSpace X]

/-- Forget the distinguished mark position while preserving the recorded data
and the positions indexed by all the other free names. -/
def openArmDistinguishedRemainder (m : M) (p : Ω × (M → X)) :
    Ω × ({j : M // j ≠ m} → X) :=
  (p.1, fun j ↦ p.2 j.val)

omit [Fintype M] in
private theorem deletionSiteSplit_symm_eq_restoreFreeMark (m : M) (z : {j : M // j ≠ m} → X) (x : X) :
    (deletionSiteSplit (X := X) m).symm (z, x) = restoreFreeMark m z x := by
  funext j
  change deletionSiteInsert m z x j = restoreFreeMark m z x j
  by_cases hj : j = m
  · subst j
    simp
  · rw [deletionSiteInsert_of_ne _ _ _ hj]
    exact (restoreFreeMark_other m z x ⟨j, hj⟩).symm

/-- In the named closed law, restricting the distinguished mark to a terminal
region, dividing by the region's reference mass, and deleting the mark yields
the terminal-averaged density on the common remainder space. -/
theorem map_openArmDistinguishedRemainder_eq_terminalMeasure
    (τ : Measure Ω) [SFinite τ] (μ : Measure X) [IsFiniteMeasure μ] (m : M)
    {T : Set X} (hT : MeasurableSet T) {f : Ω × (M → X) → ℝ≥0∞} (hf : Measurable f) :
    let source := (τ.prod (Measure.pi (fun _ : M ↦ μ))).withDensity f
    let κ := τ.prod (Measure.pi (fun _ : {j : M // j ≠ m} ↦ μ))
    (((μ T)⁻¹ • source.restrict {p | p.2 m ∈ T}).map (openArmDistinguishedRemainder m)) =
      κ.withDensity (fun p ↦ ∫⁻ x, f (p.1, restoreFreeMark m p.2 x) ∂terminalEndpointMeasure μ T) := by
  intro source κ
  let R := {j : M // j ≠ m} → X
  let ρ := Measure.pi (fun _ : {j : M // j ≠ m} ↦ μ)
  let π := Measure.pi (fun _ : M ↦ μ)
  let e := deletionSiteSplit (X := X) m
  let split : (Ω × (M → X)) ≃ᵐ ((Ω × R) × X) :=
    ((MeasurableEquiv.refl Ω).prodCongr e).trans MeasurableEquiv.prodAssoc.symm
  have hSplit : MeasurePreserving split (τ.prod π) (κ.prod μ) :=
    ((measurePreserving_prodAssoc τ ρ μ).symm MeasurableEquiv.prodAssoc).comp
      ((MeasurePreserving.id τ).prod (measurePreserving_deletionSiteSplit μ m))
  let g (p : (Ω × R) × X) := f (p.1.1, restoreFreeMark m p.1.2 p.2)
  have hG : g = f ∘ split.symm := by
    funext p
    change f (p.1.1, restoreFreeMark m p.1.2 p.2) = f (p.1.1, e.symm (p.1.2, p.2))
    rw [deletionSiteSplit_symm_eq_restoreFreeMark]
  have hg : Measurable g := hG.symm ▸ hf.comp split.symm.measurable
  have hPull : f = g ∘ split := by rw [hG]; funext p; simp
  have hSource : source.map split = (κ.prod μ).withDensity g := by
    change ((τ.prod π).withDensity f).map split = _
    rw [hPull]
    exact map_withDensity_comp_of_preserving hSplit hg
  let T' : Set ((Ω × R) × X) := univ ×ˢ T
  have hT' : MeasurableSet T' := MeasurableSet.univ.prod hT
  have hPre : {p : Ω × (M → X) | p.2 m ∈ T} = split ⁻¹' T' := by
    ext p
    change p.2 m ∈ T ↔ (p.1, fun j : {j : M // j ≠ m} ↦ p.2 j.val) ∈ univ ∧ p.2 m ∈ T
    simp
  have hMap : openArmDistinguishedRemainder (Ω := Ω) (X := X) m = Prod.fst ∘ split := rfl
  rw [hMap, ← Measure.map_map measurable_fst split.measurable, Measure.map_smul _ split.measurable.aemeasurable,
    hPre, ← Measure.restrict_map split.measurable hT', hSource, restrict_withDensity hT']
  unfold T'
  rw [← Measure.prod_restrict, Measure.restrict_univ, ← withDensity_smul_measure,
    ← Measure.prod_smul_right]
  exact map_fst_withDensity_prod hg

end
end BoseEinstein
