import BoseEinstein.WarmTransportCrossedOrbitReadout
import BoseEinstein.WarmTransportOrderedRouteGeometry
import BoseEinstein.DeletionTransportUniformNameTV

/-! The physical route comparison survives the exact uniform original-name assignments. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

variable {b : Box} {T : Temperature} {k m : ℕ} (p : WholePeriodCanonicalRawBranch b T k)
  (a : p.Left) (c : p.Right)

local notation "D" => p.recorded
local notation "τ" => Sigma.fst p
local notation "σ" => Sigma.fst (Sigma.snd p)
local notation "K" => canonicalFreeAssignmentPairNames D τ σ
local notation "In" => CanonicalAvailableAnchors D τ
local notation "Out" => CanonicalAvailableAnchors D σ
local notation "Free" => CanonicalFreeMarks D
local notation "s" => p.crossedStitch a c
local notation "t" => p.crossedTag a c
local notation "F" => OpenArmWholePeriodStitch.FreeRootTag.frozen (t)
local notation "active" => p.warmTransportCrossedFreeMark a c
local notation "X" => Torus b.side
local notation "Obs" => p.WarmTransportCrossedRecordedExterior a c
local notation "marks[" route "]" => Function.Embedding.trans route active
local notation "R[" route "]" => OpenArmWholePeriodStitch.warmTransportOrderedRouteComplement (s) (t) marks[route]
local notation "remain[" j "]" => OpenArmWholePeriodStitch.RootRemovedFreezeRecord (s) F (active j)
local notation "Fibre" => WarmTransportCrossedEndpointAssignments D τ σ
local notation "named" => p.warmTransportCrossedNamedRemainder a c

private theorem signed_map_comp {U V W : Type*} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    (P : SignedMeasure U) {f : U → V} {g : V → W} (hf : Measurable f) (hg : Measurable g) :
    (P.map f).map g = P.map (g ∘ f) := by
  ext S hS
  rw [VectorMeasure.map_apply _ hg hS, VectorMeasure.map_apply _ hf (hg hS),
    VectorMeasure.map_apply _ (hg.comp hf) hS]
  rfl

private theorem signed_totalVariation_map_le {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (P : SignedMeasure U) {f : U → V} (hf : Measurable f) :
    SignedMeasure.totalVariation (P.map f) univ ≤ P.totalVariation univ := by
  rw [SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation]
  calc
    _ ≤ (P.variation.map f) univ := VectorMeasure.variation_map_le _
    _ = _ := by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ]

private theorem nonempty_warmTransportCrossedEndpointAssignments (j : In) (cross : In ≃ Out) (deleted : Free) :
    Nonempty (Fibre cross j deleted) := by
  let e := canonicalRepresentativeFreeAnchors D τ
  let n := e.trans (Equiv.swap (e deleted) j)
  have h : n.symm j = deleted := n.symm_apply_eq.mpr (by
    change j = Equiv.swap (e deleted) j (e deleted)
    exact (Equiv.swap_apply_left _ _).symm)
  refine ⟨⟨(K).symm (cross, n), ?_⟩⟩
  rw [(K).apply_symm_apply]
  exact ⟨rfl, h⟩

set_option maxHeartbeats 1500000 in
/-- Comparing the two physical remainders bounds the original-name law
after uniformly counting all actual crossed assignments at fixed deleted name. -/
theorem warmTransportCrossedNamedRemainder_totalVariation_le
    (route : Fin (m + 1) ↪ In) (cross : In ≃ Out) (deleted : Free)
    (P : SignedMeasure remain[route 0]) (Q : SignedMeasure remain[route (Fin.last m)])
    {ε : ℝ≥0∞} (hClose : (P - Q.map
      (show remain[route (Fin.last m)] → remain[route 0] from (R[route]).symm)).totalVariation univ ≤ ε) :
    let A := Fibre cross (route 0) deleted
    let B := Fibre cross (route (Fin.last m)) deleted
    let P' : SignedMeasure (Obs × ({i : Free // i ≠ deleted} → X)) :=
      (Fintype.card A : ℝ)⁻¹ • ∑ n : A, P.map (named cross (route 0) deleted n)
    let Q' : SignedMeasure (Obs × ({i : Free // i ≠ deleted} → X)) :=
      (Fintype.card B : ℝ)⁻¹ • ∑ n : B, Q.map (named cross (route (Fin.last m)) deleted n)
    (P' - Q').totalVariation univ ≤ ε := by
  intro A B P' Q'
  let _ : Nonempty A := p.nonempty_warmTransportCrossedEndpointAssignments (route 0) cross deleted
  let e := warmTransportCrossedEndpointAssignments D τ σ route deleted cross
  let p₁ (n : A) : SignedMeasure (Obs × ({i : Free // i ≠ deleted} → X)) :=
    P.map (named cross (route 0) deleted n)
  let p₂ (n : A) : SignedMeasure (Obs × ({i : Free // i ≠ deleted} → X)) :=
    Q.map (named cross (route (Fin.last m)) deleted (e n))
  let bwd : remain[route (Fin.last m)] → remain[route 0] := (R[route]).symm
  have hbwd : Measurable bwd := (R[route]).symm.measurable
  have hQ : Q' = (Fintype.card A : ℝ)⁻¹ • ∑ n, p₂ n := by
    dsimp only [Q']
    rw [Fintype.card_congr e, ← e.sum_comp]
  have hEach (n : A) : (p₁ n - p₂ n).totalVariation univ ≤ ε := by
    let f := named cross (route 0) deleted n
    let g := named cross (route (Fin.last m)) deleted (e n)
    have hf := p.measurable_warmTransportCrossedNamedRemainder a c cross (route 0) deleted n
    have hfg : f ∘ (R[route]).symm = g := by
      funext y
      obtain ⟨z, rfl⟩ := (R[route]).surjective y
      exact (congrArg f ((R[route]).symm_apply_apply z)).trans
        (p.warmTransportCrossedNamedRemainder_routeComplement a c route cross deleted n z).symm
    have hP : p₁ n - p₂ n = (P - Q.map bwd).map f := by
      have hMap := (VectorMeasure.mapGm f : SignedMeasure remain[route 0] →+
        SignedMeasure (Obs × ({i : Free // i ≠ deleted} → X))).map_sub P (Q.map bwd)
      change _ = P.map f - (Q.map bwd).map f at hMap
      erw [signed_map_comp _ hbwd hf, hfg] at hMap
      exact hMap.symm
    rw [hP]
    exact (signed_totalVariation_map_le _ hf).trans hClose
  rw [hQ]
  exact deletionUniformSignedName_totalVariation_le p₁ p₂ hEach

/-- The named warm remainder retains the original deleted name as a tag,
and the complete surviving record with all other free names. -/
abbrev WarmTransportCrossedNamedRemainders :=
  Σ deleted : Free, Obs × ({i : Free // i ≠ deleted} → X)

local notation "Names" => p.WarmTransportCrossedNamedRemainders a c

instance : MeasurableSpace Names :=
  @Sigma.instMeasurableSpace Free (fun deleted ↦ Obs × ({i : Free // i ≠ deleted} → X))
    (fun _ ↦ inferInstance)

/-- Uniform counting first chooses the deleted original name and then
the remaining original assignment within the physical crossing. -/
def warmTransportCrossedUniformNamedRemainder (cross : In ≃ Out) (j : In)
    (P : SignedMeasure remain[j]) : SignedMeasure Names :=
  (Fintype.card Free : ℝ)⁻¹ • ∑ deleted : Free,
    let A := Fibre cross j deleted
    let P' : SignedMeasure (Obs × ({i : Free // i ≠ deleted} → X)) :=
      (Fintype.card A : ℝ)⁻¹ • ∑ n : A, P.map (named cross j deleted n)
    P'.map (Sigma.mk deleted : _ → Names)

set_option maxHeartbeats 1750000 in
/-- Uniformly assigning the original deleted name as well gives the
same total variation bound, retaining that name as an observable tag. -/
theorem warmTransportCrossedNamedRemainder_uniform_totalVariation_le
    (route : Fin (m + 1) ↪ In) (cross : In ≃ Out)
    (P : SignedMeasure remain[route 0]) (Q : SignedMeasure remain[route (Fin.last m)])
    {ε : ℝ≥0∞} (hClose : (P - Q.map
      (show remain[route (Fin.last m)] → remain[route 0] from (R[route]).symm)).totalVariation univ ≤ ε) :
    let namedType := fun deleted : Free ↦ Obs × ({i : Free // i ≠ deleted} → X)
    letI (deleted : Free) : MeasurableSpace (namedType deleted) :=
      inferInstanceAs (MeasurableSpace (Obs × ({i : Free // i ≠ deleted} → X)))
    let firstName := fun deleted : Free ↦
      let A := Fibre cross (route 0) deleted
      let P' : SignedMeasure (namedType deleted) :=
        (Fintype.card A : ℝ)⁻¹ • ∑ n : A, P.map (named cross (route 0) deleted n)
      P'.map (Sigma.mk deleted : namedType deleted → Σ i, namedType i)
    let lastName := fun deleted : Free ↦
      let B := Fibre cross (route (Fin.last m)) deleted
      let Q' : SignedMeasure (namedType deleted) :=
        (Fintype.card B : ℝ)⁻¹ • ∑ n : B, Q.map (named cross (route (Fin.last m)) deleted n)
      Q'.map (Sigma.mk deleted : namedType deleted → Σ i, namedType i)
    SignedMeasure.totalVariation
      (((Fintype.card Free : ℝ)⁻¹ • ∑ n, firstName n) -
        ((Fintype.card Free : ℝ)⁻¹ • ∑ n, lastName n)) univ ≤ ε := by
  intro namedType firstName lastName
  let _ (deleted : Free) : MeasurableSpace (namedType deleted) :=
    inferInstanceAs (MeasurableSpace (Obs × ({i : Free // i ≠ deleted} → X)))
  let _ : Nonempty Free := ⟨(canonicalRepresentativeFreeAnchors D τ).symm (route 0)⟩
  apply deletionUniformSignedName_totalVariation_le firstName lastName
  intro deleted
  let e : namedType deleted → Σ i, namedType i := Sigma.mk deleted
  have he : Measurable e := (measurableEmbedding_deletionSigmaMk deleted).measurable
  let A := Fibre cross (route 0) deleted
  let B := Fibre cross (route (Fin.last m)) deleted
  let P' : SignedMeasure (namedType deleted) :=
    (Fintype.card A : ℝ)⁻¹ • ∑ n : A, P.map (named cross (route 0) deleted n)
  let Q' : SignedMeasure (namedType deleted) :=
    (Fintype.card B : ℝ)⁻¹ • ∑ n : B, Q.map (named cross (route (Fin.last m)) deleted n)
  have hDiff := (VectorMeasure.mapGm e : SignedMeasure (namedType deleted) →+
    SignedMeasure (Σ i, namedType i)).map_sub P' Q'
  change (P' - Q').map e = firstName deleted - lastName deleted at hDiff
  rw [← hDiff]
  exact (signed_totalVariation_map_le _ he).trans
    (p.warmTransportCrossedNamedRemainder_totalVariation_le a c route cross deleted P Q hClose)

/-- The original-name measure is quantitatively stable under matching the
physical survivors of the two endpoints. -/
theorem warmTransportCrossedUniformNamedRemainder_totalVariation_le
    (route : Fin (m + 1) ↪ In) (cross : In ≃ Out)
    (P : SignedMeasure remain[route 0]) (Q : SignedMeasure remain[route (Fin.last m)])
    {ε : ℝ≥0∞} (hClose : (P - Q.map
      (show remain[route (Fin.last m)] → remain[route 0] from (R[route]).symm)).totalVariation univ ≤ ε) :
    ((p.warmTransportCrossedUniformNamedRemainder a c cross (route 0) P) -
      (p.warmTransportCrossedUniformNamedRemainder a c cross (route (Fin.last m)) Q)).totalVariation univ ≤ ε :=
  p.warmTransportCrossedNamedRemainder_uniform_totalVariation_le a c route cross P Q hClose

end
end BoseEinstein.WholePeriodCanonicalRawBranch
