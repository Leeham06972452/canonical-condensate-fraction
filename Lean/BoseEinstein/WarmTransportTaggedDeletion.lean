import BoseEinstein.WarmTransportTaggedDeletionMeasurable

/-! Terminal restriction and tagged deletion of the selected warm whole-period records. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private lintegral_wholePeriodCanonicalRemainderReference
  from BoseEinstein.OpenArmWholePeriodCanonicalRemainder

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
  (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "Tag" => WholePeriodCanonicalRecordTag b T k
local notation "Rem" => WholePeriodCanonicalRemainder b T k
local notation "Z[" i "]" => WholePeriodCanonicalRemainderFibre b T k i
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k
local notation "prior" => fun (i : Tag) ↦ OpenArmWholePeriodStitch.rootRemovedFreezeRecordMeasure
  (WholePeriodCanonicalRawBranch.stitch (rep i))
  (OpenArmWholePeriodStitch.FreeRootTag.frozen (WholePeriodCanonicalRawBranch.tag (rep i)))
  (OpenArmWholePeriodStitch.FreeRootTag.root (WholePeriodCanonicalRawBranch.tag (rep i)))
local notation "profile" => wholePeriodCanonicalTerminalProfile b T k v r reg clearance cap visitors

variable {b T k} (j : WholePeriodCanonicalRawBranch b T k) (a : j.Left) (c : j.Right)

local notation "s" => j.stitch
local notation "t" => j.tag
local notation "F" => OpenArmWholePeriodStitch.FreeRootTag.frozen (t)
local notation "D" => j.recorded
local notation "hFree" => OpenArmWholePeriodStitch.active_of_not_mem_recordedNames (s) (t)
local notation "hFrozen" => OpenArmWholePeriodStitch.mem_recordedNames_of_frozen (s) (t)
local notation "hSelected" => OpenArmWholePeriodStitch.mem_recordedNames_of_selected (s) (t)
local notation "fill" => OpenArmWholePeriodStitch.canonicalFreezeFill (s) (OpenArmWholePeriodStitch.FreeRootTag.root (t))
local notation "s'" => j.crossedStitch a c
local notation "t'" => j.crossedTag a c
local notation "F'" => OpenArmWholePeriodStitch.FreeRootTag.frozen (t')
local notation "Z" => OpenArmWholePeriodStitch.OpenRootFreezeRecord (s) (OpenArmWholePeriodStitch.FreeRootTag.root (t)) F
local notation "Closed" => OpenArmWholePeriodStitch.PhysicalFreezeBranchRecord (s') F'
local notation "E" => OpenArmWholePeriodStitch.canonicalFibreRootRemovedFreezeRecordEquiv
  (s) D a c hFree (OpenArmWholePeriodStitch.FreeRootTag.root (t)) F
local notation "split" => OpenArmWholePeriodStitch.splitRootFreezeRecord
  (s') F' (OpenArmWholePeriodStitch.FreeRootTag.root (t'))
local notation "W" => OpenArmWholePeriodStitch.canonicalFibreOpenPositiveWeight (s) D (t) hFree hFrozen hSelected a c
  v r reg clearance cap visitors fill
local notation "ν" => OpenArmWholePeriodStitch.rootRemovedFreezeRecordMeasure (s) F
  (OpenArmWholePeriodStitch.FreeRootTag.root (t))

private def wholePeriodCanonicalSplitTerminalRecord : Closed ≃ᵐ Z × X :=
  (split).trans ((E).symm.prodCongr (MeasurableEquiv.refl X))

local notation "splitRelink" => wholePeriodCanonicalSplitTerminalRecord j a c
local notation "closedPrior" => OpenArmWholePeriodStitch.liftedExteriorMeasure (s') ⊗ₘ
  openArmProductKernel (fun i : FrozenArm F' ↦ OpenArmWholePeriodStitch.liftedFreezeArmKernel (s') (Subtype.val i))

private theorem warm_sFinite_of_finite {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] :
    SFinite μ := by
  let _ : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite _
  infer_instance

private theorem warm_measurePreserving_prod_volume {Y₁ Y₂ Y₃ : Type*}
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] [MeasurableSpace Y₃]
    {μ₁ : Measure Y₁} {μ₂ : Measure Y₂} {μ₃ : Measure Y₃} {e : Y₁ → Y₂}
    (h₁ : SFinite μ₁) (h₃ : SFinite μ₃) (hE : MeasurePreserving e μ₁ μ₂) :
    MeasurePreserving (Prod.map e id) (μ₁.prod μ₃) (μ₂.prod μ₃) := by
  let _ : SFinite μ₁ := h₁
  let _ : SFinite μ₃ := h₃
  exact hE.prod (MeasurePreserving.id μ₃)

set_option maxHeartbeats 900000 in
private theorem measurePreserving_wholePeriodCanonicalSplitTerminalRecord :
    MeasurePreserving splitRelink closedPrior ((ν).prod volume) := by
  let ν' := (s').rootRemovedFreezeRecordMeasure F' (t').root
  let _ : IsFiniteMeasure ν' := by unfold ν'; infer_instance
  have hFinite : SFinite ν' := warm_sFinite_of_finite ν'
  have hE : MeasurePreserving E ν ν' :=
    (s).measurePreserving_canonicalFibreRootRemovedFreezeRecordEquiv D a c hFree (t).root F hFrozen
  have hSplit : MeasurePreserving split closedPrior (ν'.prod volume) :=
    (s').measurePreserving_splitRootFreezeRecord F' (t').root (t').root_unfrozen
  have hProd := warm_measurePreserving_prod_volume hFinite (inferInstance : SFinite (volume : Measure X)) hE.symm
  exact hProd.comp hSplit

/-- The fixed positive selection on a crossed physical frozen record,
with the distinguished position still present. -/
def wholePeriodCanonicalTerminalSelectedRecord (q : ℝ) : Measure Closed :=
  (closedPrior).withDensity (fun p ↦ let z := split p
    (s').openRootPositiveBranchWeight t' v z.2 z.2 r reg clearance cap visitors fill q (t').selection z.1)

local notation "selectedRecord" => wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors j a c
local notation "keep" => wholePeriodCanonicalRetainedRootSet b T k r j a c

/-- Restrict the distinguished position and the physical anchor home, then
erase the position and return the rest in representative coordinates. -/
def wholePeriodCanonicalTerminalDeletionSummand (q : ℝ) (home U : Set X) : Measure Z :=
  ((selectedRecord q).restrict {p | (splitRelink p).1 ∈ keep home ∧ (splitRelink p).2 ∈ U}).map
    (Prod.fst ∘ splitRelink)

set_option maxHeartbeats 1400000 in
/-- On the actual crossed record, deletion integrates out exactly the
distinguished coordinate. The reindexing transports the unchanged removed
record back to the same canonical representative. -/
theorem wholePeriodCanonicalTerminalDeletionSummand_eq_withDensity (q : ℝ) (home U : Set X)
    (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    wholePeriodCanonicalTerminalDeletionSummand v r reg clearance cap visitors j a c q home U =
      (ν).withDensity (fun z ↦ ∫⁻ x in U, (keep home).indicator (W q x x) z) := by
  let f (p : Z × X) := W q p.2 p.2 p.1
  let A := keep home ×ˢ U
  have hKeep : MeasurableSet (keep home) := measurableSet_wholePeriodCanonicalRetainedRootSet b T k r j a c home hHome
  have hA : MeasurableSet A := hKeep.prod hU
  have hf : Measurable f := (s).measurable_canonicalFibreOpenPositiveWeight_diagonal (t) D hFree hFrozen hSelected
    a c v r reg clearance cap visitors fill q
  have hWeight : (fun p : Closed ↦ let z := split p
      (s').openRootPositiveBranchWeight t' v z.2 z.2 r reg clearance cap visitors fill q (t').selection z.1) =
      f ∘ splitRelink := by
    funext p
    change _ = (s').openRootPositiveBranchWeight t' v (split p).2 (split p).2 r reg clearance cap visitors
      fill q (t').selection (E ((E).symm (split p).1))
    exact congrArg (fun z ↦ (s').openRootPositiveBranchWeight t' v (split p).2 (split p).2 r reg clearance
      cap visitors fill q (t').selection z) ((E).apply_symm_apply (split p).1).symm
  let _ : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite _
  have hMap := map_withDensity_comp_of_preserving (measurePreserving_wholePeriodCanonicalSplitTerminalRecord j a c)
    (hf.indicator hA)
  change ((((closedPrior).withDensity _).restrict (splitRelink ⁻¹' A)).map (Prod.fst ∘ splitRelink)) = _
  rw [hWeight, restrict_withDensity ((splitRelink).measurable hA), ← withDensity_indicator ((splitRelink).measurable hA),
    ← Measure.map_map measurable_fst (splitRelink).measurable]
  have hPull : (splitRelink ⁻¹' A).indicator (f ∘ splitRelink) = A.indicator f ∘ splitRelink := by
    funext p
    change (splitRelink ⁻¹' A).indicator (f ∘ splitRelink) p = A.indicator f (splitRelink p)
    by_cases hp : splitRelink p ∈ A
    · rw [indicator_of_mem (show p ∈ splitRelink ⁻¹' A from hp), indicator_of_mem hp]
      rfl
    · rw [indicator_of_notMem (show p ∉ splitRelink ⁻¹' A from hp), indicator_of_notMem hp]
  rw [hPull, hMap, map_fst_withDensity_prod (hf.indicator hA)]
  congr 1
  funext z
  rw [← lintegral_indicator hU]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ U <;> by_cases hz : z ∈ keep home <;> simp [A, hx, hz, f]

variable (b T k)

local notation "ci" => wholePeriodCanonicalRecordRepresentative b T k

/-- The selected physical terminal deletion measure with the original
partition, permutation, and distinguished-mark weights. -/
def wholePeriodCanonicalTerminalDeletion (α q : ℝ) (home U : Set X) : Measure Rem :=
  wholePeriodCanonicalNormalization b v T • ∑ i : Tag,
    wholePeriodCanonicalMarkWeight b α (ci i).2.2.1 •
      (∑ a : (ci i).Left, ∑ c : (ci i).Right,
        wholePeriodCanonicalTerminalDeletionSummand v r reg clearance cap visitors (ci i) a c q home U).map (Sigma.mk i)

set_option maxHeartbeats 2600000 in
/-- The exact law of the retained terminal deletion equals the integrated
physical diagonal profile on the canonical remainder reference. -/
theorem wholePeriodCanonicalTerminalDeletion_eq_withDensity (α q : ℝ) (home U : Set X)
    (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    wholePeriodCanonicalTerminalDeletion b T k v r reg clearance cap visitors α q home U =
      (wholePeriodCanonicalRemainderReference b T k v α).withDensity (fun z ↦ ∫⁻ x in U, profile q home x z) := by
  let g (z : Rem) := ∫⁻ x in U, profile q home x z
  have hg : Measurable g :=
    (measurable_wholePeriodCanonicalTerminalProfile_joint b T k v r reg clearance cap visitors q home hHome).lintegral_prod_right'
  ext A hA
  rw [wholePeriodCanonicalTerminalDeletion, Measure.smul_apply, withDensity_apply _ hA, ← lintegral_indicator hA,
    lintegral_wholePeriodCanonicalRemainderReference b T k v α (hg.indicator hA), Measure.finsetSum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let j := ci i
  let e : Z[i] → Rem := Sigma.mk i
  have he : Measurable e := (measurableEmbedding_deletionSigmaMk i).measurable
  let f (a : j.Left) (c : j.Right) (z : Z[i]) (x : X) :=
    (wholePeriodCanonicalRetainedRootSet b T k r j a c home).indicator
      (j.stitch.canonicalFibreOpenPositiveWeight j.recorded j.tag
        (j.stitch.active_of_not_mem_recordedNames j.tag) (j.stitch.mem_recordedNames_of_frozen j.tag)
        (j.stitch.mem_recordedNames_of_selected j.tag) a c v r reg clearance cap visitors
        (j.stitch.canonicalFreezeFill j.tag.root) q x x) z
  have hf (a : j.Left) (c : j.Right) : Measurable (fun p : Z[i] × X ↦ f a c p.1 p.2) := by
    let st := j.stitch
    let tt := j.tag
    let Fmap (p : Z[i] × X) := st.canonicalFibreOpenPositiveWeight j.recorded tt
      (st.active_of_not_mem_recordedNames tt) (st.mem_recordedNames_of_frozen tt) (st.mem_recordedNames_of_selected tt)
      a c v r reg clearance cap visitors (st.canonicalFreezeFill tt.root) q p.2 p.2 p.1
    have h : Measurable Fmap := st.measurable_canonicalFibreOpenPositiveWeight_diagonal tt j.recorded
      (st.active_of_not_mem_recordedNames tt) (st.mem_recordedNames_of_frozen tt) (st.mem_recordedNames_of_selected tt)
      a c v r reg clearance cap visitors (st.canonicalFreezeFill tt.root) q
    let S := wholePeriodCanonicalRetainedRootSet b T k r j a c home
    have heq : (fun p : Z[i] × X ↦ f a c p.1 p.2) = (Prod.fst ⁻¹' S).indicator Fmap := by
      funext p
      by_cases hp : p.1 ∈ S
      · rw [indicator_of_mem (show p ∈ Prod.fst ⁻¹' S from hp)]
        exact indicator_of_mem hp _
      · rw [indicator_of_notMem (show p ∉ Prod.fst ⁻¹' S from hp)]
        exact indicator_of_notMem hp _
    rw [heq]
    exact h.indicator (measurable_fst (measurableSet_wholePeriodCanonicalRetainedRootSet b T k r j a c home hHome))
  have hSum (z : Z[i]) : g (e z) = ∑ a : j.Left, ∑ c : j.Right, ∫⁻ x in U, f a c z x := by
    have hSection (a : j.Left) (c : j.Right) : Measurable (f a c z) := by
      let G (p : Z[i] × X) := f a c p.1 p.2
      let ins (x : X) : Z[i] × X := (z, x)
      have hg : Measurable G := hf a c
      have hi : Measurable ins := measurable_prodMk_left
      change Measurable (G ∘ ins)
      exact hg.comp hi
    change (∫⁻ x in U, ∑ a : j.Left, ∑ c : j.Right, f a c z x) = _
    rw [lintegral_finsetSum _ (fun a _ ↦ Finset.measurable_sum _ (fun c _ ↦ hSection a c))]
    exact Finset.sum_congr rfl fun a _ ↦ lintegral_finsetSum _ (fun c _ ↦ hSection a c)
  rw [Measure.smul_apply, Measure.map_apply he hA]
  congr 1
  change _ = ∫⁻ z, A.indicator g (e z) ∂prior i
  have hPull : (fun z : Z[i] ↦ A.indicator g (e z)) = (e ⁻¹' A).indicator (g ∘ e) := by
    funext z
    simp only [indicator, mem_preimage, Function.comp_apply]
  rw [hPull, lintegral_indicator (he hA), show g ∘ e = _ from funext hSum, Measure.finsetSum_apply,
    lintegral_finsetSum _ (fun a _ ↦ Finset.measurable_sum _ (fun c _ ↦ (hf a c).lintegral_prod_right'))]
  apply Finset.sum_congr rfl
  intro a _
  rw [Measure.finsetSum_apply, lintegral_finsetSum _ (fun c _ ↦ (hf a c).lintegral_prod_right')]
  apply Finset.sum_congr rfl
  intro c _
  rw [wholePeriodCanonicalTerminalDeletionSummand_eq_withDensity v r reg clearance cap visitors j a c q home U hHome hU,
    withDensity_apply _ (he hA)]

end
end BoseEinstein
