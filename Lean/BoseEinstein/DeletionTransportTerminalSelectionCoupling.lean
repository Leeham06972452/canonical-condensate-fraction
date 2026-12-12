import BoseEinstein.GoodSitePathSelectionCoupling
import BoseEinstein.DeletionTransportCanonicalSubperiodSelectionCount

/-! # Selection loss on full physical path events -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal Classical

noncomputable section

private theorem withDensity_finsetSum {Ω K : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Finset K) {w : K → Ω → ℝ≥0∞} (hw : ∀ s ∈ S, Measurable (w s)) :
    μ.withDensity (fun ω ↦ ∑ s ∈ S, w s ω) = ∑ s ∈ S, μ.withDensity (w s) := by
  ext A hA
  rw [withDensity_apply _ hA, Measure.finsetSum_apply, lintegral_finsetSum _ hw]
  simp_rw [withDensity_apply _ hA]

/-- The finite readout coupling retains a readout-measure domination on
the full paths. In particular the candidate tests may inspect the full
trajectories. -/
theorem exists_finiteReadoutCoupling_of_component_le {Ω Y K J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace K] [MeasurableSingletonClass K]
    [Fintype K] (μ : Measure Ω) [IsFiniteMeasure μ] {read : Ω → Y} (hRead : Measurable read)
    (component : K → Measure Y) (hMass : ∑ s, component s = μ.map read)
    (B : J → Finset K) (c : ℝ≥0∞)
    (hLoss : ∀ i, ∑ s ∈ B i, component s ≤ c • μ.map read) :
    ∃ P : Measure (Ω × K), MeasurePreserving Prod.fst P μ ∧
      MeasurePreserving (Prod.map read id) P (∑ s, (component s).map (fun y ↦ (y, s))) ∧
      ∀ i, (P.restrict (Prod.snd ⁻¹' (B i : Set K))).map Prod.fst ≤ c • μ := by
  let ρ := μ.map read
  let w (s : K) := (component s).rnDeriv ρ
  let tag (s : K) (ω : Ω) := (ω, s)
  let P := ∑ s, (μ.withDensity (w s ∘ read)).map (tag s)
  have hLaw : MeasurePreserving read μ ρ := ⟨hRead, rfl⟩
  have hW (s : K) : Measurable (w s) := Measure.measurable_rnDeriv _ _
  have hLe (s : K) : component s ≤ ρ := by
    apply Measure.le_iff.mpr
    intro A _
    change component s A ≤ (μ.map read) A
    rw [← hMass, Measure.finsetSum_apply]
    exact Finset.single_le_sum (f := fun s : K ↦ component s A) (fun _ _ ↦ zero_le) (Finset.mem_univ s)
  have hDensity (s : K) : ρ.withDensity (w s) = component s := by
    let _ := isFiniteMeasure_of_le ρ (hLe s)
    exact Measure.withDensity_rnDeriv_eq (component s) ρ (Measure.absolutelyContinuous_of_le (hLe s))
  have hWS (S : Finset K) : ρ.withDensity (fun y ↦ ∑ s ∈ S, w s y) = ∑ s ∈ S, component s := by
    rw [withDensity_finsetSum ρ _ (fun s _ ↦ hW s)]
    simp_rw [hDensity]
  have hNormalize : (fun y ↦ ∑ s, w s y) =ᵐ[ρ] (1 : Y → ℝ≥0∞) := by
    apply (withDensity_eq_iff_of_sigmaFinite
      (Finset.measurable_fun_sum _ (fun s _ ↦ hW s)).aemeasurable measurable_one.aemeasurable).mp
    rw [withDensity_one, hWS, hMass]
  have hTag (s : K) : Measurable (tag s) := measurable_id.prodMk measurable_const
  have hTagMap (s : K) :
      (μ.withDensity (w s ∘ read)).map (Prod.fst ∘ tag s) = μ.withDensity (w s ∘ read) :=
    Measure.map_id
  refine ⟨P, ⟨measurable_fst, ?_⟩, ⟨hRead.prodMap measurable_id, ?_⟩, ?_⟩
  · unfold P
    rw [Measure.map_finset_sum' measurable_fst.aemeasurable]
    simp_rw [Measure.map_map measurable_fst (hTag _), hTagMap]
    rw [← withDensity_finsetSum μ _ (fun s _ ↦ (hW s).comp hRead)]
    have hOne : (fun ω ↦ ∑ s, w s (read ω)) =ᵐ[μ] (1 : Ω → ℝ≥0∞) :=
      hLaw.quasiMeasurePreserving.ae hNormalize
    change μ.withDensity (fun ω ↦ ∑ s, w s (read ω)) = μ
    rw [withDensity_congr_ae hOne, withDensity_one]
  · have hM : Measurable (Prod.map read (id : K → K)) := hRead.prodMap measurable_id
    unfold P
    rw [Measure.map_finset_sum' hM.aemeasurable]
    apply Finset.sum_congr rfl
    intro s _
    rw [Measure.map_map hM (hTag s)]
    have hIn : Measurable (fun y : Y ↦ (y, s)) := measurable_id.prodMk measurable_const
    rw [show Prod.map read id ∘ tag s = (fun y ↦ (y, s)) ∘ read from rfl,
      ← Measure.map_map hIn hRead, map_withDensity_comp_of_preserving hLaw (hW s), hDensity s]
  · intro i
    have hF : Measurable (fun y ↦ ∑ s ∈ B i, w s y) :=
      Finset.measurable_fun_sum _ fun s _ ↦ hW s
    have hDom : (fun y ↦ ∑ s ∈ B i, w s y) ≤ᵐ[ρ] fun _ ↦ c := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hF fun A hA _ ↦ ?_
      rw [← withDensity_apply _ hA, hWS, lintegral_const, Measure.restrict_apply_univ]
      exact (Measure.le_iff.mp (hLoss i)) A hA
    have hB : MeasurableSet (Prod.snd ⁻¹' ((B i : Finset K) : Set K) : Set (Ω × K)) :=
      measurable_snd ((B i).finite_toSet.measurableSet)
    apply Measure.le_iff.mpr
    intro C hC
    rw [Measure.map_apply measurable_fst hC, Measure.restrict_apply (measurable_fst hC)]
    unfold P
    rw [Measure.finsetSum_apply]
    have hEval (s : K) :
        ((μ.withDensity (w s ∘ read)).map (tag s))
          (Prod.fst ⁻¹' C ∩ Prod.snd ⁻¹' (B i : Set K)) =
          if s ∈ B i then μ.withDensity (w s ∘ read) C else 0 := by
      rw [Measure.map_apply (hTag s) ((measurable_fst hC).inter hB)]
      have he : tag s ⁻¹' (Prod.fst ⁻¹' C ∩ Prod.snd ⁻¹' (B i : Set K)) =
          if s ∈ B i then C else ∅ := by
        ext ω
        by_cases hs : s ∈ B i <;> simp [tag, hs]
      rw [he]
      split <;> simp
    simp_rw [hEval]
    rw [← Finset.sum_filter, Finset.filter_univ_mem, ← Measure.finsetSum_apply,
      ← withDensity_finsetSum μ _ (fun s _ ↦ (hW s).comp hRead), withDensity_apply _ hC]
    change (∫⁻ ω in C, ∑ s ∈ B i, w s (read ω) ∂μ) ≤ c * μ C
    rw [← Measure.restrict_apply_univ (s := C), ← lintegral_const]
    exact lintegral_mono_ae (ae_restrict_of_ae (hLaw.quasiMeasurePreserving.ae hDom))


namespace OpenArmEndpointModel

variable {Ω Z I X V E J : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace X]
  [Fintype V] [DecidableEq V] {A : V → Type*} [∀ v, MeasurableSpace (A v)]

/-- Extend the positive selection to the original paths with a simultaneous
domination for every specified lost-pair event. -/
theorem exists_pathSelectionCoupling_of_selection_le
    (m : Z → OpenArmEndpointModel I X V E A) (ν : Measure (Z × (I → X))) (q : ℝ)
    (base : Z × (I → X) → ℝ≥0∞) (μ : Measure Ω) [IsFiniteMeasure μ]
    {read : Ω → Z × (I → X)} (hRead : Measurable read)
    (B : J → Finset (V → Bool)) (c : ℝ≥0∞) :
    let law := augmentedExteriorMeasure m ν q base
    let forget (p : Z × ((V → Bool) × (I → X))) := (p.1, p.2.2)
    law.map forget = μ.map read →
    (∀ i S, MeasurableSet S →
      law {p | forget p ∈ S ∧ p.2.1 ∈ B i} ≤ c * (μ.map read) S) →
    ∃ P : Measure (Ω × (V → Bool)), MeasurePreserving Prod.fst P μ ∧
      MeasurePreserving (fun p ↦ ((read p.1).1, p.2, (read p.1).2)) P law ∧
      ∀ i, (P.restrict (Prod.snd ⁻¹' (B i : Set (V → Bool)))).map Prod.fst ≤ c • μ := by
  intro law forget hMarginal hLoss
  let C (s : V → Bool) := ν.withDensity (fun p ↦ base p * ENNReal.ofReal ((m p.1).selectionWeight q s p.2))
  let tag (s : V → Bool) (p : Z × (I → X)) := (p.1, s, p.2)
  have hForget : Measurable forget := measurable_fst.prodMk measurable_snd.snd
  have hTag (s : V → Bool) : Measurable (tag s) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hComponent (s : V → Bool) : ((C s).map (tag s)).map forget = C s := by
    rw [Measure.map_map hForget (hTag s)]
    exact Measure.map_id
  have hMass : ∑ s, C s = μ.map read := by
    change (∑ s, (C s).map (tag s)).map forget = μ.map read at hMarginal
    rw [Measure.map_finset_sum' hForget.aemeasurable] at hMarginal
    simpa only [hComponent] using hMarginal
  have hDom (i : J) : ∑ s ∈ B i, C s ≤ c • μ.map read := by
    apply Measure.le_iff.mpr
    intro S hS
    have hBound := hLoss i S hS
    let U := {p | forget p ∈ S ∧ p.2.1 ∈ B i}
    have hU : MeasurableSet U := (hForget hS).inter
      (measurable_snd.fst ((B i).finite_toSet.measurableSet))
    have hEval (s : V → Bool) : ((C s).map (tag s)) U = if s ∈ B i then C s S else 0 := by
      rw [Measure.map_apply (hTag s) hU]
      have he : tag s ⁻¹' U = if s ∈ B i then S else ∅ := by
        ext ω
        by_cases hs : s ∈ B i <;> simp [U, tag, forget, hs]
      rw [he]
      split <;> simp
    change (∑ s, (C s).map (tag s)) U ≤ _ at hBound
    rw [Measure.finsetSum_apply] at hBound
    simpa only [hEval, ← Finset.sum_filter, Finset.filter_univ_mem, Measure.finsetSum_apply,
      Measure.smul_apply, smul_eq_mul] using hBound
  obtain ⟨P, hFst, hLift, hDomP⟩ := exists_finiteReadoutCoupling_of_component_le μ hRead C hMass B c hDom
  let encode (p : (Z × (I → X)) × (V → Bool)) : Z × ((V → Bool) × (I → X)) :=
    (p.1.1, p.2, p.1.2)
  have hEncode : Measurable encode :=
    measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)
  refine ⟨P, hFst, ⟨hEncode.comp hLift.measurable, ?_⟩, hDomP⟩
  change P.map (encode ∘ Prod.map read id) = _
  rw [← Measure.map_map hEncode hLift.measurable, hLift.map_eq,
    Measure.map_finset_sum' hEncode.aemeasurable]
  unfold law augmentedExteriorMeasure
  apply Finset.sum_congr rfl
  intro s _
  have hIn : Measurable (fun y : Z × (I → X) ↦ (y, s)) := measurable_id.prodMk measurable_const
  rw [Measure.map_map hEncode hIn]
  rfl

end OpenArmEndpointModel

open OpenArmFreezeContext
open private canonicalSubperiodLiftedBranchMeasure_isFinite from BoseEinstein.OpenArmCanonicalSubperiodFreezeLoss
open private lossArm notMem_freePairs_iff from BoseEinstein.DeletionTransportCanonicalSubperiodSelectionCount

variable (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "U" => UnfrozenMarkPositions b F
local notation "K" => (RemainingArm F → Bool)
local notation "Lift" => CanonicalSubperiodArmArray b
local notation "D" => canonicalSubperiodFreezeData b t radius regularity clearance anchorCap visitorCap
local notation "model" => canonicalSubperiodCutoffEndpointModel b v ht τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "base[" l "]" => canonicalSubperiodPhysicalEndpointBase b v l ht τ σ Finset.univ F radius regularity
  clearance anchorCap visitorCap baseline fill

set_option maxHeartbeats 1300000 in
/-- Under the exact canonical branch coupling, recording either arm
of a local candidate costs at most six times the selection parameter,
even when the candidate test observes the full trajectory. -/
theorem exists_canonicalSubperiodPathSelectionCoupling_localLoss
    {l : ℝ} (hl : 0 < l) (hRadius : 0 ≤ radius) (hRange : confinementRange v ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : ∀ z u, base[l] (z, u) ≠ 0 → ∀ e ∈ (model z).edges,
      (∫ a, (model z).deficit e (fun j ↦ a j.val) ∂(model z).sample u) ≤ ε) :
    let prior := (canonicalSubperiodFrozenMarkPrior b l ht τ σ F).prod volume
    let μ := (canonicalSubperiodLiftedBranchMeasure b v l ht τ σ).restrict
      {p | ((D).dynamicGeometry baseline).terminalSet Finset.univ (D).markPosition p = F}
    let read := splitCanonicalSubperiodFrozenMarks b F ∘ Prod.fst ∘ exposeFrozenArmArray F
    ∃ P : Measure (Lift × K), MeasurePreserving Prod.fst P μ ∧
      MeasurePreserving (fun p ↦ ((read p.1).1, p.2, (read p.1).2)) P
        (OpenArmEndpointModel.augmentedExteriorMeasure model prior q base[l]) ∧
      ∀ i : Live, (P.restrict {p | p.2 ⟨(i.val, 0), i.property⟩ = true ∨
        p.2 ⟨(i.val, 1), i.property⟩ = true}).map Prod.fst ≤ ENNReal.ofReal (6 * q) • μ := by
  intro prior μ read
  let B (i : Live) := Finset.univ.filter (fun s : K ↦ s (lossArm b F i 0) = true ∨ s (lossArm b F i 1) = true)
  let law := OpenArmEndpointModel.augmentedExteriorMeasure model prior q base[l]
  let forget (p : Obs × (K × U)) := (p.1, p.2.2)
  have hRead : Measurable read := (splitCanonicalSubperiodFrozenMarks b F).measurable.comp
    (measurable_fst.comp (exposeFrozenArmArray F).measurable)
  let _ := canonicalSubperiodLiftedBranchMeasure_isFinite b v hl ht τ σ
  let _ : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure ((canonicalSubperiodLiftedBranchMeasure b v l ht τ σ).restrict _))
  have hMarginal : law.map forget = μ.map read :=
    map_forget_canonicalSubperiodCutoffPositiveRecord b v ht τ σ F radius regularity clearance anchorCap
      visitorCap baseline fill hl hRadius hRange hε hq hq₁ hScale hqSmall hMean
  have hComp (i : Live) (S : Set (Obs × U)) (hS : MeasurableSet S) :
      law {p | forget p ∈ S ∧ p.2.1 ∈ B i} ≤ ENNReal.ofReal (6 * q) * (μ.map read) S := by
    let C (j : Live) := if j = i then S else ∅
    have hC (j : Live) : MeasurableSet (C j) := by
      unfold C
      split
      · exact hS
      · exact MeasurableSet.empty
    have hLocalized := lintegral_canonicalSubperiodLocalSelectionLoss_le b v ht τ σ F radius regularity
      clearance anchorCap visitorCap baseline fill hl hRadius hRange hε hq hq₁ hScale hqSmall hMean C hC
    change (∫⁻ p, ∑ j, {p | forget p ∈ C j ∧ j ∉ (model p.1).freePairs p.2.1}.indicator
      (fun _ ↦ (1 : ℝ≥0∞)) p ∂law) ≤
      ENNReal.ofReal (6 * q) * ∫⁻ p, ∑ j, (C j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (read p) ∂μ at hLocalized
    let L : Set (Obs × (K × U)) := {p | forget p ∈ S ∧ p.2.1 ∈ B i}
    have hL (p : Obs × (K × U)) :
        (∑ j, {p | forget p ∈ C j ∧ j ∉ (model p.1).freePairs p.2.1}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) p) = L.indicator (fun _ ↦ 1) p := by
      have hEq (j : Live) :
          {p | forget p ∈ C j ∧ j ∉ (model p.1).freePairs p.2.1}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) p = if j = i then L.indicator (fun _ ↦ 1) p else 0 := by
        by_cases hj : j = i
        · subst j
          have hE : {p | forget p ∈ C i ∧ i ∉ (model p.1).freePairs p.2.1} = L := by
            ext p
            simp only [L, C, B, ite_eq_left rfl, mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
            exact and_congr_right (fun _ ↦ notMem_freePairs_iff b v ht τ σ F radius regularity clearance
              anchorCap visitorCap baseline fill p.1 p.2.1 i)
          simp [hE]
        · simp [C, hj]
      simp_rw [hEq]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hR (p : Lift) : (∑ j, (C j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (read p)) =
        S.indicator (fun _ ↦ 1) (read p) := by
      have hEq (j : Live) :
          (C j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (read p) =
            if j = i then S.indicator (fun _ ↦ 1) (read p) else 0 := by
        by_cases hj : j = i <;> simp [C, hj]
      simp_rw [hEq]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [hL, hR] at hLocalized
    have hLm : MeasurableSet L :=
      ((measurable_fst.prodMk measurable_snd.snd) hS).inter
        (measurable_snd.fst ((B i).finite_toSet.measurableSet))
    rw [lintegral_indicator hLm, setLIntegral_one,
      ← lintegral_map (measurable_const.indicator hS) hRead, lintegral_indicator hS,
      setLIntegral_one] at hLocalized
    exact hLocalized
  obtain ⟨P, hFst, hLaw, hDom⟩ := OpenArmEndpointModel.exists_pathSelectionCoupling_of_selection_le
    model prior q base[l] μ hRead B (ENNReal.ofReal (6 * q)) hMarginal hComp
  refine ⟨P, hFst, hLaw, fun i ↦ ?_⟩
  change (P.restrict {p | p.2 (lossArm b F i 0) = true ∨ p.2 (lossArm b F i 1) = true}).map
    Prod.fst ≤ ENNReal.ofReal (6 * q) • μ
  simpa only [preimage, Finset.mem_coe, B, Finset.mem_filter, Finset.mem_univ, true_and] using hDom i

/-- Sum the full-path domination over all local candidates. The candidate
set may vary with the label and use the unobserved trajectories. -/
theorem lintegral_fullPathSelectionCount_le {Ω Selection I : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Selection] [Fintype I]
    (μ : Measure Ω) (P : Measure (Ω × Selection)) (c : ℝ≥0∞) (B : I → Set Selection)
    (hB : ∀ i, MeasurableSet (B i))
    (hDom : ∀ i, (P.restrict (Prod.snd ⁻¹' (B i))).map Prod.fst ≤ c • μ)
    (C : I → Set Ω) (hC : ∀ i, MeasurableSet (C i)) :
    (∫⁻ p, ∑ i, {p | p.1 ∈ C i ∧ p.2 ∈ B i}.indicator
      (fun _ ↦ (1 : ℝ≥0∞)) p ∂P) ≤
      c * ∫⁻ p, ∑ i, (C i).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂μ := by
  have hM (i : I) : MeasurableSet {p : Ω × Selection | p.1 ∈ C i ∧ p.2 ∈ B i} :=
    (measurable_fst (hC i)).inter (measurable_snd (hB i))
  rw [lintegral_finsetSum _ (fun i _ ↦ measurable_const.indicator (hM i)),
    lintegral_finsetSum _ (fun i _ ↦ measurable_const.indicator (hC i)), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [lintegral_indicator (hM i), lintegral_indicator (hC i), setLIntegral_one, setLIntegral_one]
  have h := (Measure.le_iff.mp (hDom i)) (C i) (hC i)
  rw [Measure.map_apply measurable_fst (hC i), Measure.restrict_apply (measurable_fst (hC i))] at h
  exact h

end
end BoseEinstein
