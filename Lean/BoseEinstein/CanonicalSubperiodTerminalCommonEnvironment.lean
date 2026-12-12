import BoseEinstein.OpenArmCanonicalSubperiodCellGibbs
import BoseEinstein.DeletionTransportEndpointSampler

/-! # The common exterior of the retained terminal labels -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open scoped ENNReal MeasureTheory Classical

noncomputable section

private theorem gibbsKernel_exists_markov_version
    {E X : Type*} [MeasurableSpace E] [MeasurableSpace X]
    (ν : Measure E) [SFinite ν] (μ : Measure X) [SFinite μ] (x₀ : X)
    {G : E × X → ℝ} (hG : Measurable G) (hG₀ : ∀ p, 0 ≤ G p)
    (hMarg : (ν ⊗ₘ deletionExteriorConditional μ G).map Prod.fst = ν) :
    ∃ κ : Kernel E X, IsMarkovKernel κ ∧
      κ =ᵐ[ν] deletionExteriorConditional μ G := by
  let A : Set E := {e | 0 < ∫ x, G (e, x) ∂μ}
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const hG.stronglyMeasurable.integral_prod_right'.measurable
  let K := deletionExteriorConditional μ G
  have hzero (e : E) (he : e ∈ Aᶜ) : K e univ = 0 := by
    have hZ : (∫ x, G (e, x) ∂μ) = 0 :=
      le_antisymm (le_of_not_gt he) (integral_nonneg fun x ↦ hG₀ (e, x))
    simp [K, deletionExteriorConditional_apply μ hG, deletionNormalizedDensity, hZ]
  have hNull : ν Aᶜ = 0 := by
    rw [← hMarg, Measure.map_apply measurable_fst hA.compl,
      show Prod.fst ⁻¹' Aᶜ = Aᶜ ×ˢ (univ : Set X) by ext; simp,
      Measure.compProd_apply_prod hA.compl MeasurableSet.univ]
    exact (setLIntegral_congr_fun hA.compl hzero).trans (by simp)
  let κ := Kernel.piecewise hA K (Kernel.const E (Measure.dirac x₀))
  refine ⟨κ, ⟨fun e ↦ ⟨?_⟩⟩, ?_⟩
  · rw [Kernel.piecewise_apply]
    by_cases he : e ∈ A
    · rw [ite_eq_left he]
      exact deletionExteriorConditional_apply_univ μ hG hG₀ he
    · simp [he]
  · filter_upwards [show ∀ᵐ e ∂ν, e ∈ A from ae_iff.mpr hNull] with e he
    rw [Kernel.piecewise_apply, ite_eq_left he]

private theorem measurable_exterior_gibbs_product
    {E X J : Type*} [MeasurableSpace E] [MeasurableSpace X] [Fintype J] [DecidableEq J]
    (g : E → J → X → ℝ) (h : X → X → ℝ)
    (hg : ∀ i, Measurable (fun p : E × X ↦ g p.1 i p.2))
    (hh : Measurable (Function.uncurry h)) :
    Measurable (fun p : E × (J → X) ↦ deletionPositionGibbsWeight
      (Finset.univ.filter fun e : J × J ↦ e.1 ≠ e.2) (g p.1) h p.2) := by
  have hPos (i : J) : Measurable (fun p : E × (J → X) ↦ p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact (Finset.measurable_prod _ fun i _ ↦ (hg i).comp (measurable_fst.prodMk (hPos i))).mul
    (Finset.measurable_prod _ fun e _ ↦ hh.comp ((hPos e.1).prodMk (hPos e.2)))

variable (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "Pos" => Torus b.side
local notation "I" => {i : Fin b.particles // i ∉ F}
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "E[" R "]" => Obs × ({i : I // i ∉ R} → Pos)
local notation "bad" => fun x y ↦ torusDistance b.side x y ≤ clearance
local notation "cellUnary" => canonicalSubperiodCellUnary b v hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "summand" => canonicalSubperiodClosedSelectionSummand b v l hr τ σ F radius regularity
  clearance anchorCap visitorCap baseline fill

/-- The actual selected closed law restricted to a fixed assignment of mark cells. -/
def canonicalSubperiodCommonCellLaw (q : ℝ) (s : RemainingArm F → Bool) (cells : I → Set Pos) :
    Measure (Obs × (I → Pos)) :=
  (summand q s).restrict {p | ∀ i, p.2 i ∈ cells i}

/-- The physical paired unary with the recorded outside positions held fixed. -/
def canonicalSubperiodCommonUnary (cells : I → Set Pos) (R : Finset I) (i : R)
    (e : E[R]) : Pos → ℝ :=
  deletionRetainedPositionUnary R bad (cellUnary cells e.1) e.2 i

local notation "commonUnary" => canonicalSubperiodCommonUnary b v hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 1100000 in
private theorem commonUnary_nonneg (cells : I → Set Pos) (R : Finset I) (i : R)
    (e : E[R]) (x : Pos) : 0 ≤ commonUnary cells R i e x := by
  unfold canonicalSubperiodCommonUnary deletionRetainedPositionUnary canonicalSubperiodCellUnary
    canonicalSubperiodRetainedUnary
  exact indicator_nonneg (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ indicator_nonneg
    (fun _ _ ↦ ENNReal.toReal_nonneg) _) _) _

set_option synthInstance.maxHeartbeats 150000 in
private theorem commonCellLaw_sFinite (hl : 0 < l) (q : ℝ) (s : RemainingArm F → Bool)
    (cells : I → Set Pos) :
    SFinite (canonicalSubperiodCommonCellLaw b v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill q s cells) := by
  have : IsFiniteMeasure (subperiodMarkExteriorPrior b l) := subperiodMarkExteriorPrior_isFinite b hl
  have : IsFiniteMeasure (canonicalSubperiodFrozenMarkPrior b l hr τ σ F) := by
    unfold canonicalSubperiodFrozenMarkPrior
    infer_instance
  let μ := (canonicalSubperiodFrozenMarkPrior b l hr τ σ F).prod (volume : Measure (I → Pos))
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  let M := canonicalSubperiodClosedSelectionSummand b v l hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill q s
  have : SFinite M := by
    change SFinite (μ.withDensity _)
    exact Measure.withDensity.instSFinite
  change SFinite (M.restrict _)
  infer_instance

private theorem measurable_commonUnary (cells : I → Set Pos) (hCell : ∀ i, MeasurableSet (cells i))
    (R : Finset I) (i : R) :
    Measurable (fun p : E[R] × Pos ↦ commonUnary cells R i p.1 p.2) := by
  have hBad : MeasurableSet {p : Pos × Pos | bad p.1 p.2} :=
    measurableSet_le (continuous_torusDistance b.side).measurable measurable_const
  have hOut (j : {i : I // i ∉ R}) : Measurable (fun p : E[R] × Pos ↦ p.1.2 j) :=
    (measurable_pi_apply j).comp measurable_fst.snd
  have hMask : MeasurableSet {p : E[R] × Pos | p.2 ∈ deletionRetainedPositionMask R bad p.1.2} := by
    have hEq : {p : E[R] × Pos | p.2 ∈ deletionRetainedPositionMask R bad p.1.2} =
        ⋂ j : {i : I // i ∉ R}, ((fun p ↦ (p.2, p.1.2 j)) ⁻¹' {z : Pos × Pos | bad z.1 z.2})ᶜ ∩
          ((fun p ↦ (p.1.2 j, p.2)) ⁻¹' {z : Pos × Pos | bad z.1 z.2})ᶜ := by
      ext p
      simp [deletionRetainedPositionMask]
    rw [hEq]
    exact MeasurableSet.iInter fun j ↦ ((measurable_snd.prodMk (hOut j)) hBad).compl.inter
      (((hOut j).prodMk measurable_snd) hBad).compl
  exact (((measurable_canonicalSubperiodRetainedUnary b v hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill i).comp (measurable_fst.fst.prodMk measurable_snd)).indicator
      (measurable_snd (hCell i))).indicator hMask

set_option maxHeartbeats 3000000 in
/-- The actual pre-deletion cell law disintegrates over one exterior for every
eligible retained label. The conditional retained-position kernel agrees with
the physical Gibbs section almost everywhere under the exterior marginal. -/
theorem canonicalSubperiodCommonCellLaw_disintegrates
    (hl : 0 < l) (hSide : r ≤ b.side.val ^ 2) (q : ℝ) (s : RemainingArm F → Bool)
    (cells : I → Set Pos) (hCell : ∀ i, MeasurableSet (cells i)) (R : Finset I)
    (hFree : R ⊆ Finset.univ.filter (fun i ↦ ∀ j : RemainingArm F,
      canonicalSubperiodRemainingPair b F j = i → s j = false)) :
    let T := splitOpenArmRecordedPositions (Z := Obs) (X := Pos) R
    let P := canonicalSubperiodCommonCellLaw b v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill q s cells
    let ν := P.map (Prod.fst ∘ T)
    let G := fun p : E[R] × (R → Pos) ↦
      deletionRetainedPositionWeight R bad (cellUnary cells p.1.1) (p.1.2, p.2)
    ∃ κ : Kernel E[R] (R → Pos), IsMarkovKernel κ ∧
      (κ =ᵐ[ν] deletionExteriorConditional volume G) ∧ P.map T = ν ⊗ₘ κ := by
  intro T P ν G
  have hRaw : P.map T = ν ⊗ₘ deletionExteriorConditional volume G :=
    canonicalSubperiodClosedSelectionSummand_cells_retainedGibbs b v l hr τ σ F radius regularity
      clearance anchorCap visitorCap baseline fill hl hSide q s cells hCell R hFree
  have hMarg : (ν ⊗ₘ deletionExteriorConditional volume G).map Prod.fst = ν := by
    rw [← hRaw, Measure.map_map measurable_fst T.measurable]
  have : SFinite P := commonCellLaw_sFinite b v l hr τ σ F radius regularity clearance anchorCap
    visitorCap baseline fill hl q s cells
  have : SFinite ν := by unfold ν; infer_instance
  have hBad : MeasurableSet {p : Pos × Pos | bad p.1 p.2} :=
    measurableSet_le (continuous_torusDistance b.side).measurable measurable_const
  let H (x y : Pos) : ℝ := if bad x y then 0 else 1
  have hH : Measurable (Function.uncurry H) := measurable_const.piecewise hBad measurable_const
  have hH₀ (x y : Pos) : 0 ≤ H x y := by unfold H; split <;> norm_num
  have hG₀ (p : E[R] × (R → Pos)) : 0 ≤ G p :=
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ commonUnary_nonneg b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill cells R i p.1 (p.2 i))
      (Finset.prod_nonneg fun e _ ↦ hH₀ (p.2 e.1) (p.2 e.2))
  have hG : Measurable G := measurable_exterior_gibbs_product
    (fun e i ↦ commonUnary cells R i e) H
    (measurable_commonUnary b v hr τ σ F radius regularity clearance anchorCap visitorCap baseline fill
      cells hCell R) hH
  obtain ⟨κ, hκ, hAE⟩ := gibbsKernel_exists_markov_version ν (volume : Measure (R → Pos))
    (fun _ ↦ (0 : Pos)) hG hG₀ hMarg
  let := hκ
  exact ⟨κ, hκ, hAE, hRaw.trans (Measure.compProd_congr hAE.symm)⟩

/-- The endpoint intensity is the normalized physical one-body mass of the
endpoint cell, restricted to the measured labels allowed by the exterior. -/
def canonicalSubperiodCommonLabelWeight (cells : I → Set Pos) (R : Finset I)
    (B : R → Set E[R]) (D : ℝ) (Q : Set Pos) (i : R) (e : E[R]) : ℝ :=
  (B i).indicator (fun z ↦
    (∫ x in Q, deletionNormalizedDensity volume (commonUnary cells R i z) x) / D) e

local notation "labelWeight" => canonicalSubperiodCommonLabelWeight b v hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill

private theorem measurable_commonLabelWeight
    (cells : I → Set Pos) (hCell : ∀ i, MeasurableSet (cells i)) (R : Finset I)
    (B : R → Set E[R]) (hB : ∀ i, MeasurableSet (B i)) (D : ℝ) (Q : Set Pos) (i : R) :
    Measurable (labelWeight cells R B D Q i) := by
  have hg := measurable_commonUnary b v hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill cells hCell R i
  have hNorm : Measurable (fun p : E[R] × Pos ↦
      deletionNormalizedDensity volume (commonUnary cells R i p.1) p.2) := by
    exact hg.div (hg.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_fst)
  exact ((hNorm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict Q)).measurable.div_const D).indicator
    (hB i)

private theorem commonLabelWeight_nonneg
    (cells : I → Set Pos) (R : Finset I) (B : R → Set E[R]) {D : ℝ} (hD : 0 ≤ D)
    (Q : Set Pos) (i : R) (e : E[R]) :
    0 ≤ labelWeight cells R B D Q i e :=
  indicator_nonneg (fun z _ ↦ div_nonneg (integral_nonneg fun x ↦ div_nonneg
    (commonUnary_nonneg b v hr τ σ F radius regularity clearance anchorCap visitorCap baseline fill cells R i z x)
    (integral_nonneg fun y ↦ commonUnary_nonneg b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill cells R i z y)) hD) e

set_option maxHeartbeats 1300000 in
/-- Tilting the common physical environment by the sum of the one-body
endpoint weights and then sampling a label gives exactly the sum of the
unconditioned selected label laws tilted by their own endpoint weights.
A readout may erase the chosen position and retain a measured tag. -/
theorem canonicalSubperiodCommonCellLaw_endpointSampler
    (hl : 0 < l) (hSide : r ≤ b.side.val ^ 2) (q : ℝ) (s : RemainingArm F → Bool)
    (cells : I → Set Pos) (hCell : ∀ i, MeasurableSet (cells i)) (R : Finset I)
    (hFree : R ⊆ Finset.univ.filter (fun i ↦ ∀ j : RemainingArm F,
      canonicalSubperiodRemainingPair b F j = i → s j = false))
    (B : R → Set E[R]) (hB : ∀ i, MeasurableSet (B i)) {D : ℝ} (hD : 0 ≤ D) (Q : Set Pos)
    {Y : Type*} [MeasurableSpace Y] (y₀ : Y)
    (readout : R → (Obs × (I → Pos)) → Y) (hRead : ∀ i, Measurable (readout i)) :
    let T := splitOpenArmRecordedPositions (Z := Obs) (X := Pos) R
    let P := canonicalSubperiodCommonCellLaw b v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill q s cells
    let ν := P.map (Prod.fst ∘ T)
    let w := labelWeight cells R B D Q
    ∃ K : Kernel E[R] Y, IsMarkovKernel K ∧
      K ∘ₘ ν.withDensity (fun e ↦ ENNReal.ofReal (deletionLabelWeight w e)) =
        ∑ i : R, (P.withDensity (fun p ↦ ENNReal.ofReal (w i (T p).1))).map (readout i) := by
  intro T P ν w
  obtain ⟨κ, hκ, _, hJoint⟩ := canonicalSubperiodCommonCellLaw_disintegrates b v l hr τ σ F radius
    regularity clearance anchorCap visitorCap baseline fill hl hSide q s cells hCell R hFree
  let := hκ
  let K (i : R) : Kernel E[R] Y := (Kernel.id ×ₖ κ).map (readout i ∘ T.symm)
  have hK (i : R) : IsMarkovKernel (K i) :=
    Kernel.IsMarkovKernel.map _ ((hRead i).comp T.symm.measurable)
  let fallback := Kernel.const E[R] (Measure.dirac y₀)
  let hw := measurable_commonLabelWeight b v hr τ σ F radius regularity clearance anchorCap visitorCap
    baseline fill cells hCell R B hB D Q
  have hw₀ := commonLabelWeight_nonneg b v hr τ σ F radius regularity clearance anchorCap visitorCap
    baseline fill cells R B hD Q
  refine ⟨deletionEndpointSampler K fallback w hw,
    isMarkovKernel_deletionEndpointSampler K fallback w hw hw₀, ?_⟩
  rw [deletionEndpointSampler_comp_withDensity ν K fallback w hw hw₀]
  apply Finset.sum_congr rfl
  intro i _
  have : SFinite P := commonCellLaw_sFinite b v l hr τ σ F radius regularity clearance anchorCap
    visitorCap baseline fill hl q s cells
  have : SFinite ν := by unfold ν; infer_instance
  have hf : Measurable (fun e ↦ ENNReal.ofReal (w i e)) := (hw i).ennreal_ofReal
  have hφ := (hRead i).comp T.symm.measurable
  change (Kernel.id ×ₖ κ).map (readout i ∘ T.symm) ∘ₘ _ = _
  rw [← Measure.map_comp _ _ hφ, ← Measure.compProd_eq_comp_prod,
    Measure.withDensity_compProd hf, ← hJoint]
  have hTilt : (P.withDensity (fun p ↦ ENNReal.ofReal (w i (T p).1))).map T =
      (P.map T).withDensity (fun p ↦ ENNReal.ofReal (w i p.1)) :=
    map_withDensity_comp_of_preserving ⟨T.measurable, rfl⟩ (hf.comp measurable_fst)
  rw [← hTilt, Measure.map_map hφ T.measurable]
  congr 1
  funext p
  simp

end
end BoseEinstein
