import BoseEinstein.CanonicalSubperiodTerminalNativeSampler

/-! # Exact bind of the measured native endpoint sampler -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal Classical

open private isProbabilityMeasure_pairNameLaw const_prod_comp_measure nativePairSource_sFinite
  from BoseEinstein.CanonicalSubperiodTerminalNativeSampler

noncomputable section

variable (b : Box) (j : CanonicalSubperiodPairStratum b)

local notation "F" => Subtype.val (Sigma.fst (Sigma.fst j))
local notation "s" => Sigma.snd (Sigma.fst j)
local notation "D" => subperiodSplitRecordedMarkSet b F s
local notation "τ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd j))
local notation "σ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd (Sigma.snd j)))
local notation "π" => Sigma.snd (Sigma.snd (Sigma.snd j))
local notation "Anchor" => CanonicalSubperiodPairAnchor b j
local notation "Names" => (CanonicalFreeMarks D ≃ Anchor)
local notation "Pos" => Torus b.side
local notation "Paired" => CanonicalSubperiodPairFibre b j
local notation "Ω" => SubperiodRemainder b
local notation "E[" c "]" => CanonicalSubperiodPairCellFibre b j c
local notation "split[" c "]" => canonicalSubperiodPairCellSplit b j c
local notation "initial" => canonicalRepresentativeFreeAnchors D τ
local notation "nameLaw" => (Fintype.card Names : ℝ≥0∞)⁻¹ • (Measure.count : Measure Names)


local instance nativeSamplerBindEquivMeasurableSpace {A B : Type} : MeasurableSpace (A ≃ B) := ⊤
local instance nativeSamplerBindEquivMeasurableSingleton {A B : Type} : MeasurableSingletonClass (A ≃ B) := ⟨fun _ ↦ trivial⟩

variable (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "ν[" q "]" => canonicalSubperiodPairFibreMeasure b v l hr radius regularity clearance
  anchorCap visitorCap baseline fill q j
local notation "weight" => canonicalSubperiodPairCellEndpointWeight b j v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "intensity" => canonicalSubperiodTerminalCellIntensity v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "marginal" => canonicalSubperiodTerminalCellMarginal v l hr radius regularity clearance
  anchorCap visitorCap baseline fill

local notation "sampler" => canonicalSubperiodPairCellEndpointSampler b j v hr radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 1100000 in
private theorem namedWeightedErase_bind
    {E U N P Y : Type*} [MeasurableSpace E] [MeasurableSpace U] [MeasurableSpace N]
    [MeasurableSpace P] [MeasurableSpace Y]
    (η : Measure E) [SFinite η] (μ : Measure P) [SFinite μ] (ν : Measure N) [SFinite ν]
    (κ : Kernel E U) [IsSFiniteKernel κ] (S : P ≃ᵐ E × U) (hSplit : μ.map S = η ⊗ₘ κ)
    (f : E → ℝ≥0∞) (hf : Measurable f) (erase : N × P → Y) (he : Measurable erase) :
    (((Kernel.const E ν) ×ₖ (Kernel.id ×ₖ κ)).map (erase ∘ Prod.map id S.symm)) ∘ₘ (η.withDensity f) =
      (ν.prod (μ.withDensity (f ∘ Prod.fst ∘ S))).map erase := by
  let read : N × (E × U) → Y := erase ∘ Prod.map id S.symm
  have hRead : Measurable read := he.comp (measurable_id.prodMap S.symm.measurable)
  have hPres : MeasurePreserving (S : P → E × U) μ (μ.map S) := ⟨S.measurable, rfl⟩
  have hTilt := map_withDensity_comp_of_preserving (g := f ∘ (Prod.fst : E × U → E)) hPres
    (hf.comp measurable_fst)
  let M := μ.withDensity (f ∘ Prod.fst ∘ S)
  let ρ := η.withDensity f
  let K := (Kernel.id ×ₖ κ)
  have hJoint : K ∘ₘ ρ = M.map S := calc
    _ = ρ ⊗ₘ κ := (Measure.compProd_eq_comp_prod ρ κ).symm
    _ = (η ⊗ₘ κ).withDensity (f ∘ Prod.fst) := Measure.withDensity_compProd hf
    _ = (μ.map S).withDensity (f ∘ Prod.fst) :=
      congrArg (fun ν' : Measure (E × U) ↦ ν'.withDensity (f ∘ Prod.fst)) hSplit.symm
    _ = M.map S := hTilt.symm
  have hProd : ν.prod (M.map S) = (ν.prod M).map (Prod.map id S) := by
    simpa only [Measure.map_id] using (Measure.map_prod_map ν M measurable_id S.measurable)
  have hReadout : read ∘ Prod.map id S = erase := by
    funext x
    exact congrArg (fun y ↦ erase (x.1, y)) (S.symm_apply_apply x.2)
  change (((Kernel.const E ν) ×ₖ K).map read) ∘ₘ ρ = (ν.prod M).map erase
  calc
    _ = ((((Kernel.const E ν) ×ₖ K) ∘ₘ ρ).map read) := (Measure.map_comp ρ _ hRead).symm
    _ = (ν.prod (K ∘ₘ ρ)).map read := congrArg (Measure.map read) (const_prod_comp_measure ρ ν K)
    _ = (ν.prod (M.map S)).map read := congrArg (fun m ↦ (ν.prod m).map read) hJoint
    _ = ((ν.prod M).map (Prod.map id S)).map read := congrArg (Measure.map read) hProd
    _ = (ν.prod M).map (read ∘ Prod.map id S) :=
      Measure.map_map hRead (measurable_id.prodMap S.measurable)
    _ = (ν.prod M).map erase := congrArg (fun f ↦ (ν.prod M).map f) hReadout

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- Binding the native measured marginal to the physical endpoint sampler
with the literal unary intensity gives the exact canonical cell-orbit law. -/
theorem canonicalSubperiodPairCellEndpointSampler_bind
    (hl : 0 < l) (q : ℝ) {m : ℕ} (hm : 0 < m) (c : CanonicalSubperiodPairCellCode b j m)
    (κ : Kernel E[c] (c.1 → Pos)) [IsMarkovKernel κ]
    (hSplit : ((ν[q]).restrict {p | canonicalSubperiodPairCellCode b j hm p = c}).map split[c] =
      marginal q hm ⟨j, c⟩ ⊗ₘ κ)
    (site : Child m) {denom : ℝ} (hD : 0 ≤ denom) (Q : Set Pos) (fallback : Ω) :
    sampler hm c κ site denom Q fallback ∘ₘ
      (marginal q hm ⟨j, c⟩).withDensity (fun e ↦ ENNReal.ofReal (intensity hm ⟨j, c⟩ site denom Q e)) =
    canonicalSubperiodPairTerminalCellOrbitMeasure b j v l hr radius regularity clearance anchorCap visitorCap
      baseline fill q hm c site denom Q := by
  let M := (ν[q]).restrict {p | canonicalSubperiodPairCellCode b j hm p = c}
  let η := marginal q hm ⟨j, c⟩
  let w (a : c.1) := weight hm c a site denom Q
  let K := canonicalSubperiodPairCellLabelKernel b j c κ
  have hw (a : c.1) : Measurable (w a) :=
    measurable_canonicalSubperiodPairCellEndpointWeight b j v hr radius regularity clearance anchorCap visitorCap
      baseline fill hm c a site denom Q
  have hw₀ (a : c.1) (e : E[c]) : 0 ≤ w a e :=
    canonicalSubperiodPairCellEndpointWeight_nonneg b j v hr radius regularity clearance anchorCap visitorCap
      baseline fill hm c a site hD Q e
  change deletionEndpointSampler K _ w hw ∘ₘ
    η.withDensity (fun e ↦ ENNReal.ofReal (deletionLabelWeight w e)) = _
  rw [deletionEndpointSampler_comp_withDensity η K _ w hw hw₀]
  apply Finset.sum_congr rfl
  intro a _
  have : IsProbabilityMeasure (nameLaw) := isProbabilityMeasure_pairNameLaw b j
  have : SFinite ν[q] := nativePairSource_sFinite b j v l hr radius regularity clearance anchorCap visitorCap
    baseline fill hl q
  have : SFinite M := by unfold M; infer_instance
  have : SFinite η := inferInstanceAs (SFinite (M.map (canonicalSubperiodPairCellRead b j c)))
  let ψ (x : Names × Paired) := canonicalSubperiodPairNamedErase b F s τ σ π x.1 a.val x.2
  let f (e : E[c]) := ENNReal.ofReal (w a e)
  let g (p : Paired) := canonicalSubperiodPairTerminalUnaryWeight b F s τ σ v hr radius regularity clearance
    anchorCap visitorCap baseline fill π initial a.val site (torusMeshWidth b.side m) denom Q p
  have hMeas : Measurable ψ := measurable_from_prod_countable_right fun n ↦
    measurable_canonicalSubperiodPairNamedErase b F s τ σ π n a.val
  have hf : Measurable f := (hw a).ennreal_ofReal
  have hConj : M.withDensity (f ∘ Prod.fst ∘ split[c]) = M.withDensity g := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := ν[q]) (measurableSet_canonicalSubperiodPairCellCode_eq b j hm c)] with p hp
    exact (canonicalSubperiodPairTerminalUnaryWeight_eq_cellEndpointWeight b j v hr radius regularity clearance
      anchorCap visitorCap baseline fill hm c a p hp site denom Q).symm
  exact (namedWeightedErase_bind η M (nameLaw) κ split[c] hSplit f hf ψ hMeas).trans
    (congrArg (fun μ ↦ ((nameLaw).prod μ).map ψ) hConj)

end
end BoseEinstein
