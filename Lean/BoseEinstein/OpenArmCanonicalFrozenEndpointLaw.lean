import BoseEinstein.OpenArmCanonicalFrozenMarkPrior

/-! # Integrating the surviving paths of the canonical terminal branch -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

private theorem compProd_withDensity_map_fst_lintegral {Z A : Type*}
    [MeasurableSpace Z] [MeasurableSpace A] (ν : Measure Z) [SFinite ν]
    (K : Kernel Z A) [IsSFiniteKernel K] {w : Z × A → ℝ≥0∞} (hw : Measurable w) :
    ((ν ⊗ₘ K).withDensity w).map Prod.fst =
      ν.withDensity (fun z ↦ ∫⁻ a, w (z, a) ∂K z) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hW : Measurable (fun z ↦ ∫⁻ a, w (z, a) ∂K z) := hw.lintegral_kernel_prod_right'
  have hF : Measurable (fun p : Z × A ↦ f p.1) := hf.comp measurable_fst
  rw [lintegral_map hf measurable_fst,
    lintegral_withDensity_eq_lintegral_mul _ hw hF, lintegral_withDensity_eq_lintegral_mul _ hW hf,
    Measure.lintegral_compProd (hw.mul hF)]
  apply lintegral_congr
  intro z
  have hwz : Measurable (fun a : A ↦ w (z, a)) := hw.comp measurable_prodMk_left
  change (∫⁻ a, w (z, a) * f z ∂K z) = (∫⁻ a, w (z, a) ∂K z) * f z
  exact lintegral_mul_const _ hwz

private theorem map_restrict_weighted_terminal_mark_prior
    (b : Box) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
    (valid : Set (SubperiodOuterRecord b × (FrozenArm F → CanonicalSubperiodLift b)))
    (hValid : MeasurableSet valid)
    {B : SubperiodOuterRecord b × (FrozenArm F → CanonicalSubperiodLift b) → ℝ≥0∞}
    (hB : Measurable B)
    (K : Kernel (SubperiodOuterRecord b × (FrozenArm F → CanonicalSubperiodLift b))
      (RemainingArm F → CanonicalSubperiodLift b)) [IsSFiniteKernel K]
    {J : (SubperiodOuterRecord b × (FrozenArm F → CanonicalSubperiodLift b)) ×
      (RemainingArm F → CanonicalSubperiodLift b) → ℝ≥0∞} (hJ : Measurable J) :
    let record := subperiodOuterRecordLaw b l ⊗ₘ
      openArmProductKernel (fun j : FrozenArm F ↦ canonicalSubperiodLiftKernel b hr τ σ j.val)
    let split := splitCanonicalSubperiodFrozenMarks b F
    ((((record.restrict valid).withDensity B) ⊗ₘ K).withDensity J).map (split ∘ Prod.fst) =
      ((canonicalSubperiodFrozenMarkPrior b l hr τ σ F).prod volume).withDensity
        ((valid.indicator (fun z ↦ B z * ∫⁻ y, J (z, y) ∂K z)) ∘ split.symm) := by
  intro record split
  have := subperiodOuterRecordLaw_isFinite b hl
  have : SFinite record := by unfold record; infer_instance
  have hMean : Measurable (fun z ↦ ∫⁻ y, J (z, y) ∂K z) := hJ.lintegral_kernel_prod_right'
  let d := valid.indicator (fun z ↦ B z * ∫⁻ y, J (z, y) ∂K z)
  have hd : Measurable d := (hB.mul hMean).indicator hValid
  have hPull : (d ∘ split.symm) ∘ split = d := by funext z; simp
  rw [← Measure.map_map split.measurable measurable_fst,
    compProd_withDensity_map_fst_lintegral _ K hJ, ← withDensity_mul _ hB hMean,
    ← withDensity_indicator hValid]
  change (record.withDensity d).map split = _
  rw [← hPull]
  exact map_withDensity_comp_of_preserving
    (measurePreserving_splitCanonicalSubperiodFrozenMarks b hl hr τ σ F) (hd.comp split.symm.measurable)

set_option maxHeartbeats 2800000 in
/-- Terminal path weight integrated at the random exterior and all mark
positions. No measure on the frozen record is replaced by a point mass. The
integral is over the remaining individually tested and weighted lifted arms. -/
theorem map_restrict_canonicalSubperiodDynamicFreeze_marks
    (b : Box) (v : Interaction) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) (radius regularity clearance : ℝ)
    (anchorCap visitorCap : ℕ)
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (fill : CanonicalSubperiodLift b) {S F : Finset (Fin b.particles)} (hFS : F ⊆ S) :
    let D := canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
    let G := D.dynamicGeometry baseline
    let assign := subperiodCanonicalAssignment τ σ
    let κ := canonicalSubperiodLiftKernel b hr τ σ
    let read (_ : Fin b.particles × Fin 2) (_ : SubperiodOuterRecord b) (a : CanonicalSubperiodLift b) :=
      openArmPinnedSamplePath b.side r a.2
    let factor (d : Fin 2) := (subperiodArmPieces F d (assign d) read
      (fun _ ↦ (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd.snd)).factor
        subperiodArmInterval v r
    let w (j : RemainingArm F) (q : (SubperiodOuterRecord b × (FrozenArm F → CanonicalSubperiodLift b)) ×
        CanonicalSubperiodLift b) :=
      factor 0 (.inr (.inl j)) q.1 (fun _ ↦ q.2) * factor 1 (.inr (.inl j)) q.1 (fun _ ↦ q.2)
    let heat := subperiodOuterHeat b l r τ σ
    let W (p : SubperiodOuterRecord b × ((Fin b.particles × Fin 2) → CanonicalSubperiodLift b)) :=
      heat p.1 * subperiodFreezeWeight assign read (subperiodOuterExterior b) v l r p
    let B (z : SubperiodOuterRecord b × (FrozenArm F → CanonicalSubperiodLift b)) :=
      (heat z.1 * (interactionPathWeight b v l (subperiodOuterExterior b z.1 0) *
        interactionPathWeight b v l (subperiodOuterExterior b z.1 1))) *
        (factor 0 (.inl ()) z (fun _ ↦ fill) * factor 1 (.inl ()) z (fun _ ↦ fill))
    let J (q : (SubperiodOuterRecord b × (FrozenArm F → CanonicalSubperiodLift b)) ×
        (RemainingArm F → CanonicalSubperiodLift b)) :=
      (∏ e, factor 0 (.inr (.inr e)) q.1 q.2) * ∏ e, factor 1 (.inr (.inr e)) q.1 q.2
    let ν := subperiodOuterRecordLaw b l
    let live : Kernel (SubperiodOuterRecord b × (FrozenArm F → CanonicalSubperiodLift b))
        (RemainingArm F → CanonicalSubperiodLift b) :=
      (openArmProductKernel (fun j : RemainingArm F ↦ κ j.val)).comap Prod.fst measurable_fst
    let P (z : SubperiodOuterRecord b × (FrozenArm F → CanonicalSubperiodLift b)) :=
      ((univ.pi (G.allowedArms S F D.markPosition fill z)).indicator
        (fun a ↦ (∏ j, w j (z, a j)) * J (z, a)))
    let split := splitCanonicalSubperiodFrozenMarks b F
    (((ν ⊗ₘ openArmProductKernel κ).withDensity W).restrict {p | G.terminalSet S D.markPosition p = F}).map
        (split ∘ Prod.fst ∘ exposeFrozenArmArray F) =
      ((canonicalSubperiodFrozenMarkPrior b l hr τ σ F).prod volume).withDensity
        (((G.validRecords S F D.markPosition fill).indicator
          (fun z ↦ B z * ∫⁻ y, P z y ∂live z)) ∘ split.symm) := by
  intro D G assign κ read factor w heat W B J ν live P split
  let Z := SubperiodOuterRecord b × (FrozenArm F → CanonicalSubperiodLift b)
  let Y := RemainingArm F → CanonicalSubperiodLift b
  let valid := G.validRecords S F D.markPosition fill
  let allowed := G.allowedArms S F D.markPosition fill
  let H (p : Z × Y) := (univ.pi (allowed p.1)).indicator (fun a ↦ ∏ j, w j (p.1, a j)) p.2
  let K := live.withDensity fun z y ↦ H (z, y)
  have hRead (j : Fin b.particles × Fin 2) :
      Measurable (fun p : SubperiodOuterRecord b × CanonicalSubperiodLift b ↦ read j p.1 p.2) :=
    (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd.snd
  have hMeas (d : Fin 2) (j : Unit ⊕ (RemainingArm F ⊕ Sym2 (RemainingArm F))) :
      Measurable (fun q : Z × Y ↦ factor d j q.1 q.2) :=
    (subperiodArmPieces F d (assign d) read hRead).measurable_factor subperiodArmInterval v r j
  have hBound (j : RemainingArm F) (q : Z × CanonicalSubperiodLift b) : w j q ≤ 1 :=
    mul_le_one' ((subperiodArmPieces F 0 (assign 0) read hRead).factor_le_one subperiodArmInterval v r
        (.inr (.inl j)) q.1 (fun _ ↦ q.2))
      ((subperiodArmPieces F 1 (assign 1) read hRead).factor_le_one subperiodArmInterval v r
        (.inr (.inl j)) q.1 (fun _ ↦ q.2))
  have hw (j : RemainingArm F) : Measurable (w j) := by
    let insert (q : Z × CanonicalSubperiodLift b) : Z × Y := (q.1, fun _ ↦ q.2)
    have hm : Measurable insert := measurable_fst.prodMk (Measurable.of_eval fun _ ↦ measurable_snd)
    have hArm (d : Fin 2) :
        Measurable (fun q : Z × CanonicalSubperiodLift b ↦ factor d (.inr (.inl j)) q.1 (fun _ ↦ q.2)) := by
      change Measurable ((fun q : Z × Y ↦ factor d (.inr (.inl j)) q.1 q.2) ∘ insert)
      exact (hMeas d (.inr (.inl j))).comp hm
    exact (hArm 0).mul (hArm 1)
  have hB : Measurable B := by
    have hExt (d : Fin 2) :
        Measurable (fun z : Z ↦ interactionPathWeight b v l (subperiodOuterExterior b z.1 d)) :=
      (measurable_interactionPathWeight b v l).comp ((measurable_pi_apply d).comp
        ((measurable_subperiodOuterExterior b).comp measurable_fst))
    let insert (z : Z) : Z × Y := (z, fun _ ↦ fill)
    have hInsert : Measurable insert := measurable_id.prodMk measurable_const
    have hFrozen (d : Fin 2) : Measurable (fun z : Z ↦ factor d (.inl ()) z (fun _ ↦ fill)) := by
      change Measurable ((fun q : Z × Y ↦ factor d (.inl ()) q.1 q.2) ∘ insert)
      exact (hMeas d (.inl ())).comp hInsert
    have hHeat : Measurable (fun z : Z ↦ heat z.1) :=
      (measurable_subperiodOuterHeat b l r τ σ).comp measurable_fst
    exact ((hHeat.mul ((hExt 0).mul (hExt 1)))).mul ((hFrozen 0).mul (hFrozen 1))
  have hJ : Measurable J := (Finset.measurable_prod _ (fun e _ ↦ hMeas 0 (.inr (.inr e)))).mul
    (Finset.measurable_prod _ (fun e _ ↦ hMeas 1 (.inr (.inr e))))
  have hAllowed (j : RemainingArm F) :
      MeasurableSet {p : Z × CanonicalSubperiodLift b | p.2 ∈ allowed p.1 j} :=
    G.measurableSet_recordedSectionArmAllowed S F D.markPosition D.measurable_markPositions fill j
  have hValid : MeasurableSet valid :=
    G.measurableSet_recordedSectionValid S F D.markPosition D.measurable_markPositions fill
  have hH : Measurable H := by
    let T : Set (Z × Y) := {p | p.2 ∈ univ.pi (allowed p.1)}
    have hT : MeasurableSet T := by
      have hEq : T = ⋂ j, (fun q : Z × Y ↦ (q.1, q.2 j)) ⁻¹'
          {p : Z × CanonicalSubperiodLift b | p.2 ∈ allowed p.1 j} := by
        ext q
        simp only [T, mem_ofPred_eq, mem_iInter, mem_preimage]
        exact mem_univ_pi
      rw [hEq]
      exact MeasurableSet.iInter fun j ↦ (measurable_fst.prodMk
        ((measurable_pi_apply j).comp measurable_snd)) (hAllowed j)
    have hm : Measurable (fun p : Z × Y ↦ ∏ j, w j (p.1, p.2 j)) :=
      Finset.measurable_prod _ (fun j _ ↦ (hw j).comp (measurable_fst.prodMk
        ((measurable_pi_apply j).comp measurable_snd)))
    exact hm.indicator hT
  have : IsMarkovKernel live := by unfold live; infer_instance
  have : IsFiniteKernel K := by
    unfold K
    apply Kernel.isFiniteKernel_withDensity_of_bounded _ ENNReal.one_ne_top
    intro z y
    exact (indicator_le_self' (fun _ _ ↦ bot_le) y).trans (Finset.prod_le_one fun j _ ↦ hBound j (z, y j))
  have hSlice := map_restrict_canonicalSubperiodDynamicFreeze b v hl hr τ σ radius regularity
    clearance anchorCap visitorCap baseline fill hFS
  change ((((ν ⊗ₘ openArmProductKernel κ).withDensity W).restrict
    {p | G.terminalSet S D.markPosition p = F}).map (exposeFrozenArmArray F)) =
      ((((ν ⊗ₘ openArmProductKernel (fun j : FrozenArm F ↦ κ j.val)).restrict valid).withDensity B)
        ⊗ₘ K).withDensity J at hSlice
  change ((((ν ⊗ₘ openArmProductKernel κ).withDensity W).restrict
    {p | G.terminalSet S D.markPosition p = F}).map ((split ∘ Prod.fst) ∘ exposeFrozenArmArray F)) = _
  rw [← Measure.map_map (split.measurable.comp measurable_fst) (exposeFrozenArmArray F).measurable, hSlice,
    map_restrict_weighted_terminal_mark_prior b hl hr τ σ F valid hValid hB K hJ]
  congr 1
  funext p
  let z := split.symm p
  have hMoment : (∫⁻ y, J (z, y) ∂K z) = ∫⁻ y, P z y ∂live z := by
    have hK : K z = (live z).withDensity (fun y ↦ H (z, y)) :=
      Kernel.withDensity_apply live (f := fun z y ↦ H (z, y)) hH z
    have hHz : Measurable (fun y ↦ H (z, y)) := hH.comp measurable_prodMk_left
    have hJz : Measurable (fun y ↦ J (z, y)) := hJ.comp measurable_prodMk_left
    rw [hK, lintegral_withDensity_eq_lintegral_mul _ hHz hJz]
    apply lintegral_congr
    intro y
    change (univ.pi (allowed z)).indicator (fun a ↦ ∏ j, w j (z, a j)) y * J (z, y) =
      (univ.pi (allowed z)).indicator (fun a ↦ (∏ j, w j (z, a j)) * J (z, a)) y
    by_cases hy : y ∈ univ.pi (allowed z)
    · rw [indicator_of_mem hy, indicator_of_mem hy]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]
  change valid.indicator (fun z ↦ B z * ∫⁻ y, J (z, y) ∂K z) z =
    valid.indicator (fun z ↦ B z * ∫⁻ y, P z y ∂live z) z
  by_cases hz : z ∈ valid
  · rw [indicator_of_mem hz, indicator_of_mem hz, hMoment]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz]

end
end BoseEinstein
