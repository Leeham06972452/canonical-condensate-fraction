import BoseEinstein.CanonicalShortProbeThermalMoment
import BoseEinstein.FreeClosedCycleRootMass
import BoseEinstein.RootedCycleCoordinates

/-! The physical phase marginal and a uniform weighted single-cycle comparison. -/

namespace BoseEinstein

open Classical MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal
open private freePermutationLoopMeasure_empty_univ from BoseEinstein.CanonicalShortProbeFreeCycleFactorization
open private freePermutationLoopMeasure_translate from BoseEinstein.FreeClosedCycleRootMass
open private translateLoopPathSample from BoseEinstein.CanonicalTerminalCountMean
open private loopBranchPath_translate_at from BoseEinstein.ConfinedSingletonTranslation
open private uniformConfigurationShift from BoseEinstein.CuttingTranslations

noncomputable section

/-- The exact full free loop mass of a selected single cycle, in any
labelling, is one torus volume times its full-duration heat kernel. -/
theorem freePermutationLoopMeasure_singleCycle_univ (b : Box) {t : ℝ} (ht : 0 < t)
    {d : ℕ} (hd : 0 < d) (κ : Equiv.Perm (Fin d))
    (hCycle : canonicalShortCycleSets κ d = {Finset.univ}) :
    freePermutationLoopMeasure (b.withParticles d) t κ univ =
      ENNReal.ofReal b.volume * freeTorusHeatKernel b.side (d * (2 * t)) 0 0 := by
  let B := b.withParticles d
  let root : Fin d := ⟨0, hd⟩
  have hSet : canonicalCycleLabels κ root = Finset.univ := by
    have hMem : canonicalCycleLabels κ root ∈ canonicalShortCycleSets κ d :=
      Finset.mem_image.mpr ⟨root, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rootedCycleLength_le κ root⟩, rfl⟩
    rw [hCycle] at hMem
    exact Finset.mem_singleton.mp hMem
  have hLen : rootedCycleLength κ root = d := by
    rw [rootedCycleLength_eq_card_sameCycle]
    change (canonicalCycleLabels κ root).card = d
    rw [hSet, Finset.card_univ, Fintype.card_fin]
  have hSplit (m k : ℕ) (hm : d - rootedCycleLength κ root = m) (hk : rootedCycleLength κ root = k) :
      ∃ e : Fin m ⊕ Fin k ≃ Fin d, ∃ τ : Equiv.Perm (Fin m),
        (∀ i, κ (e (.inl i)) = e (.inl (τ i))) ∧
        ∀ i, κ (e (.inr i)) = e (.inr (finRotate k i)) := by
    subst m
    subst k
    exact ⟨rootedCyclePartitionEquiv κ root, rootedBathPermutation κ root,
      apply_rootedCyclePartitionEquiv_inl κ root, apply_rootedCyclePartitionEquiv_inr κ root⟩
  obtain ⟨e, τ, hb, hc⟩ := hSplit 0 d (by rw [hLen, Nat.sub_self]) hLen
  have hMap := map_freePermutationLoopMeasure_eq_prod B t e κ τ (finRotate d) hb hc
  have h : freePermutationLoopMeasure B t κ univ =
      ((freePermutationLoopMeasure (B.withParticles 0) t τ).prod
        (freePermutationLoopMeasure (B.withParticles d) t (finRotate d))) (univ ×ˢ univ) := by
    rw [Set.univ_prod_univ, ← hMap, Measure.map_apply (splitLoopPathSample B e).measurable
      MeasurableSet.univ, Set.preimage_univ]
  let _ := sfinite_loopPathReference (B.withParticles d)
  let _ : SFinite (freePermutationLoopMeasure (B.withParticles d) t (finRotate d)) := by
    unfold freePermutationLoopMeasure
    infer_instance
  rw [Measure.prod_prod] at h
  have hEmpty : freePermutationLoopMeasure (B.withParticles 0) t τ univ = 1 :=
    freePermutationLoopMeasure_empty_univ b.side t τ
  rw [hEmpty, one_mul] at h
  refine h.trans ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact freePermutationLoopMeasure_finRotate_univ b ht n

private theorem canonicalLoopHalfPath_translate_at (b : Box) (T : Temperature)
    (σ : Equiv.Perm (Fin b.particles)) (p : LoopPathSample b) (z : Torus b.side)
    (i : Fin b.particles) (s : Time) (side : Bool) :
    canonicalLoopHalfPath b T side (σ, translateLoopPathSample b z p) s i =
      canonicalLoopHalfPath b T side (σ, p) s i + z := by
  let a := uniformConfigurationShift b z
  let t := T.val⁻¹ / 2
  funext j
  cases side
  · exact loopBranchPath_translate_at b a t p.1 p.2.1 s i j
  · have hShift : relabelConfiguration b σ (p.1.2 + a) = relabelConfiguration b σ p.1.2 + a := by
      funext i'
      simp only [relabelConfiguration_apply, Pi.add_apply]
      rfl
    change loopBranchPath b t (p.1.1 + a, relabelConfiguration b σ (p.1.2 + a)) p.2.2 s i j = _
    rw [hShift]
    exact loopBranchPath_translate_at b a t (p.1.1, relabelConfiguration b σ p.1.2) p.2.2 s i j

/-- The unweighted root law at every physical half-period phase has the
same exact localized heat mass, without any time-cut density loss. -/
theorem freePermutationLoopMeasure_singleCycle_phase_root (b : Box) (T : Temperature)
    {d : ℕ} (hd : 0 < d) (κ : Equiv.Perm (Fin d))
    (hCycle : canonicalShortCycleSets κ d = {Finset.univ})
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (i : Fin d) (s : Time) (side : Bool) :
    let B := b.withParticles d
    let μ := freePermutationLoopMeasure B (T.val⁻¹ / 2) κ
    (∫⁻ p, D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (canonicalLoopHalfPath B T side (κ, p) s i) ∂μ) =
      (volume : Measure (Torus b.side)) D * freeTorusHeatKernel b.side (d * T.val⁻¹) 0 0 := by
  intro B μ
  let t := T.val⁻¹ / 2
  let f (p : LoopPathSample B) := canonicalLoopHalfPath B T side (κ, p) s i
  let H := freeTorusHeatKernel b.side (d * T.val⁻¹) 0 0
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hMass : μ univ = ENNReal.ofReal b.volume * H := by
    have h := freePermutationLoopMeasure_singleCycle_univ b ht hd κ hCycle
    have hT : 2 * t = T.val⁻¹ := by dsimp only [t]; ring
    rwa [hT] at h
  have hH : H ≠ ∞ := freeTorusHeatKernel_ne_top b.side
    (mul_pos (Nat.cast_pos.mpr hd) (inv_pos.mpr T.property)) _ _
  let _ : IsFiniteMeasure μ := ⟨by rw [hMass]; exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hH).lt_top⟩
  have hf : Measurable f := ((measurable_pi_apply i).comp (continuous_eval_const s).measurable).comp
    ((measurable_canonicalLoopHalfPath B T side).comp (measurable_const.prodMk measurable_id))
  let _ := localState_torusVolume_isAddHaarMeasure b.side
  let _ : (μ.map f).IsAddLeftInvariant := isAddLeftInvariant_map_of_equivariant μ f hf
    (translateLoopPathSample B) (fun z ↦ (freePermutationLoopMeasure_translate B t κ z).measurable)
    (fun z ↦ (freePermutationLoopMeasure_translate B t κ z).map_eq)
    (fun z p ↦ (canonicalLoopHalfPath_translate_at B T κ p z i s side).trans (add_comm _ _))
    (fun _ ↦ measurable_const.add measurable_id)
  have hVolume : (volume : Measure (Torus b.side)).real univ = b.volume := localState_torusVolumeReal b.side
  have h := stationary_measure_real_apply (μ.map f) volume (by rw [hVolume]; exact b.volume_pos) D
  rw [hVolume] at h
  simp only [measureReal_def, Measure.map_apply hf hD, Measure.map_apply hf MeasurableSet.univ, preimage_univ] at h
  rw [hMass, ENNReal.toReal_mul, ENNReal.toReal_ofReal b.volume_pos.le] at h
  have hCancel : ((volume : Measure (Torus b.side)).real D / b.volume) * (b.volume * H.toReal) =
      volume.real D * H.toReal := by field_simp [b.volume_pos.ne']
  change (μ (f ⁻¹' D)).toReal = (volume : Measure (Torus b.side)).real D / b.volume * (b.volume * H.toReal) at h
  rw [hCancel] at h
  change (∫⁻ p, D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f p) ∂μ) = volume D * H
  have hRoot : (fun p ↦ D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f p)) = (f ⁻¹' D).indicator 1 := by
    funext p
    rfl
  rw [hRoot, lintegral_indicator_one (hf hD), ← ENNReal.ofReal_toReal (measure_ne_top μ _), h,
    ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal hH]

/-- A direct physical weighted root estimate. The cost `exp (field * d)`
is uniform over every phase and rooted cycle labelling. -/
theorem freePermutationLoopMeasure_singleCycle_weightedPhaseRoot_le (b : Box) (T : Temperature)
    {d : ℕ} (hd : 0 < d) (κ : Equiv.Perm (Fin d))
    (hCycle : canonicalShortCycleSets κ d = {Finset.univ})
    {D : Set (Torus b.side)} (hD : MeasurableSet D) {field : ℝ} (hfield : 0 ≤ field)
    (i : Fin d) (s : Time) (side : Bool) :
    let B := b.withParticles d
    let μ := freePermutationLoopMeasure B (T.val⁻¹ / 2) κ
    (∫⁻ p, D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (canonicalLoopHalfPath B T side (κ, p) s i) *
      ENNReal.ofReal (Real.exp (field * canonicalCycleProbeCount B T D Finset.univ (κ, p))) ∂μ) ≤
      ENNReal.ofReal (Real.exp (field * d)) * (volume : Measure (Torus b.side)) D *
        freeTorusHeatKernel b.side (d * T.val⁻¹) 0 0 := by
  intro B μ
  have hOccup (p : LoopPathSample B) : canonicalCycleProbeCount B T D Finset.univ (κ, p) ≤ d := by
    unfold canonicalCycleProbeCount
    calc
      _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
        have h₁ := branchProbeOccupation_le_one B hD (canonicalLoopHalfPath B T false (κ, p)) j
        have h₂ := branchProbeOccupation_le_one B hD (canonicalLoopHalfPath B T true (κ, p)) j
        linarith
      _ = _ := by simp
  let f (p : LoopPathSample B) := D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (canonicalLoopHalfPath B T side (κ, p) s i)
  let E := ENNReal.ofReal (Real.exp (field * d))
  have hf : Measurable f := (measurable_const.indicator hD).comp
    (((measurable_pi_apply i).comp (continuous_eval_const s).measurable).comp
      ((measurable_canonicalLoopHalfPath B T side).comp (measurable_const.prodMk measurable_id)))
  calc
    _ ≤ ∫⁻ p, E * f p ∂μ := lintegral_mono fun p ↦ by
      change f p * ENNReal.ofReal (Real.exp (field * canonicalCycleProbeCount B T D Finset.univ (κ, p))) ≤ E * f p
      rw [mul_comm E]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hOccup p) hfield)))
    _ = _ := by rw [lintegral_const_mul _ hf, freePermutationLoopMeasure_singleCycle_phase_root b T hd κ hCycle hD,
      mul_assoc]

end
end BoseEinstein
