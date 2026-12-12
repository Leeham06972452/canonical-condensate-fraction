import BoseEinstein.CanonicalShortProbePhysicalRoot

/-! A rooted test on any single cycle is exactly the corresponding test on a cyclic rotation. -/

namespace BoseEinstein

open Classical MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal
open private freePermutationLoopMeasure_empty_univ from BoseEinstein.CanonicalShortProbeFreeCycleFactorization
open private restrict_canonicalLoopHalfPath_selected from BoseEinstein.CanonicalShortProbeCycleDeletion

noncomputable section

set_option maxHeartbeats 900000 in
theorem lintegral_singleCycle_weightedPhase_eq_finRotate (b : Box) (T : Temperature)
    (κ : Equiv.Perm (Fin b.particles)) (hCycle : canonicalShortCycleSets κ b.particles = {Finset.univ})
    {D U : Set (Torus b.side)} (hD : MeasurableSet D) (hU : MeasurableSet U) (field : ℝ)
    (i : Fin b.particles) (s : Time) (side : Bool) :
    ∃ j : Fin b.particles,
      (∫⁻ p, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (canonicalLoopHalfPath b T side (κ, p) s i) *
        ENNReal.ofReal (Real.exp (field * canonicalCycleProbeCount b T D Finset.univ (κ, p)))
        ∂freePermutationLoopMeasure b (T.val⁻¹ / 2) κ) =
      ∫⁻ p, U.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (canonicalLoopHalfPath b T side (finRotate b.particles, p) s j) *
        ENNReal.ofReal (Real.exp (field * canonicalCycleProbeCount b T D Finset.univ (finRotate b.particles, p)))
        ∂freePermutationLoopMeasure b (T.val⁻¹ / 2) (finRotate b.particles) := by
  let d := b.particles
  let t := T.val⁻¹ / 2
  let ρ := finRotate d
  have hSet : canonicalCycleLabels κ i = Finset.univ := by
    have hMem : canonicalCycleLabels κ i ∈ canonicalShortCycleSets κ d :=
      Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rootedCycleLength_le κ i⟩, rfl⟩
    rw [hCycle] at hMem
    exact Finset.mem_singleton.mp hMem
  have hLen : rootedCycleLength κ i = d := by
    rw [rootedCycleLength_eq_card_sameCycle]
    change (canonicalCycleLabels κ i).card = d
    rw [hSet, Finset.card_univ, Fintype.card_fin]
  have hSplit (m k : ℕ) (hm : d - rootedCycleLength κ i = m) (hk : rootedCycleLength κ i = k) :
      ∃ e : Fin m ⊕ Fin k ≃ Fin d, ∃ τ : Equiv.Perm (Fin m),
        (∀ a, κ (e (.inl a)) = e (.inl (τ a))) ∧ ∀ a, κ (e (.inr a)) = e (.inr (finRotate k a)) := by
    subst m
    subst k
    exact ⟨rootedCyclePartitionEquiv κ i, rootedBathPermutation κ i,
      apply_rootedCyclePartitionEquiv_inl κ i, apply_rootedCyclePartitionEquiv_inr κ i⟩
  obtain ⟨e, τ, hb, hc⟩ := hSplit 0 d (by rw [hLen, Nat.sub_self]) hLen
  have hLabel (a : Fin d) : ∃ j : Fin d, e (.inr j) = a := by
    obtain ⟨ea, hea⟩ := e.surjective a
    cases ea with
    | inl v => exact Fin.elim0 v
    | inr v => exact ⟨v, hea⟩
  obtain ⟨j, hj⟩ := hLabel i
  refine ⟨j, ?_⟩
  have hAll : Finset.univ.map (probeSelectedEmbedding e) = (Finset.univ : Finset (Fin d)) := by
    apply Finset.eq_univ_of_forall
    intro a
    obtain ⟨v, hv⟩ := hLabel a
    exact Finset.mem_map.mpr ⟨v, Finset.mem_univ _, hv⟩
  let B := b.withParticles d
  let F (q : LoopPathSample B) := U.indicator (fun _ ↦ (1 : ℝ≥0∞))
      (canonicalLoopHalfPath B T side (ρ, q) s j) *
    ENNReal.ofReal (Real.exp (field * canonicalCycleProbeCount B T D Finset.univ (ρ, q)))
  have hHalf (c : Bool) : Measurable (fun q : LoopPathSample B ↦ canonicalLoopHalfPath B T c (ρ, q)) :=
    (measurable_canonicalLoopHalfPath B T c).comp (measurable_const.prodMk measurable_id)
  have hEv : Measurable (fun ω : ConfigurationPath B.particles B.side ↦ ω s j) :=
    (measurable_pi_apply j).comp (continuous_eval_const s).measurable
  have hOcc : Measurable (fun q : LoopPathSample B ↦ canonicalCycleProbeCount B T D Finset.univ (ρ, q)) := by
    unfold canonicalCycleProbeCount
    exact Finset.measurable_fun_sum _ (fun a _ ↦
      (((measurable_branchProbeOccupation B hD a).comp (hHalf false)).add
        ((measurable_branchProbeOccupation B hD a).comp (hHalf true))).div_const 2)
  have hF : Measurable F := ((measurable_const.indicator hU).comp (hEv.comp (hHalf side))).mul
    (hOcc.const_mul field).exp.ennreal_ofReal
  have hMatch (p : LoopPathSample b) :
      U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (canonicalLoopHalfPath b T side (κ, p) s i) *
        ENNReal.ofReal (Real.exp (field * canonicalCycleProbeCount b T D Finset.univ (κ, p))) =
      F (splitLoopPathSample b e p).2 := by
    have hPos := congrArg (fun ω : ConfigurationPath B.particles B.side ↦ ω s j)
      (restrict_canonicalLoopHalfPath_selected b T e κ ρ hc p side)
    change canonicalLoopHalfPath b T side (κ, p) s (e (.inr j)) =
      canonicalLoopHalfPath B T side (ρ, (splitLoopPathSample b e p).2) s j at hPos
    rw [hj] at hPos
    have hCount := canonicalCycleProbeCount_map_selected_eq b T D e κ ρ hc p Finset.univ
    rw [hAll] at hCount
    unfold F
    rw [hPos, hCount]
  calc
    _ = ∫⁻ p, (1 : ℝ≥0∞) * F (splitLoopPathSample b e p).2 ∂freePermutationLoopMeasure b t κ :=
      lintegral_congr (fun p ↦ (hMatch p).trans (one_mul _).symm)
    _ = (∫⁻ _p, (1 : ℝ≥0∞) ∂freePermutationLoopMeasure (b.withParticles 0) t τ) *
        ∫⁻ q, F q ∂freePermutationLoopMeasure B t ρ :=
      lintegral_freePermutationLoopMeasure_prod_test b t e κ τ ρ hb hc (fun _ ↦ 1) F measurable_const hF
    _ = _ := by
      rw [lintegral_one, freePermutationLoopMeasure_empty_univ, one_mul]

end
end BoseEinstein
