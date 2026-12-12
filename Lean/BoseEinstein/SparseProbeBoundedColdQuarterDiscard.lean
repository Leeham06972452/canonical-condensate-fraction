import BoseEinstein.SparseProbeColdQuarterClippedCutLoss
import BoseEinstein.SparseProbeBoundedQuarterSubperiodCutoff
import BoseEinstein.SparseProbeQuarterPhysicalDiscardFromReach

/-! The bounded cold source-root discard on the original rounded coarse cells. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

/-- The cold physical old-root gate consists of the two suffix reach tests
and the clipped congestion and clearance tests at their anchor cuts. -/
def sparseProbeBoundedColdQuarterPass (b : Box) {p : ℕ} (coarse : Finset (Child p))
    (t cutoff gap : ℝ) (M : ℕ) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) :
    Set (SubperiodFrozenMarkSample b (Frozen root)) :=
  quarterSubperiodAnchorReach b τ σ root (cutoff * Real.sqrt t) ∩
    quarterSubperiodAnchorPass b τ σ root
      (sparseProbeColdQuarterAnchorCell b.side (torusMeshWidth b.side p)
        (fun i : coarse ↦ sparseProbeWarmCoarseOrigin b.side i.val))
      {z | torusDistance b.side z.1 z.2 ≤ gap} M

theorem measurableSet_sparseProbeBoundedColdQuarterPass (b : Box) {p : ℕ} (coarse : Finset (Child p))
    (t cutoff gap : ℝ) (M : ℕ) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) :
    MeasurableSet (sparseProbeBoundedColdQuarterPass b coarse t cutoff gap M τ σ root) := by
  refine (measurableSet_quarterSubperiodAnchorReach b τ σ root _).inter ?_
  exact measurableSet_quarterSubperiodAnchorPass b τ σ root _
    (measurableSet_sparseProbeColdQuarterAnchorCell b.side (torusMeshWidth b.side p) _) 
    (measurableSet_le (continuous_torusDistance b.side).measurable measurable_const) M

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original bounded field loses at most a quarter of the prescribed
coarse supply to reach, congestion, and close-pair rejection. The counts
read the two original anchor cuts and the same sector as the replant. -/
theorem exists_sparseProbeBoundedColdQuarter_discard_of_fineCounts {r₀ A Mμ δ : ℝ}
    (hr₀ : 0 < r₀) (hA : 0 ≤ A) (hMμ : 0 ≤ Mμ) (hδ : 0 < δ) :
    ∃ M₀ : ℕ, ∃ cutoff : ℝ, 0 ≤ cutoff ∧
    ∀ {Q : Type*} [Fintype Q] (full : Box) (a : BoundedRepulsion) (T : Temperature)
      {n p m : ℕ} (_hp : 0 < p) (hm : m + 1 ≤ full.particles) (coarse : Finset (Child p))
      (sites : coarse × Q ↪ Child n) (home : Child n → coarse)
      (_hCopies : ∀ i, ((Finset.univ.map sites).filter (fun j ↦ home j = i)).card = Fintype.card Q)
      {ε μ l t clearance gap : ℝ}, 0 ≤ ε → 0 ≤ μ → μ * t ≤ Mμ →
      ∀ (_hl : 0 < l) (ht : 0 < t), l + t = T.val⁻¹ / 2 → 1 ≤ t →
      4 * t ≤ T.val⁻¹ → 8 * t ≤ full.side.val ^ 2 →
      let H := torusMeshWidth full.side p
      let S := Finset.univ.map sites
      1 ≤ H → cutoff * Real.sqrt t ≤ H → gap ≤ 4 * clearance →
      (Pairwise fun i j : coarse ↦ 30 * H ≤
        torusDistance full.side (torusMeshCenter full.side i.val) (torusMeshCenter full.side j.val)) →
      BoundedQuarterWideDensityCaps full a T S ε μ (6 * H) (fun i : coarse ↦ torusMeshCenter full.side i.val) A →
      let w := sparseProbeQuarterField full.side S ε
      let j : Fin (full.particles + 1) := ⟨m + 1, Nat.lt_succ_of_le hm⟩
      let v := Interaction.bounded a
      let b := full.withParticles j
      let law := canonicalStaticFieldTiltedLaw b v T w (-1)
      let ν := law.map (fun x ↦ x.2.1.1)
      staticFieldMaxSectorRatio full v T w (-1) μ = staticFieldSectorRatio full v T w (-1) μ j →
      SparseProbeWarmFineCountBudgets full.side coarse ν r₀ clearance δ →
      ∀ M ≥ M₀,
      quarterRetainedRootMean b v T l ht S w
        (fun τ σ root i ↦ (sparseProbeBoundedColdQuarterPass b coarse t cutoff gap M τ σ root)ᶜ.indicator
          (staticProbeRootProbeIndicator b root (torusMeshCell full.side (home i).val))) (fun _ _ _ _ _ ↦ 1) ≤
        ENNReal.ofReal (δ / 4 * ((S.card : ℝ) * H ^ 3)) := by
  obtain ⟨M₀, hCut⟩ := exists_sparseProbeColdQuarter_clippedCutLoss_of_fineCounts hr₀
  obtain ⟨K, hK, hReach⟩ := exists_sparseProbeBoundedQuarterSubperiod_reachBudget hMμ
  obtain ⟨cutoff, hCutoff, hError⟩ := exists_sparseProbeBoundedQuarterSubperiod_reachCutoff hK hA
    (show (0 : ℝ) ≤ 1 from zero_le_one) (div_pos hδ (by norm_num : (0 : ℝ) < 12))
  refine ⟨M₀, cutoff, hCutoff, ?_⟩
  intro Q _ full a T n p m hp hm coarse sites home hCopies ε μ l t clearance gap hε hμ hμt hl ht hClock
    ht₁ hPeriod hSide H S hH hSmall hGap hSep hWide w j v b law ν hActive hFine M hM
  let origin (i : coarse) := sparseProbeWarmCoarseOrigin full.side i.val
  let D (i : coarse) := torusMeshCell full.side i.val
  let D₀ := torusMeshCell full.side (fun _ ↦ ⟨0, hp⟩)
  let shift (i : coarse) := sparseProbeMeshCoreShift full.side i.val
  let cell := sparseProbeColdQuarterAnchorCell b.side H origin
  let near := {z : Torus b.side × Torus b.side | torusDistance b.side z.1 z.2 ≤ gap}
  let V := (coarse.card : ℝ) * H ^ 3
  let E := ENNReal.ofReal (δ / 12 * ((S.card : ℝ) * H ^ 3))
  have hw : Measurable w := sparseProbeQuarterField_measurable full.side S ε
  have hwC (x : Torus full.side) : |w x| ≤ ε / (torusMeshWidth full.side n) ^ 2 :=
    (abs_of_nonneg (sparseProbeQuarterField_nonneg full.side S hε x)).trans_le (sparseProbeQuarterField_le full.side S hε x)
  have hDisj : Pairwise (fun i j ↦ Disjoint (D i) (D j)) := fun i j hne ↦
    pairwise_disjoint_torusMeshCell full.side hp (fun heq ↦ hne (Subtype.ext heq))
  have hShift (i : coarse) : D i = sparseProbeShiftedCore full.side D₀ (shift i) :=
    (coldQuarterCoarseSource_shiftedCore full.side hp i.val).1
  have hCenter (i : coarse) : torusDistance full.side (torusMeshCenter full.side i.val) (shift i) ≤ 6 * H :=
    (coldQuarterCoarseSource_shiftedCore full.side hp i.val).2.trans (by linarith only [hH])
  have hCopies' (i : coarse) : (S.filter (fun j ↦ home j = i)).card = Fintype.card Q := hCopies i
  have hFar := hReach full a T hm S hε hμ hμt hA hl ht hClock ht₁ hPeriod hSide hCutoff hActive
    home shift (fun i : coarse ↦ torusMeshCenter full.side i.val) D₀ (measurableSet_torusMeshCell _ _) hWide hCenter
    (by simpa only [← hShift] using hDisj) (Fintype.card Q) (fun i ↦ by
      convert hCopies' i using 1
      congr 1
      ext x
      simp only [Finset.mem_filter])
  dsimp only at hFar
  simp only [← hShift] at hFar
  have hCard : S.card = coarse.card * Fintype.card Q := by simp [S, Fintype.card_prod]
  have hFar' : quarterRetainedRootMean b v T l ht S w
      (fun τ σ root i ↦ (quarterSubperiodAnchorReach b τ σ root (cutoff * Real.sqrt t))ᶜ.indicator
        (staticProbeRootProbeIndicator b root (D (home i)))) (fun _ _ _ _ _ ↦ 1) ≤ E := by
    have hVol : (volume : Measure (Torus full.side)) D₀ ≤ ENNReal.ofReal (1 * H ^ 3) := by
      rw [volume_torusMeshCell full.side hp, one_mul]
    have h := hError (Fintype.card Q) (Fintype.card coarse) _ hVol
    refine hFar.trans (h.trans_eq ?_)
    simp only [E, hCard, Fintype.card_coe, Nat.cast_mul]
  obtain ⟨fine, hFinePos, hFineClear, hBound⟩ := hCut b v T coarse (boundedPartitionFunction_pos b a T) hw hwC hH hSep hFine M hM
  let F (i : sparseProbeWarmFineAnchorCells b.side (n := fine) coarse) := halfShiftedTorusMeshCell b.side i.val.1 i.val.2
  have hOld := quarterRetainedRootMean_physicalAnchorRejected_le_of_reachBound b v T (boundedPartitionFunction_pos b a T)
    hl ht hClock S home D (fun i ↦ measurableSet_torusMeshCell _ _) hDisj (Fintype.card Q)
    (fun i ↦ by
      convert hCopies' i using 1
      congr 1
      ext x
      simp only [Finset.mem_filter]) hw hwC
    cell F (measurableSet_sparseProbeColdQuarterAnchorCell b.side H origin)
    (fun i ↦ measurableSet_halfShiftedTorusMeshCell _ _ _)
    (near := near) (measurableSet_le (continuous_torusDistance b.side).measurable measurable_const) M (by
      intro τ σ sample d root hReached hSource X label z _ hz
      obtain ⟨i, _, hI⟩ := hSource
      exact coldQuarterAnchorFineCover b hFinePos coarse hSmall (hGap.trans_lt hFineClear) τ σ sample d root hReached
        ⟨(home i).val, (home i).property, hI⟩ z hz) E hFar'
  refine hOld.trans ((add_le_add le_rfl (mul_le_mul' le_rfl hBound)).trans_eq ?_)
  rw [← ENNReal.ofReal_natCast (Fintype.card Q), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  simp only [hCard, Nat.cast_mul]
  ring

end
end BoseEinstein
