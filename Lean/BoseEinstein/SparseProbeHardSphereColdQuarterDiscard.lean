import BoseEinstein.SparseProbeHardSphereQuarterSubperiodReach
import BoseEinstein.SparseProbeColdQuarterNativeCharts
import BoseEinstein.SparseProbeQuarterPhysicalDiscardFromReach

/-! # Hard-sphere cold quarter discard at the two native subperiod cuts -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener
open OpenArmFreezeContext
open scoped Classical ENNReal

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

/-- A single physical test retains old roots close to both anchors and
passing the exact unit-cell occupancy and close-pair gates at both cuts. -/
def coldQuarterNativeAnchorPass (b : Box) {n : ℕ} (coarse : Finset (Child n))
    (reach gap : ℝ) (cap : ℕ) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) :
    Set (SubperiodFrozenMarkSample b (Frozen root)) :=
  quarterSubperiodAnchorReach b τ σ root reach ∩
    quarterSubperiodAnchorPass b τ σ root
      (sparseProbeColdQuarterAnchorCell b.side (torusMeshWidth b.side n)
        (fun (i : coarse) ↦ sparseProbeWarmCoarseOrigin b.side i.val))
      {z | torusDistance b.side z.1 z.2 ≤ gap} cap

theorem measurableSet_coldQuarterNativeAnchorPass (b : Box) {n : ℕ} (coarse : Finset (Child n))
    (reach gap : ℝ) (cap : ℕ) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) :
    MeasurableSet (coldQuarterNativeAnchorPass b coarse reach gap cap τ σ root) :=
  (measurableSet_quarterSubperiodAnchorReach b τ σ root reach).inter
    (measurableSet_quarterSubperiodAnchorPass b τ σ root _
      (measurableSet_sparseProbeColdQuarterAnchorCell b.side _ _)
      (isClosed_le (continuous_torusDistance b.side) continuous_const).measurableSet cap)

private theorem exists_coldQuarterHardSphereReachFactor {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ)
    {K : ℝ≥0∞} (hK : K ≠ ∞) :
    ∃ D > (0 : ℝ), 2 * (K *
      (ENNReal.ofReal ((Real.sqrt 2) ^ 3 * Real.exp (-D ^ 2 / 8)) *
        (2 * ENNReal.ofReal (1 + 2 * A)))) ≤ ENNReal.ofReal (δ / 12) := by
  let B := 4 * K.toReal * (Real.sqrt 2) ^ 3 * (1 + 2 * A)
  let c := δ / 12
  let x := B / c + 1
  let D := Real.sqrt (8 * x)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hc : 0 < c := div_pos hδ (by norm_num)
  have hx : 0 < x := by dsimp only [x]; positivity
  have hD : 0 < D := Real.sqrt_pos.2 (by positivity)
  have hSquare : D ^ 2 = 8 * x := Real.sq_sqrt (by positivity)
  have hExp : Real.exp (-x) ≤ x⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hx (by linarith only [Real.add_one_le_exp x])
  have hCost : B * Real.exp (-D ^ 2 / 8) ≤ c := by
    rw [hSquare, show -(8 * x) / 8 = -x by ring]
    refine (mul_le_mul_of_nonneg_left hExp hB).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ hx]
    dsimp only [x]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hc.ne']
    linarith only [hc]
  refine ⟨D, hD, ?_⟩
  rw [← ENNReal.ofReal_toReal hK, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  convert hCost using 1
  dsimp only [B, c]
  ring

set_option maxHeartbeats 3800000 in
/-- The physical old-root discard at an active hard-sphere sector is at
most a quarter of the coarse supply. A single cutoff pays for the far roots,
and the anchored congestion and pair losses use the actual stationary cut. -/
theorem exists_hardSphereColdQuarter_nativeDiscardBudget
    {rate A δ : ℝ} (hRate : 0 ≤ rate) (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ cutoff > (0 : ℝ), ∀ (full : Box) (a : SideLength) (T : Temperature)
      (_hZ : 0 < interactionPartitionFunction full (.hardSphere a) T)
      {m n fine previous : ℕ} (_hn : 0 < n) (_hf : 0 < fine) (hj : previous + 1 ≤ full.particles)
      (S : Finset (Child m)) (coarse : Finset (Child n)) (home : Child m → coarse)
      (copies : ℕ) (_hCopies : ∀ i, (S.filter fun j ↦ home j = i).card = copies)
      {ε μ l t gap : ℝ}, 0 ≤ ε → 0 ≤ μ → μ * t ≤ rate → (hl : 0 < l) → ∀ ht : 0 < t,
      l + t = T.val⁻¹ / 2 → 1 ≤ t → 4 * t ≤ T.val⁻¹ → 8 * t ≤ full.side.val ^ 2 →
      let H := torusMeshWidth full.side n
      let reach := cutoff * Real.sqrt t
      reach ≤ H → gap < torusMeshWidth full.side fine / 2 →
      let w := sparseProbeQuarterField full.side S ε
      let v := Interaction.hardSphere a
      let j : Fin (full.particles + 1) := ⟨previous + 1, Nat.lt_succ_of_le hj⟩
      staticFieldMaxSectorRatio full v T w (-1) μ = staticFieldSectorRatio full v T w (-1) μ j →
      let origin (i : coarse) := sparseProbeWarmCoarseOrigin full.side i.val
      SparseProbeQuarterWideDensityCaps full a T S ε μ (6 * H)
        (fun i : coarse ↦ localTorusPositionProject full.side (origin i)) A →
      let B := full.withParticles j
      let V := (coarse.card : ℝ) * H ^ 3
      let U := sparseProbeColdQuarterAnchorCell full.side H origin
      let F (i : sparseProbeWarmFineAnchorCells full.side (n := fine) coarse) :=
        halfShiftedTorusMeshCell full.side i.val.1 i.val.2
      ∀ cap : ℕ,
        2 * (∫⁻ p, ENNReal.ofReal (quarterAnchorCutLoss B U F cap p.2.1.1)
          ∂canonicalStaticFieldTiltedLaw B v T w (-1)) ≤ ENNReal.ofReal (δ / 6 * V) →
        quarterRetainedRootMean B v T l ht S w
          (fun τ σ root i ↦ (coldQuarterNativeAnchorPass B coarse reach gap cap τ σ root)ᶜ.indicator
            (staticProbeRootProbeIndicator B root (torusMeshCell B.side (home i).val)))
          (fun _ _ _ _ _ ↦ 1) ≤ ENNReal.ofReal (δ / 4 * ((S.card : ℝ) * H ^ 3)) := by
  obtain ⟨K, hK, hReachBudget⟩ := exists_sparseProbeHardSphereQuarterSubperiod_reachBudget hRate
  obtain ⟨cutoff, hCutoff, hFactor⟩ := exists_coldQuarterHardSphereReachFactor hA hδ hK
  refine ⟨cutoff, hCutoff, ?_⟩
  intro full a T hZ m n fine previous hn hf hj S coarse home copies hCopies ε μ l t gap hε hμ hμt hl ht
    hClock ht₁ hPeriod hSide H reach hReach hGap w v j hActive origin hWide B V U F cap hStationary
  let source (i : coarse) := torusMeshCell B.side i.val
  let Q := torusMeshCell B.side (fun _ ↦ ⟨0, hn⟩)
  let shift (i : coarse) := sparseProbeMeshCoreShift B.side i.val
  let reference (i : coarse) := localTorusPositionProject B.side (origin i)
  have hH : 0 ≤ H := div_nonneg full.side.property.le (Nat.cast_nonneg n)
  have hEq (i : coarse) : source i = sparseProbeShiftedCore B.side Q (shift i) :=
    (coldQuarterCoarseSource_shiftedCore B.side hn i.val).1
  have hShiftNear (i : coarse) : torusDistance B.side (reference i) (shift i) ≤ 6 * H :=
    (coldQuarterCoarseSource_shiftedCore B.side hn i.val).2.trans (by linarith only [hH])
  have hDisjoint : Pairwise fun i i' : coarse ↦ Disjoint (source i) (source i') :=
    fun _ _ hne ↦ pairwise_disjoint_torusMeshCell B.side hn (fun h ↦ hne (Subtype.ext h))
  have hZA := wholePeriod_partition_pos_withParticles_le full v T hZ ((Nat.le_succ previous).trans hj)
  have hZB := wholePeriod_partition_pos_withParticles_le full v T hZ hj
  have hShiftDisjoint : Pairwise fun i i' : coarse ↦
      Disjoint (sparseProbeShiftedCore full.side Q (shift i)) (sparseProbeShiftedCore full.side Q (shift i')) := by
    intro i i' hne
    change Disjoint (sparseProbeShiftedCore B.side Q (shift i)) (sparseProbeShiftedCore B.side Q (shift i'))
    rw [← hEq i, ← hEq i']
    exact hDisjoint hne
  have hRaw := hReachBudget full a T hj S hZ hZA hZB hε hμ hμt hA hl ht hClock ht₁ hPeriod hSide
    hCutoff.le hActive home shift reference Q (measurableSet_torusMeshCell B.side _) hWide hShiftNear
    hShiftDisjoint copies (by
      intro i
      convert hCopies i using 1
      congr 1
      ext k
      simp only [Finset.mem_filter])
  rw [volume_torusMeshCell B.side hn] at hRaw
  let far := quarterRetainedRootMean B v T l ht S w
    (fun τ σ root i ↦ (quarterSubperiodAnchorReach B τ σ root reach)ᶜ.indicator
      (staticProbeRootProbeIndicator B root (source (home i)))) (fun _ _ _ _ _ ↦ 1)
  have hFar : far ≤ (copies : ℝ≥0∞) * ENNReal.ofReal (δ / 12 * V) := by
    have hRaw' : far ≤ (copies : ℝ≥0∞) * (2 * (K *
        (ENNReal.ofReal ((Real.sqrt 2) ^ 3 * Real.exp (-cutoff ^ 2 / 8)) *
          (2 * ((Fintype.card coarse : ℝ≥0∞) * ENNReal.ofReal (1 + 2 * A)) * ENNReal.ofReal (H ^ 3))))) := by
      unfold far
      simp_rw [hEq]
      exact hRaw
    refine hRaw'.trans ?_
    refine mul_le_mul' le_rfl ?_
    calc
      _ = (2 * (K * (ENNReal.ofReal ((Real.sqrt 2) ^ 3 * Real.exp (-cutoff ^ 2 / 8)) *
          (2 * ENNReal.ofReal (1 + 2 * A))))) *
          ((coarse.card : ℝ≥0∞) * ENNReal.ofReal (H ^ 3)) := by
        rw [Fintype.card_coe]
        ac_rfl
      _ ≤ ENNReal.ofReal (δ / 12 * V) := by
        refine (mul_le_mul' hFactor le_rfl).trans_eq ?_
        rw [← ENNReal.ofReal_natCast coarse.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
  have hw : Measurable w := sparseProbeQuarterField_measurable full.side S ε
  have hwAbs (x : Torus full.side) : |w x| ≤ ε / (torusMeshWidth full.side m) ^ 2 := by
    rw [abs_of_nonneg (sparseProbeQuarterField_nonneg full.side S hε x)]
    exact sparseProbeQuarterField_le full.side S hε x
  have hDiscard := quarterRetainedRootMean_physicalAnchorRejected_le_of_reachBound B v T hZB hl ht
    hClock S home source (fun _ ↦ measurableSet_torusMeshCell B.side _) hDisjoint copies (by
      intro i
      convert hCopies i using 1
      congr 1
      ext k
      simp only [Finset.mem_filter])
    hw hwAbs U F (measurableSet_sparseProbeColdQuarterAnchorCell B.side H origin)
    (fun i ↦ measurableSet_halfShiftedTorusMeshCell B.side i.val.1 i.val.2)
    (near := {z | torusDistance B.side z.1 z.2 ≤ gap})
    (isClosed_le (continuous_torusDistance B.side) continuous_const).measurableSet cap
    (cutoff := cutoff) (by
      intro τ σ p d root hp hSite X a k _ hk
      obtain ⟨j, _, hj⟩ := hSite
      exact coldQuarterAnchorFineCover B hf coarse hReach hGap τ σ p d root hp
        ⟨(home j).val, (home j).property, hj⟩ k hk) _ hFar
  refine hDiscard.trans ((add_le_add le_rfl (mul_le_mul' le_rfl hStationary)).trans_eq ?_)
  have hCard : S.card = coarse.card * copies := by
    rw [Finset.card_eq_sum_card_fiberwise (f := home) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    simp [hCopies]
  rw [← mul_add, ← ENNReal.ofReal_add (by dsimp only [V]; positivity) (by dsimp only [V]; positivity),
    ← ENNReal.ofReal_natCast copies, ← ENNReal.ofReal_mul (Nat.cast_nonneg copies)]
  congr 1
  simp only [V, hCard, Nat.cast_mul]
  ring

end
end BoseEinstein
