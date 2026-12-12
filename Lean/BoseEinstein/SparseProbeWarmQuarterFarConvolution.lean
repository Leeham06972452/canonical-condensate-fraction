import BoseEinstein.SparseProbeWarmFarBathEstimate
import BoseEinstein.SparseProbeWarmOppositeCutHeat
import BoseEinstein.SparseFieldWholePeriodCutWeight

/-! Normalize the warm discarded anchor count in the actual maximizing sector. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual far anchors are charged to a free convolution of the weighted
residual-sector density, with a Gaussian factor and the deleted labels'
fugacity. No density estimate for the unnormalized residual sector is used. -/
theorem lintegral_sparseProbeWarm_activeFarOldRoots_le_convolution (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) {w : Torus b.side → ℝ}
    (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C) (hw₀ : ∀ x, 0 ≤ w x)
    {m : ℕ} (coarse : Finset (Child m)) (μ : ℝ) (j : Fin (b.particles + 1)) (k : ℕ)
    (hLarge : halfPieces k < j.val) {D : ℝ} (hD : 0 ≤ D)
    (hActive : staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ j) :
    let B := b.withParticles j
    let Q := halfPieces k
    let l := (Q : ℝ) * (T.val⁻¹ / 2)
    let r : Fin (b.particles + 1) := ⟨j.val - Q, (Nat.sub_le _ _).trans_lt j.isLt⟩
    let q := ENNReal.ofReal (staticFieldSectorWeight b v T w (-1) μ r)
    let d := canonicalStaticFieldCutOneBodyDensity (b.withParticles r) v T w (-1)
    (∫⁻ p, (sparseProbeWarmFarOldRoots B coarse k (D * Real.sqrt l) p).card
      ∂canonicalStaticFieldTiltedLaw B v T w (-1)) ≤
      ENNReal.ofReal (Real.exp (μ * (Q : ℝ) / T.val)) * ENNReal.ofReal (8 * Real.exp (-D ^ 2 / 8)) *
        ∫⁻ x in exchangeCoarseMeshRegion b.side coarse,
          ∫⁻ y, freeTorusHeatKernel b.side (2 * l) x y * (q * d y) := by
  intro B Q l r q d
  let t := T.val⁻¹ / 2
  let Z := canonicalStaticFieldLoopMeasure B v T w (-1) univ
  let bath := b.withParticles r
  let W := canonicalStaticFieldLoopMeasure bath v T w (-1) univ
  let A := exchangeCoarseMeshRegion b.side coarse
  let D' := D * Real.sqrt l
  let F := sparseProbeWarmFarAnchorWeight b.side A D'
  let mark : Fin (2 * k + 1) := ⟨k, by omega⟩
  let cap := ENNReal.ofReal (8 * Real.exp (-D ^ 2 / 8))
  let e := ENNReal.ofReal (Real.exp (μ * (Q : ℝ) / T.val))
  have hZj : 0 < interactionPartitionFunction B v T :=
    wholePeriod_partition_pos_withParticles_le b v T hZ (Nat.le_of_lt_succ j.isLt)
  have hZr : 0 < interactionPartitionFunction bath v T :=
    wholePeriod_partition_pos_withParticles_le b v T hZ (Nat.le_of_lt_succ r.isLt)
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hl : 0 < l := mul_pos (by dsimp only [Q, halfPieces]; positivity) ht
  have hA : MeasurableSet A := measurableSet_exchangeCoarseMeshRegion b.side coarse
  have hF := measurable_sparseProbeWarmFarAnchorWeight b.side hA D'
  have hN : r.val + (2 * k + 1) = B.particles := Nat.sub_add_cancel hLarge.le
  have hWeight : ENNReal.ofReal (staticFieldSectorWeight b v T w (-1) μ j) = 1 := by
    rw [staticFieldSectorWeight_eq_one_of_active b v T hw hC (-1) μ j hZ hActive, ENNReal.ofReal_one]
  have hRatio := staticFieldSectorWeight_mul_wholePeriodBathMassRatio_eq b v T hw hC μ j r hZ hZj hZr
  change ENNReal.ofReal (staticFieldSectorWeight b v T w (-1) μ j) * (Z⁻¹ * W) =
    ENNReal.ofReal (Real.exp (μ * ((j.val : ℝ) - r.val) / T.val)) * q at hRatio
  have hDiff : (j.val : ℝ) - r.val = Q := by dsimp only [r]; rw [Nat.cast_sub hLarge.le]; ring
  rw [hWeight, one_mul, hDiff] at hRatio
  have hR : Z⁻¹ * W = e * q := hRatio
  have hW := wholePeriod_staticFieldLoopMass_pos_lt_top bath v T hw hC hZr
  have hCancel (x : ℝ≥0∞) : Z⁻¹ * x = (e * q) * (W⁻¹ * x) := by
    rw [← hR, mul_assoc, ← mul_assoc W, ENNReal.mul_inv_cancel hW.1.ne' hW.2.ne, one_mul]
  rw [lintegral_sparseProbeWarm_farOldRoots_eq_oppositeCutBranches B v T hZj hw hC coarse k D', hCancel]
  have hRemove := wholePeriodOppositeCut_longBranches_le_openPairing B v ht.le hN mark hw hC hF
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hRemove)).trans ?_
  have hPair (y z : Torus b.side) : wholePeriodOppositeCutArcWeight b.side (2 * k) t w mark F y z ≤
      ∫⁻ x, freeTorusHeatKernel b.side l y x * (freeTorusHeatKernel b.side l x z * F x y z) := by
    have hRead : Measurable (fun x : Torus b.side ↦ (x, y, z)) := measurable_id.prodMk measurable_const
    have hFixed : Measurable (fun x ↦ F x y z) := hF.comp hRead
    have hHeat := wholePeriodOppositeCutArcWeight_le_twoFreeBridges b.side (2 * k) ht hw hC hw₀ mark F y z hFixed
    have hLeft : (2 * mark.val + 1 : ℕ) = Q := rfl
    have hRight : (2 * (2 * k - mark.val) + 1 : ℕ) = Q := by dsimp only [mark, Q, halfPieces]; omega
    have hLeftTime : ((2 * mark.val + 1 : ℕ) : ℝ) * t = l := congrArg (fun n : ℕ ↦ (n : ℝ) * t) hLeft
    have hRightTime : ((2 * (2 * k - mark.val) + 1 : ℕ) : ℝ) * t = l :=
      congrArg (fun n : ℕ ↦ (n : ℝ) * t) hRight
    simpa only [hLeftTime, hRightTime] using hHeat
  have hArc := mul_le_mul' (le_rfl (a := (bath.particles.factorial : ℝ≥0∞)⁻¹)) (Finset.sum_le_sum
    (s := (Finset.univ : Finset (Fin bath.particles × Equiv.Perm (Fin bath.particles)))) fun p _ ↦
    lintegral_mono (μ := (volume : Measure (Torus b.side)).prod volume) (fun yz ↦ mul_le_mul' (le_rfl (a :=
      wholePeriodOpenBathWeight bath v t w p.1 p.2 yz.1 yz.2)) (hPair yz.2 yz.1)))
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hArc)).trans ?_
  have hBath := lintegral_sparseProbeWarm_normalizedFarBath_le bath v T hw hl hD hA
  refine (mul_le_mul' (le_rfl (a := e * q)) hBath).trans_eq ?_
  have hd : Measurable d := Finset.measurable_sum _ fun root _ ↦
    ((measurable_canonicalStaticFieldCutConfigurationDensity bath v T hw (-1)).comp
      (splitRootConfiguration bath root).symm.measurable).lintegral_prod_right'
  let conv (x : Torus b.side) := ∫⁻ y, freeTorusHeatKernel b.side (2 * l) x y * d y
  have hConv : Measurable conv := ((measurable_freeTorusHeatKernel b.side (2 * l)).mul
    (hd.comp measurable_snd)).lintegral_prod_right'
  have hInner (x : Torus b.side) : (∫⁻ y, freeTorusHeatKernel b.side (2 * l) x y * (q * d y)) = q * conv x := by
    simp_rw [show ∀ y, freeTorusHeatKernel b.side (2 * l) x y * (q * d y) =
      q * (freeTorusHeatKernel b.side (2 * l) x y * d y) from fun _ ↦ by ac_rfl]
    exact lintegral_const_mul _ (((measurable_freeTorusHeatKernel b.side (2 * l)).comp measurable_prodMk_left).mul hd)
  simp_rw [hInner, lintegral_const_mul _ hConv]
  change (e * q) * (cap * ∫⁻ x in A, conv x) = e * cap * (q * ∫⁻ x in A, conv x)
  ac_rfl

end
end BoseEinstein
