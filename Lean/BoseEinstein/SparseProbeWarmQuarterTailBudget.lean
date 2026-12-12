import BoseEinstein.SparseProbeWarmQuarterFarConvolution
import BoseEinstein.SparseProbeWarmQuarterCoarseConvolution
import BoseEinstein.SparseProbeWarmQuarterSelectedSupply

/-! Choose the displacement cutoff uniformly for the physical quarter-field maximizer. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal Topology

open private integrable_sparseProbeLabelCount from BoseEinstein.SparseProbeAnchorCongestion

noncomputable section

private theorem exists_sparseProbeWarm_anchorTailCutoff {A B δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 ≤ D ∧ Real.exp B * (8 * Real.exp (-D ^ 2 / 8)) * A ≤ δ / 12 := by
  let scale := Real.exp B * 8 * (A + 1)
  have hs : 0 < scale := by dsimp only [scale]; positivity
  have hε : 0 < (δ / 12) / scale := by positivity
  obtain ⟨x, hx⟩ := (Real.tendsto_exp_atBot.eventually_lt_const hε).exists
  let D := Real.sqrt (8 * max 0 (-x))
  refine ⟨D, Real.sqrt_nonneg _, ?_⟩
  have hExp : Real.exp (-D ^ 2 / 8) ≤ Real.exp x := by
    apply Real.exp_le_exp.mpr
    dsimp only [D]
    rw [Real.sq_sqrt (by positivity)]
    linarith only [le_max_right 0 (-x)]
  calc
    _ ≤ scale * Real.exp (-D ^ 2 / 8) := by
      dsimp only [scale]
      rw [show Real.exp B * (8 * Real.exp (-D ^ 2 / 8)) * A =
        (Real.exp B * 8 * A) * Real.exp (-D ^ 2 / 8) by ring]
      gcongr
      linarith
    _ ≤ scale * Real.exp x := mul_le_mul_of_nonneg_left hExp hs.le
    _ ≤ δ / 12 := by rw [mul_comm]; exact (lt_div_iff₀ hs).mp hx |>.le

set_option maxHeartbeats 2200000 in
/-- The exact maximizer and its native wide density cap give the required
small displacement loss at the common physical coarse scale. -/
theorem exists_sparseProbeWarmQuarter_activeFarBudget {A B δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (b : Box) (a : SideLength) (T : Temperature)
      {m n : ℕ} (_hm : 0 < m) (S : Finset (Child n)) (coarse : Finset (Child m))
      {ε μ distance : ℝ} (_hε : 0 ≤ ε) (_hDistance : 0 ≤ distance)
      (_hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
      (j : Fin (b.particles + 1)) (k : ℕ) (_hLarge : halfPieces k < j.val),
      let w := sparseProbeQuarterField b.side S ε
      let v := Interaction.hardSphere a
      let P := b.withParticles j
      let l := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
      let η := canonicalStaticFieldTiltedLaw P v T w (-1)
      staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ j →
      μ * (halfPieces k : ℝ) / T.val ≤ B →
      SparseProbeQuarterWideDensityCaps b a T S ε μ distance (fun i : coarse ↦ torusMeshCenter b.side i.val) A →
      (∫ p, ((sparseProbeWarmFarOldRoots P coarse k (D * Real.sqrt l) p).card : ℝ) ∂η) ≤
        δ / 12 * ((coarse.card : ℝ) * torusMeshWidth b.side m ^ 3) := by
  obtain ⟨D, hD, hRate⟩ := exists_sparseProbeWarm_anchorTailCutoff (B := B) hA hδ
  refine ⟨D, hD, ?_⟩
  intro b a T m n hm S coarse ε μ distance hε hDistance hZ j k hLarge w v P l η hActive hFugacity hCap
  let r : Fin (b.particles + 1) := ⟨j.val - halfPieces k, (Nat.sub_le _ _).trans_lt j.isLt⟩
  let V := (coarse.card : ℝ) * torusMeshWidth b.side m ^ 3
  have hWidth : 0 ≤ torusMeshWidth b.side m := div_nonneg b.side.property.le (Nat.cast_nonneg _)
  have hV : 0 ≤ V := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hWidth _)
  have hl : 0 < l := mul_pos (by unfold halfPieces; positivity)
    (div_pos (inv_pos.mpr T.property) (by norm_num))
  have hC (x : Torus b.side) : |w x| ≤ ε / (torusMeshWidth b.side n) ^ 2 :=
    (abs_of_nonneg (sparseProbeQuarterField_nonneg b.side S hε x)).trans_le
      (sparseProbeQuarterField_le b.side S hε x)
  have hw := sparseProbeQuarterField_measurable b.side S ε
  have hRaw := lintegral_sparseProbeWarm_activeFarOldRoots_le_convolution b v T hZ hw hC
    (sparseProbeQuarterField_nonneg b.side S hε) coarse μ j k hLarge hD hActive
  have hSmooth := SparseProbeQuarterWideDensityCaps.lintegral_sparseProbeWarm_coarseConvolution_le
    b a T hm S coarse hDistance hCap r (show 0 < 2 * l by positivity)
  let roots := sparseProbeWarmFarOldRoots P coarse k (D * Real.sqrt l)
  have hBound : (∫⁻ p, (roots p).card ∂η) ≤ ENNReal.ofReal (δ / 12 * V) := by
    refine hRaw.trans ((mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr hFugacity)) le_rfl) hSmooth).trans ?_)
    rw [← ENNReal.ofReal_natCast coarse.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      show (coarse.card : ℝ) * torusMeshWidth b.side m ^ 3 = V from rfl]
    calc
      _ = ENNReal.ofReal ((Real.exp B * (8 * Real.exp (-D ^ 2 / 8)) * A) * V) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul hV]
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp B * (8 * Real.exp (-D ^ 2 / 8)))]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hRate hV)
  have hZj := wholePeriod_partition_pos_withParticles_le b v T hZ (Nat.le_of_lt_succ j.isLt)
  let _ : IsProbabilityMeasure (canonicalLoopMeasure P v T) := isProbabilityMeasure_canonicalLoopMeasure P v T hZj
  let _ : IsProbabilityMeasure η := isProbabilityMeasure_staticFieldTiltedLaw (canonicalLoopMeasure P v T)
    (measurable_canonicalStaticFieldOccupation P T hw) (abs_canonicalStaticFieldOccupation_le P T hC) _
  have hInt : Integrable (fun p ↦ ((roots p).card : ℝ)) η :=
    integrable_sparseProbeLabelCount roots (measurableSet_mem_sparseProbeWarmFarOldRoots P coarse k (D * Real.sqrt l))
  rw [show (∫⁻ p, (roots p).card ∂η) = ENNReal.ofReal (∫ p, ((roots p).card : ℝ) ∂η) by
    rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast]] at hBound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity : 0 ≤ δ / 12) hV)).mp hBound

set_option maxHeartbeats 2200000 in
/-- Fix the displacement threshold before shrinking the warm arm scale.
The exact wide cap then pays the displacement losses for every active
sector. The remaining inputs are coarse filling, the short thermal return
bound, and the physical cut's two occupancy tests. -/
theorem exists_sparseProbeWarmQuarter_activeSelectedSupply {A B δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (b : Box) (a : SideLength) (T : Temperature)
      {m n unit fine : ℕ} (_hm : 0 < m) (_hf : 0 < fine) (S : Finset (Child n)) (coarse : Finset (Child m))
      {ε μ distance clearance thermal : ℝ} (_hε : 0 ≤ ε) (_hDistance : 0 ≤ distance)
      (_hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
      (j : Fin (b.particles + 1)) (k M : ℕ) (_hLarge : halfPieces k < j.val),
      let w := sparseProbeQuarterField b.side S ε
      let v := Interaction.hardSphere a
      let P := b.withParticles j
      let l := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
      let η := canonicalStaticFieldTiltedLaw P v T w (-1)
      let ν := η.map (fun p ↦ p.2.1.1)
      let C := exchangeCoarseMeshRegion b.side coarse
      let V := (coarse.card : ℝ) * torusMeshWidth b.side m ^ 3
      let U (i : sparseProbeWarmAnchorCells b.side (n := unit) coarse) := torusMeshCell b.side i.val
      let F (i : sparseProbeWarmFineAnchorCells b.side (n := fine) coarse) :=
        halfShiftedTorusMeshCell b.side i.val.1 i.val.2
      staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ j →
      μ * (halfPieces k : ℝ) / T.val ≤ B →
      D * Real.sqrt l ≤ torusMeshWidth b.side m →
      4 * clearance < torusMeshWidth b.side fine / 2 →
      SparseProbeQuarterWideDensityCaps b a T S ε μ distance (fun i : coarse ↦ torusMeshCenter b.side i.val) A →
      (thermal + δ / 2) * V ≤ (∫ p, canonicalTerminalCount P C (fun _ ↦ univ) p ∂η) →
      (∑ l' ∈ Finset.range (halfPieces k),
        (freeTorusHeatKernel b.side ((l' + 1 : ℕ) * T.val⁻¹) 0 0).toReal *
          Real.exp (μ * (l' + 1 : ℕ) / T.val)) ≤ thermal + δ / 12 →
      2 * (exchangeNumberTailMean ν U M + ∑ i, ∫ z, (localMultipleCount (F i) z : ℝ) ∂ν) ≤ δ / 6 * V →
      ENNReal.ofReal (δ / 6 * V) ≤ ∫⁻ p,
        (sparseProbeWarmSelectedOldRoots P (n := unit) coarse k (D * Real.sqrt l) clearance M p).card ∂η := by
  obtain ⟨D, hD, hTail⟩ := exists_sparseProbeWarmQuarter_activeFarBudget (B := B) hA hδ
  refine ⟨D, hD, ?_⟩
  intro b a T m n unit fine hm hf S coarse ε μ distance clearance thermal hε hDistance hZ j k M hLarge
    w v P l η ν C V U F hActive hFugacity hR hFine hCap hCoarse hThermal hOcc
  exact lintegral_sparseProbeWarmQuarter_selectedSupply_ge b a T hm hf S coarse hε μ j k M hR hFine hZ
    hActive hCoarse hThermal (hTail b a T hm S coarse hε hDistance hZ j k hLarge hActive hFugacity hCap) hOcc

end
end BoseEinstein
