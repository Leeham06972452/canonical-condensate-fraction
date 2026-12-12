import BoseEinstein.ShortProbeSingleCycleRelabel
import BoseEinstein.ShortProbePhysicalCycleRoot

/-! The unshifted thermal occupation exponential bound for the actual canonical law. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open OAI.HardSphere.PathCutoff (meshTime)
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 950000 in
/-- The sparse site geometry controls the exact free one-cycle marginal
at every canonical phase of every full cycle labelling. -/
theorem freePermutationLoopMeasure_singleCycle_weightedPhaseRoot_le_of_sparse (b : Box) (T : Temperature)
    (κ : Equiv.Perm (Fin b.particles)) (hCycle : canonicalShortCycleSets κ b.particles = {Finset.univ})
    {field : ℝ} (hfield : 0 ≤ field) {D : Set (Torus b.side)} (hD : MeasurableSet D)
    {r K dim η : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hdim : 2 < dim)
    (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 2) (M : ℝ≥0∞)
    (hMass : ∀ (c : Point) (δ : ℝ), r ≤ δ → δ ≤ K →
      ∫⁻ z in cube c δ, ENNReal.ofReal (D.indicator (fun _ ↦ field * T.val) (katoTorusProjection b.side z)) ≤
        M * ENNReal.ofReal ((2 * δ) ^ 3 * (r / δ) ^ dim))
    (hSmall : (ENNReal.ofReal (field * T.val) + bridgeKatoGaussianConstant * M) *
      ENNReal.ofReal (4 * r ^ 2 * (1 + (dim / 2 - 1)⁻¹)) ≤ ENNReal.ofReal η)
    (hLong : (b.particles : ℝ) * T.val⁻¹ ≤ 4 * K ^ 2)
    (i : Fin b.particles) (s : Time) (side : Bool) :
    (∫⁻ p, D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (canonicalLoopHalfPath b T side (κ, p) s i) *
      ENNReal.ofReal (Real.exp (field * canonicalCycleProbeCount b T D Finset.univ (κ, p)))
      ∂freePermutationLoopMeasure b (T.val⁻¹ / 2) κ) ≤
        ENNReal.ofReal ((1 + 2 * η) * (volume : Measure (Torus b.side)).real D) *
          freeTorusHeatKernel b.side (b.particles * T.val⁻¹) 0 0 := by
  obtain ⟨j, hRelabel⟩ := lintegral_singleCycle_weightedPhase_eq_finRotate b T κ hCycle hD hD field i s side
  rw [hRelabel]
  let ρ := finRotate b.particles
  let d : {t : ℝ // 0 < t} := ⟨T.val⁻¹ / 2, div_pos (inv_pos.mpr T.property) (by norm_num)⟩
  let n := 2 * b.particles - 1
  have hN : n + 1 = 2 * b.particles := by
    have hi := i.isLt
    dsimp only [n]
    omega
  have hn : (List.replicate n d).length + 1 = 2 * b.particles := by simpa only [List.length_replicate] using hN
  let c := !side
  let q := meshTime (shortProbeCycleSlotIndex hn (c, j)) (if c then reverseTime s else s)
  let t := (openArmChainDuration d (List.replicate n d)).val
  have ht : 0 < t := (openArmChainDuration d (List.replicate n d)).property
  have htEq : t = b.particles * T.val⁻¹ := by
    have hNr : (n : ℝ) + 1 = 2 * b.particles := by exact_mod_cast hN
    change (openArmChainDuration d (List.replicate n d)).val = _
    rw [openArmChainDuration_replicate, hNr]
    change 2 * (b.particles : ℝ) * (T.val⁻¹ / 2) = b.particles * T.val⁻¹
    ring
  have hHalf (p : LoopPathSample b) : canonicalLoopHalfPath b T side (ρ, p) =
    if c then firstOccupationBranch b d.val p else secondOccupationBranch b d.val ρ p := by
    cases side <;> rfl
  have hOcc (p : LoopPathSample b) : field * canonicalCycleProbeCount b T D Finset.univ (ρ, p) =
      (field * T.val) * shortCycleOccupationTime b d.val ρ D p := by
    rw [canonicalCycleProbeCount_univ_eq_temperature_mul_time, mul_assoc]
  have hExact := lintegral_finRotate_weightedPhase_eq_pinned b d n hn (field * T.val) hD hD j s c
  have hSparse := lintegral_shortProbeDiagonalPinned_weightedPhase_le_of_sparse b.side
    (mul_nonneg hfield T.property.le) hD hD q hr hK hdim hη₀ hη M hMass hSmall ht (htEq ▸ hLong)
  calc
    _ = ∫⁻ p, D.indicator (fun _ ↦ (1 : ℝ≥0∞))
        ((if c then firstOccupationBranch b d.val p else secondOccupationBranch b d.val ρ p) s j) *
        ENNReal.ofReal (Real.exp ((field * T.val) * shortCycleOccupationTime b d.val ρ D p))
        ∂freePermutationLoopMeasure b d.val ρ := by
      apply lintegral_congr
      intro p
      rw [hHalf p, hOcc p]
    _ ≤ (volume : Measure (Torus b.side)) D * freeTorusHeatKernel b.side t 0 0 * ENNReal.ofReal (1 + 2 * η) :=
      hExact.trans_le hSparse
    _ = _ := by
      rw [htEq, ENNReal.ofReal_mul (by linarith : 0 ≤ 1 + 2 * η), measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
      ac_rfl

/-- The occupation exponential in the canonical interacting ensemble uses
the ordinary fugacity-weighted thermal sum. The local sparse occupation
changes the multiplicative prefactor by at most twice its Kato constant. -/
theorem mgf_canonicalShortCycleProbeCount_le_of_sparseThermalFraction (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (Q : ℕ) {field : ℝ} (hfield : 0 ≤ field)
    {μ thermal : ℝ}
    (hRatio : ∀ k ≤ b.particles,
      ENNReal.ofReal (interactionPartitionFunction (b.withParticles (b.particles - k)) v T) /
        ENNReal.ofReal (interactionPartitionFunction b v T) ≤ ENNReal.ofReal (Real.exp (T.val⁻¹ * μ * k)))
    (hThermal : (∑ j : Fin Q, Real.exp (T.val⁻¹ * μ * (j.val + 1 : ℕ)) *
      (freeTorusHeatKernel b.side ((j.val + 1 : ℕ) * T.val⁻¹) 0 0).toReal) ≤ thermal)
    {r K dim η : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hdim : 2 < dim)
    (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 2) (M : ℝ≥0∞)
    (hMass : ∀ (c : Point) (δ : ℝ), r ≤ δ → δ ≤ K →
      ∫⁻ z in cube c δ, ENNReal.ofReal (D.indicator (fun _ ↦ field * T.val) (katoTorusProjection b.side z)) ≤
        M * ENNReal.ofReal ((2 * δ) ^ 3 * (r / δ) ^ dim))
    (hSmall : (ENNReal.ofReal (field * T.val) + bridgeKatoGaussianConstant * M) *
      ENNReal.ofReal (4 * r ^ 2 * (1 + (dim / 2 - 1)⁻¹)) ≤ ENNReal.ofReal η)
    (hLong : (Q : ℝ) * T.val⁻¹ ≤ 4 * K ^ 2) :
      mgf (canonicalShortCycleProbeCount b T D Q) (canonicalLoopMeasure b v T) field ≤
        Real.exp (field * ((1 + 2 * η) * (volume : Measure (Torus b.side)).real D) * thermal) := by
  apply mgf_canonicalShortCycleProbeCount_le_of_weightedRootThermalBound b v T hZ hD Q hfield
    (mul_nonneg (by norm_num) hη₀) hRatio hThermal
  intro d _ hd κ hCycle B i s side
  exact freePermutationLoopMeasure_singleCycle_weightedPhaseRoot_le_of_sparse B T κ hCycle
    hfield hD hr hK hdim hη₀ hη M hMass hSmall
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast hd : (d : ℝ) ≤ Q) (inv_nonneg.mpr T.property.le)).trans hLong)
    i s side

end
end BoseEinstein
