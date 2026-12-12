import BoseEinstein.CanonicalSubperiodTerminalPhysicalPairWeights

/-! # The terminal unary law on the common measured cell index -/

namespace BoseEinstein

open MeasureTheory OpenArmFreezeContext GoodSiteRouting Set
open scoped ENNReal

noncomputable section

variable (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

set_option maxHeartbeats 1500000 in
/-- The global unary law uses exactly the same strata and normalization
as the closed cell environment. Within each cell it has the actual
compact-label deletion components with uniform original names. -/
theorem canonicalSubperiodTerminalUnaryRemainderMeasure_eq_cellOrbitSum
    (hl : 0 < l) (T : Temperature) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {m : ℕ} (hm : 0 < m) (site : Child m) {α : ℝ} (hα : 0 < α)
    (Q : Set (Torus b.side)) (hQ : 0 < (volume : Measure (Torus b.side)).real Q) :
    canonicalSubperiodTerminalUnaryRemainderMeasure v l hr radius regularity clearance anchorCap
      visitorCap baseline fill T (subperiodTerminalSiteRetention site) q (torusMeshWidth b.side m) α Q =
    ∑ k : (Σ j, CanonicalSubperiodPairCellCode b j m), canonicalSubperiodPairFibreWeight b v T k.1 •
      canonicalSubperiodPairTerminalCellOrbitMeasure b k.1 v l hr radius regularity clearance anchorCap
        visitorCap baseline fill q hm k.2 site (α * (volume : Measure (Torus b.side)).real Q) Q := by
  rw [canonicalSubperiodTerminalUnaryRemainderMeasure_eq_pairOrbitSum b v l hr radius regularity
    clearance anchorCap visitorCap baseline fill hl T hq hq₁ site (torusMeshWidth b.side m) hα Q hQ]
  dsimp only
  let N := canonicalSubperiodLiftedNormalization b v T
  have hFac : 0 < (b.particles.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hNorm : (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ *
      (b.particles.factorial : ℝ≥0∞)⁻¹ * (b.particles.factorial : ℝ≥0∞)⁻¹ = N := by
    dsimp only [N, canonicalSubperiodLiftedNormalization]
    rw [ENNReal.ofReal_inv_of_pos hFac, ENNReal.ofReal_natCast, pow_two, mul_assoc]
  rw [hNorm, Fintype.sum_sigma]
  simp only [canonicalSubperiodPairFibreWeight, mul_smul, ← Finset.smul_sum]
  change N • _ = N • _
  congr 1
  simp only [Fintype.sum_sigma]
  refine Finset.sum_congr rfl ?_
  intro frozen _
  refine Finset.sum_congr rfl ?_
  intro selected _
  refine Finset.sum_congr rfl fun left _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun right _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun pairing _ ↦ ?_
  let j : CanonicalSubperiodPairStratum b := ⟨⟨frozen, selected⟩, left, right, pairing⟩
  rw [canonicalSubperiodPairTerminalHomeOrbitMeasure_eq_cellOrbitSum b j v l hr radius regularity
    clearance anchorCap visitorCap baseline fill hl q hm site (α * (volume : Measure (Torus b.side)).real Q) Q]
  simp only [Fintype.sum_sigma, Finset.smul_sum]
  rfl

end
end BoseEinstein
