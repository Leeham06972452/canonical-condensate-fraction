import BoseEinstein.WarmBoundedQuarterLongSupplyParameters

/-! The bounded relative lower mean from native filling and occupancy. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness MarkedSegment OAI.HardSphere
open scoped ENNReal Classical Topology

noncomputable section

/-- Choose the displacement cutoff from the native wide cap before
choosing the arm duration. The cutoff does not require the active sector
to have more particles than the cycle threshold. -/
theorem exists_sparseProbeWarmBounded_relativeSupply_of_nativeOccupancy {A B δ : ℝ}
    (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (b : Box) (a : BoundedRepulsion) (T : Temperature) {m n fine : ℕ}
    (_hm : 0 < m) (_hf : 0 < fine) (S : Finset (Child n)) (coarse : Finset (Child m))
    {ε μ clearance thermal : ℝ} (_hε : 0 ≤ ε)
    (j : Fin (b.particles + 1)) (k M : ℕ),
    let P := b.withParticles j
    let v := Interaction.bounded a
    let w := sparseProbeQuarterField b.side S ε
    let η := canonicalStaticFieldTiltedLaw P v T w (-1)
    let ν := η.map (fun p ↦ p.2.1.1)
    let C := exchangeCoarseMeshRegion b.side coarse
    let H := torusMeshWidth b.side m
    let V := (coarse.card : ℝ) * H ^ 3
    let l := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
    let origin (i : coarse) := sparseProbeWarmCoarseOrigin b.side i.val
    let U (h : coarse × SparseProbeAnchorOffset H) := sparseProbeRelativeAnchorCell b.side H (origin h.1) h.2
    let F (i : sparseProbeWarmFineAnchorCells b.side (n := fine) coarse) := halfShiftedTorusMeshCell b.side i.val.1 i.val.2
    staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ j →
    μ * (halfPieces k : ℝ) / T.val ≤ B → D * Real.sqrt l ≤ H →
    4 * clearance < torusMeshWidth b.side fine / 2 →
    BoundedQuarterWideDensityCaps b a T S ε μ (6 * H) (fun i : coarse ↦ torusMeshCenter b.side i.val) A →
    (thermal + δ / 2) * V ≤ (∫ p, canonicalTerminalCount P C (fun _ ↦ univ) p ∂η) →
    (∑ l' ∈ Finset.range (halfPieces k),
      (freeTorusHeatKernel b.side ((l' + 1 : ℕ) * T.val⁻¹) 0 0).toReal *
        Real.exp (μ * (l' + 1 : ℕ) / T.val)) ≤ thermal + δ / 12 →
    2 * (exchangeNumberTailMean ν U M + ∑ i, ∫ z, (localMultipleCount (F i) z : ℝ) ∂ν) ≤ δ / 6 * V →
    ENNReal.ofReal (δ / 6 * V) ≤ ∑ i : coarse,
      ∫⁻ p, (sparseProbeWarmRelativeCoarseRoots P coarse origin k H (D * Real.sqrt l) clearance M i p.1 p.2.1).card ∂η := by
  obtain ⟨D, hD, hFar⟩ := exists_sparseProbeWarmBoundedQuarter_activeFarBudget (B := B) hA hδ
  refine ⟨D, hD, ?_⟩
  intro b a T m n fine hm hf S coarse ε μ clearance thermal hε j k M P v w η ν C H V l origin U F
    hActive hFugacity hR hFine hCap hCoarse hThermal hOcc
  have hH : 0 ≤ H := div_nonneg b.side.property.le (Nat.cast_nonneg _)
  refine lintegral_sparseProbeWarmBoundedQuarter_relativeSupply_ge b a T hm hf S coarse origin hε μ j k M
    hR hFine hActive hCoarse hThermal ?_ hOcc
  by_cases hLarge : halfPieces k < j.val
  · exact hFar b a T hm S coarse hε (by positivity : 0 ≤ 6 * H) j k hLarge hActive hFugacity hCap
  · have hEmpty (p : CanonicalLoopSample P) : sparseProbeWarmFarOldRoots P coarse k (D * Real.sqrt l) p = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      have hLong := ((Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2).2
      exact hLarge (hLong.trans_le (rootedCycleLength_le p.1 r))
    change (∫ p, ((sparseProbeWarmFarOldRoots P coarse k (D * Real.sqrt l) p).card : ℝ) ∂η) ≤ δ / 12 * V
    simp only [hEmpty, Finset.card_empty, Nat.cast_zero, integral_zero]
    exact mul_nonneg (div_nonneg hδ.le (by norm_num)) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hH _))


end
end BoseEinstein

