import BoseEinstein.SparseProbeQuarterEnvelopeDoubling

/-! The exact quarter-cell field with physical mesh-site growth. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped Classical ENNReal

noncomputable section

/-- The finite active quarter-cell condition follows from sparse growth
of the selected mesh sites and the retained-root bath budget. -/
theorem exists_sparseProbeQuarterActiveDensity_bounded_of_meshBudget
    {C : ℝ≥0∞} (hC : C ≠ ∞) {ν a A : ℝ} (hν : ν < 1) (ha : 0 < a) (hA : 0 < A) :
    ∃ c F : ℝ, 0 < c ∧ 0 ≤ F ∧
      ∀ (b : Box) (v : BoundedRepulsion) (T : Temperature), 0 < interactionPartitionFunction b (.bounded v) T →
      ∀ {m : ℕ} (_hm : 0 < m) (S : Finset (Child m)) {ε μ density l t R K : ℝ}
        (_hε : 0 ≤ ε) (_hl : 0 < l) (ht : 0 < t), l + t = T.val⁻¹ / 2 →
      let radius := torusMeshWidth b.side m
      let inner := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
      let f := inner.indicator (fun _ ↦ (1 : ℝ))
      let w := fun x ↦ (ε / radius ^ 2) * f x
      radius ≤ K → 4 * K < b.side.val → t ≤ 4 * K ^ 2 →
      0 < R → a * R ^ 2 ≤ t → t ≤ A * R ^ 2 → t + t ≤ b.side.val ^ 2 →
      SparseTorusGrowth b.side (fun i : S ↦ torusMeshCenter b.side i.val) radius K C ν →
      ∀ (j : Fin (b.particles + 1)),
        staticFieldMaxSectorRatio b (.bounded v) T f (-(ε / radius ^ 2)) μ =
          staticFieldSectorRatio b (.bounded v) T f (-(ε / radius ^ 2)) μ j →
      let B := b.withParticles j
      ∀ (old : QuarterRetainedOldTest B (m := m)),
        (∀ τ σ root i, i ∈ S → Measurable (old τ σ root i)) →
        (∀ τ σ root i, i ∈ S → ∀ p, old τ σ root i p ≤ 1) →
        (∀ τ σ root i, i ∈ S → ∀ p, old τ σ root i p ≠ 0 →
          ∀ x ∈ sparseProbeCell B.side i (1 / 4), ∀ d : Fin 2,
            torusDistance B.side (staticProbeRootAnchor B τ σ root p.1.1.1.1 d) x ≤ 4 * R) →
      let W := quarterRetainedRootMean B (.bounded v) T l ht S w old
      let vol := (radius / 4) ^ 3
      let g := ENNReal.ofReal (c / R ^ 3)
      (ENNReal.ofReal (density * (volume : Measure (Torus b.side)).real inner) ≤
        g * ENNReal.ofReal ((1 - F * ε) * vol) * W (fun _ _ _ _ _ ↦ 1) -
          g * W (fun τ σ root i e ↦ ENNReal.ofReal (boundedQuarterCenteredBathLoss B v t τ σ root i e))) →
      sparseProbeQuarterActiveDensity b (.bounded v) T S ε μ density := by
  obtain ⟨c, F, hc, hF, h⟩ := exists_sparseProbeQuarterActiveDensity_bounded_of_centeredBudget
    (ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hC) hν ha hA
  refine ⟨c, F, hc, hF, ?_⟩
  intro b v T hZ m hm S ε μ density l t R K hε hl ht hClock radius inner f w hRK hSide hT hR hLo hHi hRoom
    hGrowth j hj B old hOld hOld₁ hNear W vol g hBudget
  obtain ⟨hDup, hEnv⟩ := sparseProbeQuarter_sameCouplingEnvelope b.side hm S hε hGrowth
  exact h b v T hZ hm S hε hl ht hClock hRK hSide hT hR hLo hHi hRoom
    (fun i : Fin 2 × S ↦ torusMeshCenter b.side i.2.val) hDup hEnv j hj old hOld hOld₁ hNear hBudget

end
end BoseEinstein
