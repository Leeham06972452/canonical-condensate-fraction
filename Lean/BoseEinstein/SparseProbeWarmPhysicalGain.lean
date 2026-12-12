import BoseEinstein.SparseProbeWarmEndpointRecords

/-! Apply the hard-sphere warm replant comparison on each fibre carrying
an actual retained old root, and integrate over the original tilted law. -/

namespace BoseEinstein

open Set MeasureTheory MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal Classical

open private SparseWarmPiece from BoseEinstein.SparseProbeWarmSelfContactUnion
open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect

noncomputable section

/-- In a fibre with a retained endpoint record, the unchanged anchors
are the two actual midpoint particles of that record. -/
theorem sparseProbeWarm_anchor_near_of_retained_fibre {b : Box} (T : Temperature) (k : ℕ)
    (r : Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) (hσ : halfPieces k < rootedCycleLength σ r)
    (D : Set (Torus b.side)) (H : ℝ) (roots : CanonicalLoopSample b → Finset (Fin b.particles))
    (hNear : ∀ p, r ∈ roots p → ∀ x ∈ D, ∀ d : Fin 2,
      torusDistance b.side (p.2.1.1 (sparseProbeWarmAnchorLabel b k d p r)) x ≤ 4 * H) :
    let s := sparseWholePeriodStitch b T k σ r hσ
    let root := sparseWholePeriodActiveRoot b T k σ r hσ
    ∀ (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray) (y : Torus b.side) (ω : s.ArmArray),
      let pp := s.reconstruct (s.sparseRootInsert root z y, (ξ, ω))
      r ∈ roots (sparseProbeEndpointRecord b σ pp.1) →
      ∀ x ∈ D, ∀ d : Bool, torusDistance b.side (s.sparseWholePeriodAnchor root z d) x ≤ 4 * H := by
  intro s root z ξ y ω pp hOld x hx d
  let p := sparseProbeEndpointRecord b σ pp.1
  have hExterior := congrArg Prod.fst (s.sparseRootExterior_reconstruct root z y ξ ω)
  have hAnchor (e : Fin 2) : s.sparseWholePeriodAnchor root z (e = 0) =
      p.2.1.1 (sparseProbeWarmAnchorLabel b k e p r) := by
    have h := sparseWholePeriodAnchor_eq_warmAnchorLabel b T k p r hσ e
    change (s.splitRootExposed root (s.vertexRecords p.2.1).2).2 = z at hExterior
    change s.sparseWholePeriodAnchor root (s.splitRootExposed root (s.vertexRecords p.2.1).2).2 (e = 0) = _ at h
    rwa [hExterior] at h
  cases d
  · have hd : decide ((1 : Fin 2) = 0) = false := by decide
    simpa only [← hAnchor 1, hd] using hNear p hOld x hx 1
  · simpa [← hAnchor 0] using hNear p hOld x hx 0

set_option maxHeartbeats 4200000 in
/-- The exact warm hard-sphere gain, including field and microscopic
self loss, has the claimed old-root average on disjoint physical probes. -/
theorem exists_sparseProbeWarmHardSphere_retainedGain_le_longCount_add_bath
    {A : ℝ≥0∞} (hA : A ≠ ∞) {ν t₀ R₀ : ℝ} (hν : ν < 1) (ht₀ : 0 < t₀) (hR₀ : 0 ≤ R₀) :
    ∃ B J : ℝ, 0 ≤ B ∧ 0 ≤ J ∧ ∀ {c₀ c₁ : ℝ}, 0 < c₀ → 0 < c₁ → ∃ c : ℝ, 0 < c ∧
    ∀ {I S : Type*} [Fintype I] [Fintype S] (b : Box) (a : SideLength) (T : Temperature) (k : ℕ)
      (sites : S → Torus b.side) {r K H : ℝ},
    0 < r → r ≤ K → 4 * K < b.side.val → t₀ ≤ T.val⁻¹ / 2 → SparseTorusGrowth b.side sites r K A ν →
    let τ := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
    τ ≤ 4 * K ^ 2 → 0 < H → c₀ * H ^ 2 ≤ τ → τ ≤ c₁ * H ^ 2 → τ + τ ≤ b.side.val ^ 2 → 8 * H ≤ τ →
    ∀ {ε : ℝ}, 0 ≤ ε → ∀ {w : Torus b.side → ℝ}, Measurable w → (∀ x, 0 ≤ w x) →
    ∀ {M : ℝ}, (∀ x, |w x| ≤ M) →
    (∀ x, ENNReal.ofReal (w x) ≤ ENNReal.ofReal (ε / r ^ 2) * sparseTorusEnvelope b.side r sites x) →
    ∀ {u : ℝ}, 0 < u → u ≤ 1 → a.val ≤ R₀ * u → 4 * u ^ 2 ≤ T.val⁻¹ / 2 →
    0 < interactionPartitionFunction b (.hardSphere a) T →
    ∀ (D : I → Set (Torus b.side)) (V : ℝ), (∀ i, MeasurableSet (D i)) →
    Pairwise (fun i j ↦ Disjoint (D i) (D j)) → (∀ i, (volume : Measure (Torus b.side)).real (D i) = V) →
    ∀ (roots : I → CanonicalLoopSample b → Finset (Fin b.particles)),
    (∀ i r, MeasurableSet {p | r ∈ roots i p}) →
    (∀ i (p : CanonicalLoopSample b), roots i (sparseProbeEndpointRecord b p.1 p.2.1) = roots i p) →
    (∀ i p r, r ∈ roots i p → halfPieces k < rootedCycleLength p.1 r) →
    (∀ i p r, r ∈ roots i p → ∀ x ∈ D i, ∀ d : Fin 2,
      torusDistance b.side (p.2.1.1 (sparseProbeWarmAnchorLabel b k d p r)) x ≤ 4 * H) →
    ∀ q : ℝ≥0∞,
    let G := 8 * H / Real.sqrt (2 * τ)
    let m := sparseWarmPhysicalMeshSize u (T.val⁻¹ / 2)
    let err := (((m * (2 * halfPieces k) ^ 2 : ℕ) : ℝ≥0∞) *
      sparseWarmSelfWindingTail b.side.val (Real.sqrt (2 * τ)) G).toReal
    let mass := ((1 - B * ε) - (J * u * τ + err)) * V
    let gain := ENNReal.ofReal (c / H ^ 3)
    let μ := canonicalStaticFieldTiltedLaw b (.hardSphere a) T w (-1)
    (gain * ENNReal.ofReal mass) * (∑ i, q * ∫⁻ p, ((roots i p).card : ℝ≥0∞) ∂μ) ≤
      q * (∫⁻ p, ((canonicalTerminalLongLabels b (⋃ i, D i) (halfPieces k) p).card : ℝ≥0∞) ∂μ) +
      gain * (∑ i, q * ∫⁻ p, ∑ r ∈ roots i p, sparseProbeWarmCanonicalBathError b T k p r (D i) a.val ∂μ) := by
  obtain ⟨B, J, hB, hJ, hReplant⟩ :=
    exists_sparseWholePeriodHardSphereRootMass_replant_bath hA hν ht₀ hR₀
  refine ⟨B, J, hB, hJ, ?_⟩
  intro c₀ c₁ hc₀ hc₁
  obtain ⟨c, hc, hReplant⟩ := hReplant hc₀ hc₁
  refine ⟨c, hc, ?_⟩
  intro I S _ _ b a T k sites r K H hr hrK hSide ht₀' hGrowth τ hUpper hH hLow hHi hRoom hSpeed
    ε hε w hw hw₀ M hM hSparse u hu hu₁ hRadius hMesh hZ D V hD hDisj hV roots hRoots hEnds hLong hNear q
    G m err mass gain μ
  refine sparseProbeWarm_retainedGain_le_longCount_add_bath b a T hZ hw hM k D hD hDisj q gain
    ENNReal.ofReal_ne_top mass roots hRoots hLong (sparseProbeWarmEndpointOldTest b roots)
    (measurable_sparseProbeWarmEndpointOldTest b roots hRoots)
    (sparseProbeWarmEndpointOldTest_chronological b T roots hEnds) ?_
  intro i j σ hσ s root z ξ
  let old := sparseProbeWarmEndpointOldTest b roots i j σ
  have hτ : s.armDuration.val = τ := s.armDuration_val
  have ht : s.halfTime.val = T.val⁻¹ / 2 := rfl
  by_cases hOld : ∃ y ω, j ∈ roots i (sparseProbeEndpointRecord b σ
      (s.reconstruct (s.sparseRootInsert root z y, (ξ, ω))).1)
  · obtain ⟨y, ω, hy⟩ := hOld
    have hNear' := sparseProbeWarm_anchor_near_of_retained_fibre T k j σ hσ (D i) H (roots i)
      (fun p hp ↦ hNear i p j hp) z ξ y ω hy
    have hSqrt : 0 < Real.sqrt (2 * τ) := Real.sqrt_pos_of_pos (by linarith only [hSpeed, hH])
    have hG : 0 ≤ G := div_nonneg (by positivity) hSqrt.le
    have hGSpeed : G * Real.sqrt (2 * s.armDuration.val) ≤ s.armDuration.val := by
      rw [hτ, div_mul_cancel₀ _ hSqrt.ne']
      exact hSpeed
    have hGPins (x : Torus b.side) (hx : x ∈ D i) (d : Fin 2) :
        torusDistance b.side (s.sparseWholePeriodAnchor root z (sparseRootArmIndex s root d).2) x ≤
          (G / 2) * Real.sqrt (2 * s.armDuration.val) := by
      have hCoeff : (G / 2) * Real.sqrt (2 * s.armDuration.val) = 4 * H := by
        rw [hτ, div_mul_eq_mul_div]
        change (8 * H / Real.sqrt (2 * τ)) * Real.sqrt (2 * τ) / 2 = 4 * H
        rw [div_mul_cancel₀ _ hSqrt.ne']
        ring
      rw [hCoeff]
      exact hNear' x hx _
    have hApply := hReplant s root a sites hr hrK hSide (ht ▸ ht₀') (hτ ▸ hUpper) hGrowth hH
      (hτ ▸ hLow) (hτ ▸ hHi) (hτ ▸ hRoom) hε hw hw₀ hM hSparse (z, ξ) (hD i) hNear'
      hG hGSpeed hGPins hu hu₁ hRadius (ht ▸ hMesh) old (sparseProbeWarmEndpointOldTest_le_one b roots i j σ)
    have hCard : Fintype.card (SparseWarmPiece s) = 2 * halfPieces k := by
      simp only [SparseWarmPiece, Fintype.card_prod, Fintype.card_fin, s.pieceCount]
    unfold sparseWholePeriodTiltedTest
    simpa only [sparseProbeWarmExteriorGain, sparseWholePeriodHalfTime, hτ, ht, hCard, hV, m, err, mass, gain, old]
      using hApply
  · have hZero := s.sparseWholePeriodRootMass_eq_zero_of_fibre root (.hardSphere a)
      (sparseWholePeriodTiltedTest b T w old) z ξ (fun y ω ↦ by
        have hNo : j ∉ roots i (sparseProbeEndpointRecord b σ
            (s.reconstruct (s.sparseRootInsert root z y, (ξ, ω))).1) := fun h ↦ hOld ⟨y, ω, h⟩
        simp only [old, sparseWholePeriodTiltedTest, sparseProbeWarmEndpointOldTest, hNo, ite_false, mul_zero])
    rw [hZero, mul_zero]
    exact bot_le

end
end BoseEinstein
