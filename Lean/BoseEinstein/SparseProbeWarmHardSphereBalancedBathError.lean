import BoseEinstein.SparseProbeWarmFixedOffsetChargeBounds

/-! The physical warm bath rejection estimate integrated over the
actual balanced quarter probes. -/

namespace BoseEinstein

open Set MeasureTheory MarkedSegment GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking
open scoped ENNReal Classical

noncomputable section

set_option maxHeartbeats 4200000 in
/-- The actual hard-sphere bath error in the warm sparse probe replant
is bounded after integrating over the true uniform-root measures. -/
theorem exists_sparseProbe_warmHardSphereBalancedBathError_le {Mμ R₀ β₀ : ℝ}
    (hMμ : 0 ≤ Mμ) (hR₀ : 0 ≤ R₀) (hβ₀ : 0 < β₀) (hβ₀₁ : β₀ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ K₁ : ℝ≥0∞, K₁ ≠ ∞ ∧ ∀ {buffer : ℝ}, 0 < buffer → ∃ K₂ : ℝ≥0∞, K₂ ≠ ∞ ∧
    ∀ {I Q : Type*} [Fintype I] [Fintype Q] [MeasurableSpace Q] [MeasurableSingletonClass Q]
      (full : Box) (a : SideLength) (T : Temperature) (k : ℕ)
    {n j₀ : ℕ} (hn : 0 < n) (hj₀ : j₀ + 1 ≤ full.particles) (S : Finset (Child n)) {ε μs A H u R rStay rClear : ℝ},
    0 ≤ ε → μs ≤ Mμ → 0 ≤ A → β₀ ≤ T.val⁻¹ → 2 * β₀ ≤ full.side.val ^ 2 →
    0 < interactionPartitionFunction full (.hardSphere a) T →
    0 < interactionPartitionFunction (full.withParticles j₀) (.hardSphere a) T →
    0 < interactionPartitionFunction (full.withParticles (j₀ + 1)) (.hardSphere a) T →
    0 < u → u ≤ 1 / 2 → u ^ 2 ≤ β₀ / 4 → 8 * u ^ 2 ≤ T.val⁻¹ / 2 → 1 ≤ H → 6 * H < full.side.val →
    0 ≤ R → R ≤ u * R₀ → 0 < rStay → 0 < rClear → rStay + R ≤ 1 →
    let τ := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
    8 * H ≤ τ →
    let b := full.withParticles (j₀ + 1)
    let v := Interaction.hardSphere a
    let w := sparseProbeQuarterField full.side S ε
    let q := ENNReal.ofReal (staticFieldSectorWeight full v T w (-1) μs ⟨j₀ + 1, by omega⟩)
    ∀ (origin : I → Point) (sites : I → Q ↪ Child n) (roots : I → CanonicalLoopSample b → Finset (Fin b.particles))
      (M : ℕ) (cutoff : Time),
    0 < (cutoff : ℝ) →
    let t := (T.val⁻¹ / 2) * (cutoff : ℝ)
    t ≤ β₀ / 4 → buffer + u ^ 2 ≤ t →
    SparseProbeQuarterWideDensityCaps full a T S ε μs (6 * H)
      (fun i ↦ localTorusPositionProject b.side (origin i)) A →
    (∀ i j x, x ∈ torusTrimmedMeshCell b.side (sites i j) (3 / 8) →
      ∀ l, dist (localTorusPositionProject b.side (origin i) l) (x l) ≤ 3 * H / 2) →
    (∀ i r, MeasurableSet {old | r ∈ roots i old}) →
    (∀ i old r, r ∈ roots i old → halfPieces k < rootedCycleLength old.1 r) →
    (∀ i old r, r ∈ roots i old → ∀ (d : Fin 2) l,
      dist (localTorusPositionProject b.side (origin i) l)
        (old.2.1.1 (sparseProbeWarmAnchorLabel b k d old r) l) ≤ 3 * H / 2) →
    let near := {p : Torus b.side × Torus b.side | torusDistance b.side p.1 p.2 ≤ R + rStay + rClear}
    (∀ old i r, r ∈ roots i old → ∀ c : SparseProbeAnchorOffset H, ∀ d : Fin 2,
      sparseProbeAnchorPass (fun i ↦ sparseProbeRelativeAnchorCell b.side H (origin i) c) near M old.2.1.1
        (sparseProbeWarmAnchorLabel b k d old r)) →
    let μ := canonicalStaticFieldTiltedLaw b v T w (-1)
    let D (i : I) := ⋃ j, torusTrimmedMeshCell b.side (sites i j) (3 / 8)
    let E := ENNReal.ofReal ((5 * H) ^ 3) * (Fintype.card I : ℝ≥0∞) * (M : ℝ≥0∞) *
      (2 * (ENNReal.ofReal (C * (Real.sqrt (2 * t) / rStay) ^ 3) +
        (ENNReal.ofReal (1 + 2 * A) * ENNReal.ofReal (4 * Real.pi * 4 ^ 3)) *
          (ENNReal.ofReal (Real.sqrt t / (rClear / 2)) * K₁)) +
        ENNReal.ofReal (4 * u * τ) * (ENNReal.ofReal (1 + 2 * A) * K₂))
    (∑ i, q * ∫⁻ old, ∑ r ∈ roots i old, sparseProbeWarmCanonicalBathError b T k old r (D i) R ∂μ) ≤
      E * ((Fintype.card Q : ℝ≥0∞) * ENNReal.ofReal ((torusMeshWidth b.side n / 4) ^ 3)) := by
  obtain ⟨C, hC, K₁, hK₁, hFixed⟩ := exists_sparseProbe_warmHardSphereFixedOffsetCharge_le hMμ hR₀ hβ₀ hβ₀₁
  refine ⟨C, hC, K₁, hK₁, ?_⟩
  intro buffer hBuffer
  obtain ⟨K₂, hK₂, hFixed⟩ := hFixed hBuffer
  refine ⟨K₂, hK₂, ?_⟩
  intro I Q _ _ _ _ full a T k n j₀ hn hj₀ S ε μs A H u R rStay rClear hε hμs hA hβ hSide hZ hZA hZB
    hu hu₁ huβ hMesh hH hL hR hRadius hrStay hrClear hStay τ hSpeed b v w q origin sites roots M cutoff hCutoff t ht hCutTime
    hWide hProbe hRoots hLong hGuard near hPass μ D E
  have hMesh₄ : 4 * u ^ 2 ≤ T.val⁻¹ / 2 := by nlinarith only [hMesh, sq_nonneg u]
  have hBuffer' : buffer < T.val⁻¹ / 2 := by linarith only [hCutTime, ht, sq_nonneg u, hβ, hβ₀]
  have : IsProbabilityMeasure (canonicalLoopMeasure b v T) := isProbabilityMeasure_canonicalLoopMeasure b v T hZB
  have : SFinite μ := Measure.withDensity.instSFinite
  let D₀ := torusTrimmedMeshCell b.side (fun _ ↦ ⟨0, hn⟩) (3 / 8)
  have hBound (j : Q) (z : Torus b.side) (hz : z ∈ D₀) :
      (∑ i, q * ∫⁻ old, ∑ r ∈ roots i old, sparseProbeWarmCanonicalBathCharge b T k r u buffer cutoff R
        (old, z + sparseProbeMeshCoreShift b.side (sites i j)) ∂μ) ≤ E := by
    let x (i : I) := z + sparseProbeMeshCoreShift b.side (sites i j)
    have hx (i : I) (l : Fin 3) : dist (localTorusPositionProject b.side (origin i) l) (x i l) ≤ 3 * H / 2 := by
      refine hProbe i j (x i) ?_ l
      rw [torusTrimmedMeshCell_eq_sparseProbeShiftedCore b.side hn (sites i j) (by norm_num)]
      change x i - sparseProbeMeshCoreShift b.side (sites i j) ∈ D₀
      simpa only [x, add_sub_cancel_right] using hz
    exact hFixed full a T k hj₀ S hε hμs hA hβ hSide hZ hZA hZB hu hu₁ huβ hMesh hH hL hR hRadius
      hrStay hrClear hStay hSpeed origin x roots M cutoff hCutoff ht hWide hx hRoots hLong hGuard hPass
  have h := sparseProbeWarmBalancedBathError_le_of_commonOffset b T k v w q E hn sites (by norm_num : (0 : ℝ) ≤ 3 / 8)
    roots hRoots hu cutoff hCutoff hMesh₄ hBuffer' hCutTime R hBound
  refine h.trans_eq ?_
  have hVol : (volume : Measure (Torus b.side)) D₀ = ENNReal.ofReal ((torusMeshWidth b.side n / 4) ^ 3) := by
    rw [volume_torusTrimmedMeshCell b.side hn _ (by norm_num : (0 : ℝ) ≤ 3 / 8) (by norm_num)]
    congr 2
    ring
  change E * ((Fintype.card Q : ℝ≥0∞) * (volume : Measure (Torus b.side)) D₀) = _
  rw [hVol]

end
end BoseEinstein
