import BoseEinstein.SparseProbeWarmActiveLongDensity
import BoseEinstein.SparseProbeWarmBoundedQuarterRelativeSelection

/-! The finite warm hard-sphere long-root density on the original
quarter probes with the same relative anchor tests as the bath. -/

namespace BoseEinstein

open Set MeasureTheory GoodSiteRouting MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

set_option maxHeartbeats 6000000 in
/-- The actual warm hard-sphere relative roots supply the positive long
density after the coarse supply and contact budgets hold. -/
theorem exists_sparseProbeWarmHardSphere_activeRelativeDensity {A₀ : ℝ≥0∞} (hA₀ : A₀ ≠ ∞)
    {ν t₀ Mμ R₀ β₀ δ : ℝ} (hν : ν < 1) (ht₀ : 0 < t₀) (hMμ : 0 ≤ Mμ) (hR₀ : 0 ≤ R₀)
    (hβ₀ : 0 < β₀) (hβ₀₁ : β₀ ≤ 1) (hδ : 0 < δ) :
    ∃ B J C : ℝ, 0 ≤ B ∧ 0 ≤ J ∧ 0 ≤ C ∧ ∃ K₁ : ℝ≥0∞, K₁ ≠ ∞ ∧
    ∀ {buffer : ℝ}, 0 < buffer → ∃ K₂ : ℝ≥0∞, K₂ ≠ ∞ ∧
    ∀ {c₀ c₁ : ℝ}, 0 < c₀ → 0 < c₁ → ∃ density : ℝ, 0 < density ∧
    ∀ {Q : Type*} [Fintype Q] [MeasurableSpace Q] [MeasurableSingletonClass Q]
      (full : Box) (a : SideLength) (T : Temperature) (k : ℕ) {m n j₀ : ℕ}
      (hm : 0 < m) (hn : 0 < n) (hj₀ : j₀ + 1 ≤ full.particles) (coarse : Finset (Child m))
      (sites : coarse × Q ↪ Child n) {ε μs A K u R rStay rClear clearance : ℝ},
    0 ≤ ε → μs ≤ Mμ → 0 ≤ A → β₀ ≤ T.val⁻¹ → 2 * β₀ ≤ full.side.val ^ 2 →
    0 < interactionPartitionFunction full (.hardSphere a) T →
    let H := torusMeshWidth full.side m
    0 < u → u ≤ 1 / 2 → u ^ 2 ≤ β₀ / 4 → 8 * u ^ 2 ≤ T.val⁻¹ / 2 → 1 ≤ H → 6 * H < full.side.val →
    a.val ≤ u * R₀ → 0 < rStay → 0 < rClear → rStay + a.val ≤ 1 → a.val + rStay + rClear ≤ 4 * clearance → R ≤ H →
    let r := torusMeshWidth full.side n
    let S := Finset.univ.map sites
    r ≤ K → 4 * K < full.side.val → t₀ ≤ T.val⁻¹ / 2 →
    SparseTorusGrowth full.side (fun i : S ↦ torusMeshCenter full.side i.val) r K A₀ ν →
    let τ := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
    τ ≤ 4 * K ^ 2 → c₀ * H ^ 2 ≤ τ → τ ≤ c₁ * H ^ 2 → τ + τ ≤ full.side.val ^ 2 → 8 * H ≤ τ →
    let j : Fin (full.particles + 1) := ⟨j₀ + 1, by omega⟩
    let b := full.withParticles j
    let v := Interaction.hardSphere a
    let w := sparseProbeQuarterField full.side S ε
    staticFieldMaxSectorRatio full v T w (-1) μs = staticFieldSectorRatio full v T w (-1) μs j →
    let μ := canonicalStaticFieldTiltedLaw b v T w (-1)
    let origin (i : coarse) := sparseProbeWarmCoarseOrigin b.side i.val
    ∀ (M : ℕ) (cutoff : Time), 0 < (cutoff : ℝ) →
    let t := (T.val⁻¹ / 2) * (cutoff : ℝ)
    t ≤ β₀ / 4 → buffer + u ^ 2 ≤ t →
    SparseProbeQuarterWideDensityCaps full a T S ε μs (6 * H) (fun i : coarse ↦ torusMeshCenter b.side i.val) A →
    (∀ i q, torusTrimmedMeshCell b.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell b.side i.val) →
    let roots (i : coarse) (p : CanonicalLoopSample b) :=
      sparseProbeWarmRelativeCoarseRoots b coarse origin k H R clearance M i p.1 p.2.1
    ENNReal.ofReal (δ / 6 * (coarse.card : ℝ) * H ^ 3) ≤ ∑ i, ∫⁻ p, ((roots i p).card : ℝ≥0∞) ∂μ →
    sparseProbeWarmBathCoefficient C A H u τ t rStay rClear coarse.card M K₁ K₂ ≤
      ENNReal.ofReal (δ / 24 * (coarse.card : ℝ) * H ^ 3) →
    let G := 8 * H / Real.sqrt (2 * τ)
    let count := sparseWarmPhysicalMeshSize u (T.val⁻¹ / 2)
    let err := (((count * (2 * halfPieces k) ^ 2 : ℕ) : ℝ≥0∞) *
      sparseWarmSelfWindingTail b.side.val (Real.sqrt (2 * τ)) G).toReal
    1 / 2 ≤ (1 - B * (Real.exp (1 / 4) * ε)) - (J * u * τ + err) →
    let region := sparseProbeRegion b.side S (1 / 4)
    density * (volume : Measure (Torus b.side)).real region ≤
      ∫ p, ((canonicalTerminalLongLabels b region (halfPieces k) p).card : ℝ) ∂μ := by
  obtain ⟨B, J, C, hB, hJ, hC, K₁, hK₁, hGain⟩ :=
    exists_sparseProbeWarmHardSphereQuarter_gain hA₀ hν ht₀ hMμ hR₀ hβ₀ hβ₀₁
  refine ⟨B, J, C, hB, hJ, hC, K₁, hK₁, ?_⟩
  intro buffer hBuffer
  obtain ⟨K₂, hK₂, hGain⟩ := hGain hBuffer
  refine ⟨K₂, hK₂, ?_⟩
  intro c₀ c₁ hc₀ hc₁
  obtain ⟨c, hc, hGain⟩ := hGain hc₀ hc₁
  refine ⟨c * δ / 24, by positivity, ?_⟩
  intro Q _ _ _ full a T k m n j₀ hm hn hj₀ coarse sites ε μs A K u R rStay rClear clearance hε hμs hA hβ hSide hZ
    H hu hu₁ huβ hMesh hH hL hRadius hrStay hrClear hStay hGap hR r S hrK hKSide ht₀' hGrowth τ hUpper hLow hHi hRoom
    hSpeed j b v w hActive μ origin M cutoff hCutoff t ht hCutTime hWide hHome roots hSupply hE G count err hDry region
  let f (i : coarse) : Q ↪ Child n := ⟨fun y ↦ sites (i, y), fun x y h ↦ congrArg Prod.snd (sites.injective h)⟩
  let E := sparseProbeWarmBathCoefficient C A H u τ t rStay rClear coarse.card M K₁ K₂
  let dry := (1 - B * (Real.exp (1 / 4) * ε)) - (J * u * τ + err)
  have hZA := wholePeriod_partition_pos_withParticles_le full v T hZ (Nat.le_trans (Nat.le_succ _) hj₀)
  have hZB := wholePeriod_partition_pos_withParticles_le full v T hZ hj₀
  have hf : Function.Injective (fun z : coarse × Q ↦ f z.1 z.2) := by
    intro x y h
    apply sites.injective
    exact h
  have hCover (i : Child n) : i ∈ S ↔ ∃ x y, f x y = i := by
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and]
    exact Prod.exists
  have hRoots (i : coarse) (r : Fin b.particles) : MeasurableSet {p | r ∈ roots i p} := by
    have h : Measurable (fun p : CanonicalLoopSample b ↦ if r ∈ roots i p then (1 : ℝ≥0∞) else 0) := by
      apply measurable_from_prod_countable_right
      intro σ
      exact measurable_const.ite ((measurableSet_mem_sparseProbeWarmRelativeCoarseRoots b coarse origin k H R clearance M i σ r).preimage
        measurable_fst) measurable_const
    convert h (measurableSet_singleton 1) using 1
    ext p
    by_cases hp : r ∈ roots i p <;> simp [hp]
  have hSpec (i : coarse) (p : CanonicalLoopSample b) (r : Fin b.particles) (hr : r ∈ roots i p) :=
    sparseProbeWarmRelativeCoarseRoots_guard b coarse origin k M i p r hR hr
  have hCount := hGain full a T k hn hj₀ S hε hμs hA hβ hSide hZ hZA hZB hu hu₁ huβ hMesh hH hL hRadius hrStay hrClear
    hStay hrK hKSide ht₀' hGrowth hUpper hLow hHi hRoom hSpeed origin f roots M cutoff hf hCutoff ht hCutTime hWide
    (fun i q x hx d ↦ sparseProbeWarmCoarseOrigin_target b.side i.val le_rfl (hHome i q hx) d)
    hRoots (fun _ _ ↦ rfl) (fun i p r hr ↦ (hSpec i p r hr).1) (fun i p r hr d ↦ (hSpec i p r hr).2 d)
    (fun p i r hr c d ↦ sparseProbeWarmRelativeCoarseRoots_pass b coarse origin k M i p r hr hGap c d)
    (fun i p r hr x hx d ↦ by
      obtain ⟨q, hq⟩ := mem_iUnion.mp hx
      exact torusDistance_le_four_mul_of_mem_sparseProbeGuard b.side hm i.val (hHome i q hq) ((hSpec i p r hr).2 d))
  refine sparseProbeWarmHardSphere_activeQuarterLong_ge_of_budget full a T hZ j hn S hε μs k f hf hCover hc
    (by linarith only [hH]) hδ hDry E hActive roots ?_ ?_ ?_
  · simpa only [Fintype.card_coe] using hSupply
  · simpa only [E, Fintype.card_coe] using hE
  · simpa only [Fintype.card_coe, E, sparseProbeWarmBathCoefficient, dry, err, count, G] using hCount

end
end BoseEinstein
