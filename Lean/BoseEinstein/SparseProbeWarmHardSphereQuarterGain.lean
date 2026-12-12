import BoseEinstein.SparseProbeWarmBalancedTargets
import BoseEinstein.SparseProbeQuarterFieldEnvelope

/-! Read the warm hard-sphere gain on the actual balanced quarter targets,
with both exact path losses and the true sector weights. -/

namespace BoseEinstein

open Set MeasureTheory GoodSiteRouting MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal Classical

open private torusMeshWidth_pos from BoseEinstein.TorusUniformMesh

noncomputable section

set_option maxHeartbeats 5200000 in
/-- The original warm quarter probe has the replant contribution of the
retained coarse supply, reduced by the quantitative initial and bulk bath costs. -/
theorem exists_sparseProbeWarmHardSphereQuarter_gain {A₀ : ℝ≥0∞} (hA₀ : A₀ ≠ ∞)
    {ν t₀ Mμ R₀ β₀ : ℝ} (hν : ν < 1) (ht₀ : 0 < t₀) (hMμ : 0 ≤ Mμ) (hR₀ : 0 ≤ R₀)
    (hβ₀ : 0 < β₀) (hβ₀₁ : β₀ ≤ 1) :
    ∃ B J C : ℝ, 0 ≤ B ∧ 0 ≤ J ∧ 0 ≤ C ∧ ∃ K₁ : ℝ≥0∞, K₁ ≠ ∞ ∧
    ∀ {buffer : ℝ}, 0 < buffer → ∃ K₂ : ℝ≥0∞, K₂ ≠ ∞ ∧
    ∀ {c₀ c₁ : ℝ}, 0 < c₀ → 0 < c₁ → ∃ c : ℝ, 0 < c ∧
    ∀ {I Q : Type*} [Fintype I] [Fintype Q] [MeasurableSpace Q] [MeasurableSingletonClass Q]
      (full : Box) (a : SideLength) (T : Temperature) (k : ℕ) {n j₀ : ℕ}
      (hn : 0 < n) (hj₀ : j₀ + 1 ≤ full.particles) (S : Finset (Child n)) {ε μs A H K u rStay rClear : ℝ},
    0 ≤ ε → μs ≤ Mμ → 0 ≤ A → β₀ ≤ T.val⁻¹ → 2 * β₀ ≤ full.side.val ^ 2 →
    0 < interactionPartitionFunction full (.hardSphere a) T →
    0 < interactionPartitionFunction (full.withParticles j₀) (.hardSphere a) T →
    0 < interactionPartitionFunction (full.withParticles (j₀ + 1)) (.hardSphere a) T →
    0 < u → u ≤ 1 / 2 → u ^ 2 ≤ β₀ / 4 → 8 * u ^ 2 ≤ T.val⁻¹ / 2 → 1 ≤ H → 6 * H < full.side.val →
    a.val ≤ u * R₀ → 0 < rStay → 0 < rClear → rStay + a.val ≤ 1 →
    let r := torusMeshWidth full.side n
    r ≤ K → 4 * K < full.side.val → t₀ ≤ T.val⁻¹ / 2 →
    SparseTorusGrowth full.side (fun i : S ↦ torusMeshCenter full.side i.val) r K A₀ ν →
    let τ := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
    τ ≤ 4 * K ^ 2 → c₀ * H ^ 2 ≤ τ → τ ≤ c₁ * H ^ 2 → τ + τ ≤ full.side.val ^ 2 → 8 * H ≤ τ →
    let b := full.withParticles (j₀ + 1)
    let v := Interaction.hardSphere a
    let w := sparseProbeQuarterField full.side S ε
    let q := ENNReal.ofReal (staticFieldSectorWeight full v T w (-1) μs ⟨j₀ + 1, by omega⟩)
    ∀ (origin : I → Point) (sites : I → Q ↪ Child n) (roots : I → CanonicalLoopSample b → Finset (Fin b.particles))
      (M : ℕ) (cutoff : Time),
    Function.Injective (fun p : I × Q ↦ sites p.1 p.2) →
    0 < (cutoff : ℝ) →
    let t := (T.val⁻¹ / 2) * (cutoff : ℝ)
    t ≤ β₀ / 4 → buffer + u ^ 2 ≤ t →
    SparseProbeQuarterWideDensityCaps full a T S ε μs (6 * H)
      (fun i ↦ localTorusPositionProject b.side (origin i)) A →
    (∀ i j x, x ∈ torusTrimmedMeshCell b.side (sites i j) (3 / 8) →
      ∀ l, dist (localTorusPositionProject b.side (origin i) l) (x l) ≤ 3 * H / 2) →
    (∀ i r, MeasurableSet {old | r ∈ roots i old}) →
    (∀ i (p : CanonicalLoopSample b), roots i (sparseProbeEndpointRecord b p.1 p.2.1) = roots i p) →
    (∀ i old r, r ∈ roots i old → halfPieces k < rootedCycleLength old.1 r) →
    (∀ i old r, r ∈ roots i old → ∀ (d : Fin 2) l,
      dist (localTorusPositionProject b.side (origin i) l)
        (old.2.1.1 (sparseProbeWarmAnchorLabel b k d old r) l) ≤ 3 * H / 2) →
    let near := {p : Torus b.side × Torus b.side | torusDistance b.side p.1 p.2 ≤ a.val + rStay + rClear}
    (∀ old i r, r ∈ roots i old → ∀ c : SparseProbeAnchorOffset H, ∀ d : Fin 2,
      sparseProbeAnchorPass (fun i ↦ sparseProbeRelativeAnchorCell b.side H (origin i) c) near M old.2.1.1
        (sparseProbeWarmAnchorLabel b k d old r)) →
    let μ := canonicalStaticFieldTiltedLaw b v T w (-1)
    let D (i : I) := ⋃ j, torusTrimmedMeshCell b.side (sites i j) (3 / 8)
    (∀ i old r, r ∈ roots i old → ∀ x ∈ D i, ∀ d : Fin 2,
      torusDistance b.side (old.2.1.1 (sparseProbeWarmAnchorLabel b k d old r)) x ≤ 4 * H) →
    let V := (Fintype.card Q : ℝ) * (r / 4) ^ 3
    let E := ENNReal.ofReal ((5 * H) ^ 3) * (Fintype.card I : ℝ≥0∞) * (M : ℝ≥0∞) *
      (2 * (ENNReal.ofReal (C * (Real.sqrt (2 * t) / rStay) ^ 3) +
        (ENNReal.ofReal (1 + 2 * A) * ENNReal.ofReal (4 * Real.pi * 4 ^ 3)) *
          (ENNReal.ofReal (Real.sqrt t / (rClear / 2)) * K₁)) +
        ENNReal.ofReal (4 * u * τ) * (ENNReal.ofReal (1 + 2 * A) * K₂))
    let G := 8 * H / Real.sqrt (2 * τ)
    let m := sparseWarmPhysicalMeshSize u (T.val⁻¹ / 2)
    let err := (((m * (2 * halfPieces k) ^ 2 : ℕ) : ℝ≥0∞) *
      sparseWarmSelfWindingTail b.side.val (Real.sqrt (2 * τ)) G).toReal
    let mass := ((1 - B * (Real.exp (1 / 4) * ε)) - (J * u * τ + err)) * V
    let gain := ENNReal.ofReal (c / H ^ 3)
    (gain * ENNReal.ofReal mass) * (∑ i, q * ∫⁻ p, ((roots i p).card : ℝ≥0∞) ∂μ) ≤
      q * (∫⁻ p, ((canonicalTerminalLongLabels b (⋃ i, D i) (halfPieces k) p).card : ℝ≥0∞) ∂μ) +
      gain * (E * ENNReal.ofReal V) := by
  obtain ⟨B, J, hB, hJ, hGain⟩ :=
    exists_sparseProbeWarmHardSphere_retainedGain_le_longCount_add_bath hA₀ hν ht₀ hR₀
  obtain ⟨C, hC, K₁, hK₁, hBath⟩ :=
    exists_sparseProbe_warmHardSphereBalancedBathError_le hMμ hR₀ hβ₀ hβ₀₁
  refine ⟨B, J, C, hB, hJ, hC, K₁, hK₁, ?_⟩
  intro buffer hBuffer
  obtain ⟨K₂, hK₂, hBath⟩ := hBath hBuffer
  refine ⟨K₂, hK₂, ?_⟩
  intro c₀ c₁ hc₀ hc₁
  obtain ⟨c, hc, hGain⟩ := hGain hc₀ hc₁
  refine ⟨c, hc, ?_⟩
  intro I Q _ _ _ _ full a T k n j₀ hn hj₀ S ε μs A H K u rStay rClear hε hμs hA hβ hSide hZ hZA hZB
    hu hu₁ huβ hMesh hH hL hRadius hrStay hrClear hStay r hrK hKSide ht₀' hGrowth τ hUpper hLow hHi hRoom hSpeed
    b v w q origin sites roots M cutoff hSites hCutoff t ht hCutTime hWide hProbe hRoots hEnds hLong hGuard
    near hPass μ D hNear V E G m err mass gain
  have hu₁' : u ≤ 1 := by linarith only [hu₁]
  have hMesh' : 4 * u ^ 2 ≤ T.val⁻¹ / 2 := by nlinarith only [hMesh, sq_nonneg u]
  have hD (i : I) : MeasurableSet (D i) := MeasurableSet.iUnion fun _ ↦ measurableSet_torusTrimmedMeshCell _ _ _
  have hV (i : I) : (volume : Measure (Torus b.side)).real (D i) = V :=
    sparseProbeWarm_balancedTarget_volume b.side hn (sites i)
  have hw : Measurable w := sparseProbeQuarterField_measurable full.side S ε
  have hw₀ : ∀ x, 0 ≤ w x := sparseProbeQuarterField_nonneg full.side S hε
  have hwC (x : Torus b.side) : |w x| ≤ ε / r ^ 2 :=
    (abs_of_nonneg (hw₀ x)).trans_le (sparseProbeQuarterField_le full.side S hε x)
  have hEnvelope (x : Torus b.side) : ENNReal.ofReal (w x) ≤ ENNReal.ofReal ((Real.exp (1 / 4) * ε) / r ^ 2) *
      sparseTorusEnvelope b.side r (fun i : S ↦ torusMeshCenter full.side i.val) x := by
    unfold w
    rw [sparseProbeQuarterField_eq_mul_indicator]
    exact ofReal_coldProbeQuarterField_le_sparseTorusEnvelope full.side hn S ε hε x
  have hG := hGain b a T k (fun i : S ↦ torusMeshCenter full.side i.val) (torusMeshWidth_pos full.side hn) hrK
    hKSide ht₀' hGrowth hUpper (by linarith only [hH]) hLow hHi hRoom hSpeed (mul_nonneg (Real.exp_pos _).le hε)
    hw hw₀ hwC hEnvelope hu hu₁' (by rwa [mul_comm]) hMesh' hZB D V hD
    (sparseProbeWarm_balancedTarget_disjoint b.side hn sites hSites) hV roots hRoots hEnds hLong hNear q
  refine hG.trans (add_le_add le_rfl ?_)
  gcongr 1
  have h := hBath full a T k hn hj₀ S hε hμs hA hβ hSide hZ hZA hZB hu hu₁ huβ hMesh hH hL a.property.le
    hRadius hrStay hrClear hStay hSpeed origin sites roots M cutoff hCutoff ht hCutTime hWide hProbe hRoots hLong hGuard hPass
  have hVol : ENNReal.ofReal V = (Fintype.card Q : ℝ≥0∞) * ENNReal.ofReal ((r / 4) ^ 3) := by
    rw [show V = _ from rfl, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rwa [hVol]

end
end BoseEinstein
