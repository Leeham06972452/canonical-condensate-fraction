import BoseEinstein.SparseProbeWarmFixedOffsetChargeBounds
import BoseEinstein.SparseProbeWarmHardSphereBalancedBathError
import BoseEinstein.WarmBoundedQuarterInitialPositiveClock
import BoseEinstein.WarmBoundedQuarterBulkPositiveClock

/-! The physical centered bath mass of the bounded quarter probes. -/

namespace BoseEinstein

open Set MeasureTheory MarkedSegment GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking
open scoped ENNReal Classical

open private sparseProbe_warmFixedOffsetPrefixMean from BoseEinstein.SparseProbeWarmFixedOffsetChargeBounds

noncomputable section

/-- The total canonical bath charge at a fixed common warm root offset. -/
abbrev WarmBoundedQuarterPositiveClockFixedOffsetCharge (β₀ Mμ R₀ buffer C : ℝ) (K₁ K₂ : ℝ≥0∞) : Prop :=
    ∀ {I : Type*} [Fintype I] (full : Box) (a : BoundedRepulsion) (T : Temperature) (k : ℕ)
    {n j₀ : ℕ} (hj₀ : j₀ + 1 ≤ full.particles) (S : Finset (Child n)) {ε μs A H u R rStay rClear : ℝ},
    0 ≤ ε → μs ≤ Mμ → 0 ≤ A → β₀ ≤ T.val⁻¹ → 2 * β₀ ≤ full.side.val ^ 2 →
    0 < u → u ≤ 1 / 2 → u ^ 2 ≤ β₀ / 4 → 8 * u ^ 2 ≤ T.val⁻¹ / 2 → 1 ≤ H → 6 * H < full.side.val →
    0 ≤ R → R ≤ u * R₀ → 0 < rStay → 0 < rClear → rStay + R ≤ 1 →
    let τ := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
    8 * H ≤ τ →
    let b := full.withParticles (j₀ + 1)
    let v := Interaction.bounded a
    let w := sparseProbeQuarterField full.side S ε
    let q := ENNReal.ofReal (staticFieldSectorWeight full v T w (-1) μs ⟨j₀ + 1, by omega⟩)
    ∀ (origin : I → Point) (x : I → Torus b.side) (roots : I → CanonicalLoopSample b → Finset (Fin b.particles))
      (M : ℕ) (cutoff : Time),
    0 < (cutoff : ℝ) →
    let t := (T.val⁻¹ / 2) * (cutoff : ℝ)
    t ≤ β₀ / 4 →
    BoundedQuarterWideDensityCaps full a T S ε μs (6 * H)
      (fun i ↦ localTorusPositionProject b.side (origin i)) A →
    (∀ i l, dist (localTorusPositionProject b.side (origin i) l) (x i l) ≤ 3 * H / 2) →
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
    (∑ i, q * ∫⁻ old, ∑ r ∈ roots i old, sparseProbeWarmCanonicalBathCharge b T k r u buffer cutoff R (old, x i) ∂μ) ≤
      ENNReal.ofReal ((5 * H) ^ 3) * (Fintype.card I : ℝ≥0∞) * (M : ℝ≥0∞) *
        (2 * (ENNReal.ofReal (C * (Real.sqrt (2 * t) / rStay) ^ 3) +
          (ENNReal.ofReal (1 + 2 * A) * ENNReal.ofReal (4 * Real.pi * 4 ^ 3)) *
            (ENNReal.ofReal (Real.sqrt t / (rClear / 2)) * K₁)) +
          ENNReal.ofReal (4 * u * τ) * (ENNReal.ofReal (1 + 2 * A) * K₂))

set_option maxHeartbeats 4000000 in
/-- The initial constants are uniform in the buffer duration. Only the bulk
constant must be chosen after the buffer is fixed. -/
theorem exists_warmBoundedQuarterFixedOffsetCharge_uniformInitial_of_periodLowerBound {Mμ R₀ β₀ : ℝ}
    (hMμ : 0 ≤ Mμ) (hR₀ : 0 ≤ R₀) (hβ₀ : 0 < β₀) (hβ₀₁ : β₀ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ K₁ : ℝ≥0∞, K₁ ≠ ∞ ∧
    ∀ {buffer : ℝ}, 0 < buffer → ∃ K₂ : ℝ≥0∞, K₂ ≠ ∞ ∧
    WarmBoundedQuarterPositiveClockFixedOffsetCharge β₀ Mμ R₀ buffer C K₁ K₂ := by
  obtain ⟨C, hC, K₁, hK₁, hInit⟩ := exists_warmBoundedQuarterInitialBathBudget_of_periodLowerBound hMμ hβ₀ hβ₀₁
  refine ⟨C, hC, K₁, hK₁, ?_⟩
  intro buffer hBuffer
  obtain ⟨K₂, hK₂, hBulk⟩ := exists_warmBoundedQuarterBulkBathBudget_of_periodLowerBound hMμ hR₀ hBuffer hβ₀
  refine ⟨K₂, hK₂, ?_⟩
  intro I _ full a T k n j₀ hj₀ S ε μs A H u R rStay rClear hε hμs hA hβ hSide
    hu hu₁ huβ hMesh hH hL hR hRadius hrStay hrClear hStay τ hSpeed b v w q origin x roots M cutoff hCutoff t ht
    hWide hx hRoots hLong hGuard near hPass μ
  let m := sparseProbeWarmBathEvenMesh u (T.val⁻¹ / 2)
  let active (d : Fin 2) (c : SparseProbeAnchorOffset H) (i : I) (old : CanonicalLoopSample b) :=
    sparseProbeRetainedAnchorCell (roots i old) (fun _ ↦ old.2.1.1)
      (fun e ↦ sparseProbeWarmAnchorLabel b k e old) (fun i ↦ sparseProbeRelativeAnchorCell b.side H (origin i) c) near M d i
  let initial (d : Fin 2) (c : SparseProbeAnchorOffset H) :=
    ∑ i, q * ∫⁻ old, ∑ r ∈ active d c i old, sparseProbeWarmCanonicalPrefixContact b T k r d cutoff R (old, x i) ∂μ
  let bulk (p : SparseProbeWarmCanonicalPiece k) (j : Fin m) (c : SparseProbeAnchorOffset H) :=
    ∑ i, q * ∫⁻ old, ∑ r ∈ active p.1 c i old, sparseProbeWarmCanonicalBulkCharge b T k r p j buffer R (old, x i) ∂μ
  let E := ENNReal.ofReal (C * (Real.sqrt (2 * t) / rStay) ^ 3) +
    (ENNReal.ofReal (1 + 2 * A) * ENNReal.ofReal (4 * Real.pi * 4 ^ 3)) *
      (ENNReal.ofReal (Real.sqrt t / (rClear / 2)) * K₁)
  have hActive (d : Fin 2) (c : SparseProbeAnchorOffset H) (i : I) (r : Fin b.particles) :
      MeasurableSet {old | r ∈ active d c i old} := by
    let cell := fun i ↦ sparseProbeRelativeAnchorCell b.side H (origin i) c
    let pos (old : CanonicalLoopSample b) := old.2.1.1 (sparseProbeWarmAnchorLabel b k d old r)
    have hEq : {old | r ∈ active d c i old} = {old | r ∈ roots i old} ∩ pos ⁻¹' cell i := by
      ext old
      have h := sparseProbeRetainedAnchorCell_eq_filter_of_pass (roots i old) (fun _ ↦ old.2.1.1)
        (fun e ↦ sparseProbeWarmAnchorLabel b k e old) cell near M d i (fun r hr e ↦ hPass old i r hr c e)
      change r ∈ active d c i old ↔ r ∈ roots i old ∧ pos old ∈ cell i
      rw [show active d c i old = _ from h, Finset.mem_filter]
    rw [hEq]
    exact (hRoots i r).inter ((measurableSet_sparseProbeRelativeAnchorCell b.side H (origin i) c).preimage
      (measurable_sparseProbeWarmAnchorPoint b k d r))
  have hI (d : Fin 2) (c : SparseProbeAnchorOffset H) : initial d c ≤
      (Fintype.card I : ℝ≥0∞) * (M : ℝ≥0∞) * E := by
    rw [show initial d c = _ from sparseProbe_warmFixedOffsetPrefixMean b T k μ q (active d c) (hActive d c) x d cutoff R]
    exact hInit full a T k hj₀ S hε hμs hA hβ hSide hH hrStay hrClear hStay hSpeed
      origin x roots M c d cutoff hCutoff ht hWide hx hLong (fun i old r hr ↦ hGuard i old r hr d)
  have hCount : (Fintype.card (SparseProbeAnchorOffset H) : ℝ≥0∞) ≤ ENNReal.ofReal ((5 * H) ^ 3) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (card_sparseProbeAnchorOffset_le hH)
  have hInitial : (∑ d, ∑ c, initial d c) ≤
      ENNReal.ofReal ((5 * H) ^ 3) * (Fintype.card I : ℝ≥0∞) * (M : ℝ≥0∞) * (2 * E) := by
    calc
      _ ≤ ∑ _d : Fin 2, ∑ _c : SparseProbeAnchorOffset H, (Fintype.card I : ℝ≥0∞) * (M : ℝ≥0∞) * E :=
        Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun c _ ↦ hI d c
      _ = (Fintype.card (SparseProbeAnchorOffset H) : ℝ≥0∞) *
          ((Fintype.card I : ℝ≥0∞) * (M : ℝ≥0∞) * (2 * E)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        ring
      _ ≤ _ := (mul_le_mul' hCount le_rfl).trans_eq (by ac_rfl)
  have hB (p : SparseProbeWarmCanonicalPiece k) (j : Fin m) (c : SparseProbeAnchorOffset H) : bulk p j c =
      if buffer < τ * (sparseProbeWarmCanonicalBathBinStart p j : ℝ) then
        ∑ i, q * ∫⁻ old, ∑ r ∈ active p.1 c i old, sparseProbeWarmCanonicalBinContact b T k r p j R (old, x i) ∂μ
      else 0 := by
    unfold bulk sparseProbeWarmCanonicalBulkCharge
    by_cases h : buffer < τ * (sparseProbeWarmCanonicalBathBinStart p j : ℝ)
    · simp only [τ] at h
      simp only [h, τ, ite_true]
    · simp only [τ] at h
      simp only [h, τ, ite_false, Finset.sum_const_zero, lintegral_zero, mul_zero]
  have hBulkBound : (∑ p, ∑ j, ∑ c, bulk p j c) ≤
      ENNReal.ofReal ((5 * H) ^ 3) * (ENNReal.ofReal (4 * u * τ) * ((M : ℝ≥0∞) *
        (((Fintype.card I : ℝ≥0∞) * ENNReal.ofReal (1 + 2 * A)) * K₂))) := by
    simp_rw [hB]
    exact hBulk full a T k hj₀ S hε hμs hA hβ hSide hu hu₁ huβ hMesh hH hL hR hRadius hSpeed
      origin x roots near M hWide hx hLong hGuard
  have hSplit := sparseProbeWarm_fixedOffsetCharge_split b T k μ q origin x H u buffer cutoff R near M roots hRoots hPass
    (fun old i ↦ hGuard i old)
  change _ = ((∑ d, ∑ c, initial d c) + ∑ p, ∑ j, ∑ c, bulk p j c) at hSplit
  rw [hSplit]
  refine (add_le_add hInitial hBulkBound).trans_eq ?_
  change _ = ENNReal.ofReal ((5 * H) ^ 3) * (Fintype.card I : ℝ≥0∞) * (M : ℝ≥0∞) *
    (2 * E + ENNReal.ofReal (4 * u * τ) * (ENNReal.ofReal (1 + 2 * A) * K₂))
  ring

end
end BoseEinstein

