import BoseEinstein.SparseProbeWarmCanonicalBulkBudget
import BoseEinstein.SparseProbeBoundedQuarterBathCaps

/-! Physical bounded-repulsion bulk bath control for the exact quarter field. -/

namespace BoseEinstein

open MeasureTheory MarkedSegment GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal Classical

noncomputable section

set_option maxHeartbeats 3500000 in
/-- The actual bounded-repulsion quarter-field bulk loss is `O(h H^3 u*l)` at
each common root offset, under the wide density cap and the physical
root and anchor geometry. -/
theorem exists_sparseProbe_warmBoundedBulkBathBudget {Mμ R₀ buffer : ℝ}
    (hMμ : 0 ≤ Mμ) (hR₀ : 0 ≤ R₀) (hBuffer : 0 < buffer) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ {I : Type*} [Fintype I] (full : Box) (a : BoundedRepulsion) (T : Temperature) (k : ℕ)
    {n j₀ : ℕ} (hj₀ : j₀ + 1 ≤ full.particles) (S : Finset (Child n)) {ε μs A H u R : ℝ},
    0 ≤ ε → μs ≤ Mμ → 0 ≤ A → 1 ≤ T.val⁻¹ → 2 ≤ full.side.val ^ 2 →
    0 < u → u ≤ 1 / 2 → 8 * u ^ 2 ≤ T.val⁻¹ / 2 → 1 ≤ H → 6 * H < full.side.val →
    0 ≤ R → R ≤ u * R₀ →
    let τ := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
    8 * H ≤ τ →
    let b := full.withParticles (j₀ + 1)
    let v := Interaction.bounded a
    let w := sparseProbeQuarterField full.side S ε
    let q := ENNReal.ofReal (staticFieldSectorWeight full v T w (-1) μs ⟨j₀ + 1, by omega⟩)
    ∀ (origin : I → Point) (x : I → Torus b.side) (roots : I → CanonicalLoopSample b → Finset (Fin b.particles))
      (near : Set (Torus b.side × Torus b.side)) (M : ℕ),
    BoundedQuarterWideDensityCaps full a T S ε μs (6 * H)
      (fun i ↦ localTorusPositionProject b.side (origin i)) A →
    (∀ i l, dist (localTorusPositionProject b.side (origin i) l) (x i l) ≤ 3 * H / 2) →
    (∀ i old r, r ∈ roots i old → halfPieces k < rootedCycleLength old.1 r) →
    (∀ i old r, r ∈ roots i old → ∀ (d : Fin 2) l,
      dist (localTorusPositionProject b.side (origin i) l)
        (old.2.1.1 (sparseProbeWarmAnchorLabel b k d old r) l) ≤ 3 * H / 2) →
    let m := sparseProbeWarmBathEvenMesh u (T.val⁻¹ / 2)
    let μ := canonicalStaticFieldTiltedLaw b v T w (-1)
    let active (p : SparseProbeWarmCanonicalPiece k) (c : SparseProbeAnchorOffset H) (i : I) (old : CanonicalLoopSample b) :=
      sparseProbeRetainedAnchorCell (roots i old) (fun _ ↦ old.2.1.1)
        (fun d ↦ sparseProbeWarmAnchorLabel b k d old) (fun i ↦ sparseProbeRelativeAnchorCell b.side H (origin i) c) near M p.1 i
    let loss (p : SparseProbeWarmCanonicalPiece k) (j : Fin m) (c : SparseProbeAnchorOffset H) :=
      if buffer < τ * (sparseProbeWarmCanonicalBathBinStart p j : ℝ) then
        ∑ i, q * ∫⁻ old, ∑ r ∈ active p c i old, sparseProbeWarmCanonicalBinContact b T k r p j R (old, x i) ∂μ
      else 0
    (∑ p, ∑ j, ∑ c, loss p j c) ≤ ENNReal.ofReal ((5 * H) ^ 3) *
      (ENNReal.ofReal (4 * u * τ) * ((M : ℝ≥0∞) * (((Fintype.card I : ℝ≥0∞) * ENNReal.ofReal (1 + 2 * A)) * K))) := by
  obtain ⟨K₁, hK₁, hBath⟩ := exists_sparseProbeBoundedQuarterBath_le_uniform_of_wideDensityCaps
    (b₀ := 1) (by norm_num) hMμ
  obtain ⟨K₂, hK₂, hBulk⟩ := exists_sparseProbe_warmCanonicalBulkBathBudget hBuffer hR₀
  refine ⟨K₁ * K₂, ENNReal.mul_ne_top hK₁ hK₂, ?_⟩
  intro I _ full a T k n j₀ hj₀ S ε μs A H u R hε hμs hA hβ hSide hu hu₁ hMesh hH hL hR hRadius
    τ hSpeed b v w q origin x roots near M hWide hx hLong hGuard m μ active loss
  have hZB := boundedPartitionFunction_pos b a T
  let A' := (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal (1 + 2 * A)
  let qPrev := ENNReal.ofReal (staticFieldSectorWeight full v T w (-1) μs ⟨j₀, by omega⟩)
  let branch (p : SparseProbeWarmCanonicalPiece k) := sparseProbeWarmCanonicalBathBranch p
  let s (j : Fin m) := sparseProbePhaseMeshTime m j.castSucc
  let d (j : Fin m) := sparseProbePhaseMeshBathSuffix j
  let t (j : Fin m) := sparseProbeBathBinDuration T (s j) (d j)
  have hMesh₄ : 4 * u ^ 2 ≤ T.val⁻¹ / 2 := by nlinarith only [hMesh, sq_nonneg u]
  have hBin (j : Fin m) : (s j : ℝ) < 1 ∧ 0 < (d j : ℝ) ∧ t j ≤ 1 / 4 := by
    have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
    have hS : (s j : ℝ) < 1 := by
      change (j.val : ℝ) / (m : ℝ) < 1
      exact (div_lt_one hm).mpr (by exact_mod_cast j.isLt)
    have ht : t j = (T.val⁻¹ / 2) / (m : ℝ) := sparseProbeBathBinDuration_uniformPhase T j
    have hD : 0 < (d j : ℝ) := by
      by_contra! h
      have hZero : (d j : ℝ) = 0 := le_antisymm h (d j).property.1
      change (T.val⁻¹ / 2) * (1 - (s j : ℝ)) * (d j : ℝ) = _ at ht
      rw [hZero, mul_zero] at ht
      exact (ne_of_gt (div_pos (half_pos (inv_pos.mpr T.property)) hm)) ht.symm
    have hlo := (sparseProbeWarmBathEvenMesh_bounds hu hMesh₄).2.1
    have ht' : t j ≤ u ^ 2 := by
      rw [ht]
      exact (div_le_iff₀ hm).mpr (by
        have h := (div_le_iff₀ (sq_pos_of_pos hu)).mp hlo
        linarith only [h])
    have hU : u ^ 2 ≤ (1 : ℝ) / 4 := (pow_le_pow_left₀ hu.le hu₁ 2).trans_eq (by norm_num)
    exact ⟨hS, hD, ht'.trans hU⟩
  have hSide' : 2 * (1 : ℝ) ≤ full.side.val ^ 2 := by simpa only [mul_one]
  have hEach (p : SparseProbeWarmCanonicalPiece k) (j : Fin m) := hBath full a T hj₀ S hε hμs hA hβ hSide'
    (fun i ↦ localTorusPositionProject b.side (origin i)) hWide (branch p) (s j) (d j) (hBin j).1 (hBin j).2.1 (hBin j).2.2
  let δ (p : SparseProbeWarmCanonicalPiece k) (j : Fin m) := (hEach p j).choose
  let D (p : SparseProbeWarmCanonicalPiece k) (j : Fin m) := sparseProbeSmoothedBathDensity b v T w (δ p j) q qPrev
  have hD (p : SparseProbeWarmCanonicalPiece k) (j : Fin m) : Measurable (D p j) :=
    measurable_sparseProbeSmoothedBathDensity b v T (sparseProbeQuarterField_measurable full.side S ε) (δ p j) q qPrev
  have hSF (p : SparseProbeWarmCanonicalPiece k) (j : Fin m) :
      SFinite ((volume : Measure (Torus b.side)).withDensity (D p j)) := Measure.withDensity.instSFinite
  have hCap (p : SparseProbeWarmCanonicalPiece k) (j : Fin m) (center : I → Torus b.side)
      (hCenter : ∀ i, torusDistance b.side (localTorusPositionProject b.side (origin i)) (center i) ≤ 6 * H)
      (z : Torus b.side) : (∑ i, D p j (z + center i)) ≤ A' :=
    (hEach p j).choose_spec.2.2.2 center hCenter z
  have hDom (p : SparseProbeWarmCanonicalPiece k) (j : Fin m) :
      sparseProbeBathIntensity b v T w q (branch p) (s j) (d j) ≤ K₁ •
        (sparseProbeFreeBathLaw b.side (t j) (D p j) false + sparseProbeFreeBathLaw b.side (t j) (D p j) true) :=
    (hEach p j).choose_spec.2.2.1
  have : IsProbabilityMeasure (canonicalLoopMeasure b v T) := isProbabilityMeasure_canonicalLoopMeasure b v T hZB
  have : SFinite μ := Measure.withDensity.instSFinite
  have h := hBulk b T k v w q hu (hu₁.trans (by norm_num)) hMesh hH hL hR hRadius hSpeed
    origin x roots near M hx hLong hGuard D hD hSF A' K₁ hCap hDom
  exact h.trans_eq (by unfold A' τ; ac_rfl)

end
end BoseEinstein
