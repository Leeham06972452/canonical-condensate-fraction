import BoseEinstein.SparseProbeWarmBathMeshSum
import BoseEinstein.SparseProbeWarmOrientedBathBudget
import BoseEinstein.SparseProbeWarmAnchorBathIsolation

/-! Aggregate the canonical correlated bulk contacts over the exact
physical mesh and relative anchor cell indices. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal NNReal Classical

open private SparseWarmPiece from BoseEinstein.SparseProbeWarmSelfContactUnion

noncomputable section

set_option maxHeartbeats 1800000 in
/-- The cubic per-bin cost for the actual retained set sums to `u*l`.
Each reference may depend on its relative anchor cell and on the
fixed common root offset used to construct its center. -/
theorem exists_sparseProbe_warmBulkBathMeshBudget {R₀ Γ : ℝ} (hR₀ : 0 ≤ R₀) (hΓ : 0 ≤ Γ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧
    ∀ {I C : Type*} [Fintype I] [Fintype C] {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)
      (v : Interaction) (T : Temperature) (w : Torus b.side → ℝ) (q : ℝ≥0∞)
      [SFinite (canonicalStaticFieldTiltedLaw b v T w (-1))] {u R : ℝ},
    0 < u → 0 ≤ R → R ≤ u * R₀ → 4 * u ^ 2 ≤ s.halfTime.val → s.halfTime.val = T.val⁻¹ / 2 →
    let m := sparseProbeWarmBathEvenMesh u s.halfTime.val
    let branch (p : SparseWarmPiece s) := !(decide ((if p.1 = 0 then p.2.val else halfPieces k + p.2.val) % 2 ≠ 0))
    ∀ (bulk : SparseWarmPiece s → Fin m → Prop)
      (roots : I → CanonicalLoopSample b → Finset (Fin b.particles))
      (cells : C → I → Set (Torus b.side)) (near : Set (Torus b.side × Torus b.side)) (M : ℕ)
      (proposal : SparseWarmPiece s → Fin m → C → I → CanonicalLoopSample b → Fin b.particles →
        Measure (ConfigurationPath 1 b.side))
      (center : SparseWarmPiece s → Fin m → C → I → Point)
      (V D : SparseWarmPiece s → Fin m → ℝ≥0) (scale : SparseWarmPiece s → Fin m → ℝ)
      (rev : SparseWarmPiece s → Fin m → Bool),
    (∀ p j, Real.sqrt (4 * (D p j : ℝ)) ≤ Γ * u) → (∀ p j, |scale p j| ≤ Γ * u) →
    ∀ (density : SparseWarmPiece s → Fin m → Torus b.side → ℝ≥0∞),
    (∀ p j, Measurable (density p j)) →
    (∀ p j, SFinite ((volume : Measure (Torus b.side)).withDensity (density p j))) →
    ∀ (A B P : ℝ≥0∞), P ≠ ∞ →
    (∀ p j c z, ∑ i, density p j (z + localTorusPositionProject b.side (center p j c i)) ≤ A) →
    (∀ p j,
      let a := sparseProbePhaseMeshTime m j.castSucc
      let d := sparseProbePhaseMeshBathSuffix j
      let t := sparseProbeBathBinDuration T a d
      sparseProbeBathIntensity b v T w q (branch p) a d ≤ B •
        (sparseProbeFreeBathLaw b.side t (density p j) false + sparseProbeFreeBathLaw b.side t (density p j) true)) →
    let active (p : SparseWarmPiece s) (c : C) (i : I) (old : CanonicalLoopSample b) :=
      sparseProbeRetainedAnchorCell (roots i old) (fun _ ↦ old.2.1.1)
        (fun d ↦ sparseProbeWarmAnchorLabel b k d old) (cells c) near M p.1 i
    (∀ p j c i old r, bulk p j → r ∈ active p c i old →
      proposal p j c i old r ≤ P • (sparseProbeReferenceBinRecord (center p j c i) (V p j) (D p j) (scale p j)).map
        (fun f ↦ if rev p j then reverseConfigurationPath 1 b.side (sparseProbeReadBinRecord b.side f)
          else sparseProbeReadBinRecord b.side f)) →
    let loss (p : SparseWarmPiece s) (j : Fin m) (c : C) := if bulk p j then
      ∑ i, q * ∫⁻ old, ∑ r ∈ active p c i old, ∫⁻ γ, ∑ h : Fin b.particles,
        (sparseProbeBinContact b.side R).indicator 1 (γ, sparseProbeBathBin b T (branch p)
          (sparseProbePhaseMeshTime m j.castSucc) (sparseProbePhaseMeshBathSuffix j) h old)
        ∂proposal p j c i old r ∂canonicalStaticFieldTiltedLaw b v T w (-1)
      else 0
    (∑ p, ∑ j, ∑ c, loss p j c) ≤ (Fintype.card C : ℝ≥0∞) *
      (ENNReal.ofReal (4 * u * s.armDuration.val) * (((M : ℝ≥0∞) * P) * (B * (A * K)))) := by
  obtain ⟨K, hK, hCell⟩ := exists_sparseProbe_warmOrientedCellBinBathBudget hR₀ hΓ
  refine ⟨K, hK, ?_⟩
  intro I C _ _ b k s v T w q _ u R hu hR hRange hMesh hClock m branch bulk roots cells near M proposal
    center V D scale rev hSize hScale density hDensity hSFinite A B P hP hCap hBath active hDom loss
  have hBin (j : Fin m) : sparseProbeBathBinDuration T (sparseProbePhaseMeshTime m j.castSucc)
      (sparseProbePhaseMeshBathSuffix j) ≤ u ^ 2 := by
    have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
    obtain ⟨_, hLower, _⟩ := sparseProbeWarmBathEvenMesh_bounds hu hMesh
    change s.halfTime.val / u ^ 2 ≤ (m : ℝ) at hLower
    rw [sparseProbeBathBinDuration_uniformPhase, ← hClock]
    exact (div_le_iff₀ hm).2 (by
      have h := (div_le_iff₀ (sq_pos_of_pos hu)).1 hLower
      linarith only [h])
  refine s.sparseWholePeriod_bulkBathMeshSum_le hu hMesh _ loss (fun p j c ↦ ?_)
  by_cases hBulk : bulk p j
  · have := hSFinite p j
    have h := hCell b v T w q (branch p) (sparseProbePhaseMeshTime m j.castSucc) (sparseProbePhaseMeshBathSuffix j)
      hu hR hRange (hBin j) k roots p.1 (cells c) near M (proposal p j c) (center p j c) (V p j) (D p j) (scale p j)
      (hSize p j) (hScale p j) (rev p j) (hDensity p j) A B P hP (hCap p j c) (hBath p j)
      (fun i old r hr ↦ hDom p j c i old r hBulk hr)
    dsimp only [loss]
    rw [ite_eq_left hBulk]
    exact h.trans_eq (by ac_rfl)
  · dsimp only [loss]
    rw [ite_eq_right hBulk]
    exact bot_le

end
end BoseEinstein.OpenArmWholePeriodStitch
