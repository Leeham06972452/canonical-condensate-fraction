import BoseEinstein.SparseProbeColdQuarterFixedOffset
import BoseEinstein.SparseProbeBoundedColdQuarterContactMean

/-! The bounded cold centered-contact estimate in the exact retained-root mean. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual bounded centered bath loss in the retained cold sector is
bounded by the uniform initial and microscopic costs times the exact
quarter volumes. The old gate, both cuts and the field are the same
throughout the retained mean and the bath calculation. -/
theorem exists_sparseProbeBoundedColdQuarter_contactMean {Mμ R₀ : ℝ}
    (hMμ : 0 ≤ Mμ) (hR₀ : 0 ≤ R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ K₀ : ℝ≥0∞, K₀ ≠ ∞ ∧
    ∀ buffer : ℝ, 0 < buffer → ∃ K₁ : ℝ≥0∞, K₁ ≠ ∞ ∧
    ∀ {I Q : Type*} [Fintype I] [Fintype Q] (full : Box) (a : BoundedRepulsion) (T : Temperature)
      {n m : ℕ} (hn : 0 < n) (hm : m + 1 ≤ full.particles) (sites : I × Q ↪ Child n)
      {ε μ A l t u H rStay rClear : ℝ},
      0 ≤ ε → μ ≤ Mμ → 0 ≤ A → 1 ≤ T.val⁻¹ → 2 ≤ full.side.val ^ 2 →
      ∀ (hl : 0 < l) (ht : 0 < t), l + t = T.val⁻¹ / 2 →
      0 < u → u ≤ 1 / 2 → 8 * u ^ 2 ≤ t → 1 ≤ H → 3 * H ≤ t → 6 * H < full.side.val →
      a.range ≤ u * R₀ → 0 < rStay → 0 < rClear → rStay + a.range ≤ 1 →
      ∀ (origin : I → Point),
    let S := Finset.univ.map sites
    BoundedQuarterWideDensityCaps full a T S ε μ (6 * H)
      (fun i ↦ localTorusPositionProject full.side (origin i)) A →
    (∀ h x, x ∈ sparseProbeCell full.side (sites h) (1 / 4) → ∀ k,
      dist (localTorusPositionProject full.side (origin h.1) k) (x k) ≤ 3 * H / 2) →
    ∀ (M : ℕ) (cutoff : Time), 0 < (cutoff : ℝ) → t * (cutoff : ℝ) ≤ 1 / 4 →
      buffer + u ^ 2 ≤ t * (cutoff : ℝ) →
    let b := full.withParticles (m + 1)
    let v := Interaction.bounded a
    let w := sparseProbeQuarterField full.side S ε
    let q := ENNReal.ofReal (staticFieldSectorWeight full v T w (-1) μ ⟨m + 1, by omega⟩)
    let cell := sparseProbeColdQuarterAnchorCell b.side H origin
    let near := {z : Torus b.side × Torus b.side | torusDistance b.side z.1 z.2 ≤ a.range + rStay + rClear}
    ∀ (old : QuarterRetainedOldTest b (m := n)),
      (∀ τ σ root h, Measurable (old τ σ root (sites h))) →
      (∀ τ σ root h p, old τ σ root (sites h) p ≤ 1) →
      (∀ τ σ root h p, old τ σ root (sites h) p ≠ 0 → p ∈ quarterSubperiodAnchorPass b τ σ root cell near M) →
      (∀ τ σ root h p, old τ σ root (sites h) p ≠ 0 → ∀ d k,
        dist (localTorusPositionProject b.side (origin h.1) k)
          (staticProbeRootAnchor b τ σ root p.1.1.1.1 d k) ≤ 3 * H / 2) →
    let E := (2 * ENNReal.ofReal ((5 * H) ^ 3)) * ((Fintype.card I : ℝ≥0∞) * (M : ℝ≥0∞)) *
      (ENNReal.ofReal (C * (Real.sqrt (2 * t * (cutoff : ℝ)) / rStay) ^ 3) +
        (ENNReal.ofReal (1 + 2 * A) * ENNReal.ofReal (4 * Real.pi * 3 ^ 3)) *
          (ENNReal.ofReal (Real.sqrt (t * (cutoff : ℝ)) / (rClear / 2)) * K₀) +
        ENNReal.ofReal (2 * u * t) * (ENNReal.ofReal (1 + 2 * A) * K₁))
    q * quarterRetainedRootMean b v T l ht S w old
      (fun τ σ root i e ↦ ENNReal.ofReal (boundedQuarterCenteredBathLoss b a t τ σ root i e)) ≤
      (Fintype.card Q : ℝ≥0∞) * E * ENNReal.ofReal ((torusMeshWidth b.side n / 4) ^ 3) := by
  obtain ⟨C, hC, K₀, hK₀, hFixed⟩ := exists_sparseProbeColdQuarter_fixedOffsetBudget hMμ hR₀
  refine ⟨C, hC, K₀, hK₀, ?_⟩
  intro buffer hBuffer
  obtain ⟨K₁, hK₁, hFixed⟩ := hFixed buffer hBuffer
  refine ⟨K₁, hK₁, ?_⟩
  intro I Q _ _ full a T n m hn hm sites ε μ A l t u H rStay rClear hε hμ hA hβ hSide hl ht hClock hu hu₁ hMesh
    hH hSpeed hBox hRadius hrStay hrClear hStay origin S hWide hx M cutoff hCutoff hShort hBufferCov b v w q cell near
    old hOld hOne hGate hChart E
  let N := sparseProbeWarmBathEvenMesh u t
  have hMesh₄ : 4 * u ^ 2 ≤ t := by nlinarith only [hMesh, sq_nonneg u]
  have hN₄ : 4 ≤ N := (sparseProbeWarmBathEvenMesh_bounds hu hMesh₄).1
  have hN : 0 < N := by omega
  have hTime : t / (N : ℝ) ≤ u ^ 2 := by
    have h := (div_le_iff₀ (sq_pos_of_pos hu)).mp (sparseProbeWarmBathEvenMesh_bounds hu hMesh₄).2.1
    exact (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr (by linarith only [h])
  have hCov : buffer + t / (N : ℝ) ≤ t * (cutoff : ℝ) := (add_le_add le_rfl hTime).trans hBufferCov
  refine quarterRetainedRootMean_boundedColdBathLoss_le_of_retainedOffsets b a T hl ht hn hN sites w q old hOld hOne
    buffer cutoff hCutoff hCov E ?_
  intro k z hz
  let x (i : I) := z + sparseProbeMeshCoreShift b.side (sites (i, k))
  let D₀ := torusTrimmedMeshCell b.side (fun _ ↦ ⟨0, hn⟩) (3 / 8)
  have hX (i : I) : x i ∈ sparseProbeCell b.side (sites (i, k)) (1 / 4) := by
    have hEq : sparseProbeCell b.side (sites (i, k)) (1 / 4) =
        sparseProbeShiftedCore b.side D₀ (sparseProbeMeshCoreShift b.side (sites (i, k))) := by
      unfold sparseProbeCell
      rw [show (1 - (1 / 4 : ℝ)) / 2 = 3 / 8 by norm_num]
      exact torusTrimmedMeshCell_eq_sparseProbeShiftedCore b.side hn (sites (i, k)) (by norm_num)
    rw [hEq]
    change z + sparseProbeMeshCoreShift b.side (sites (i, k)) - sparseProbeMeshCoreShift b.side (sites (i, k)) ∈ D₀
    rwa [add_sub_cancel_right]
  let roots (τ σ : Equiv.Perm (Fin b.particles)) (p : CanonicalSubperiodArmArray b) (i : I) :=
    Finset.univ.filter (fun root : Fin b.particles ↦ old τ σ root (sites (i, k)) (splitTiltedSubperiodArms b (Frozen root) p) ≠ 0)
  have hMem (τ σ : Equiv.Perm (Fin b.particles)) (p : CanonicalSubperiodArmArray b) (i : I) (root : Fin b.particles) :
      root ∈ roots τ σ p i ↔ old τ σ root (sites (i, k)) (splitTiltedSubperiodArms b (Frozen root) p) ≠ 0 := by simp [roots]
  have hM (τ σ : Equiv.Perm (Fin b.particles)) (i : I) (root : Fin b.particles) : MeasurableSet {p | root ∈ roots τ σ p i} := by
    simp only [hMem]
    exact (measurableSet_eq_fun ((hOld τ σ root (i, k)).comp (splitTiltedSubperiodArms b (Frozen root)).measurable) measurable_const).compl
  have hNear (τ σ : Equiv.Perm (Fin b.particles)) (p : CanonicalSubperiodArmArray b) (i : I) (root : Fin b.particles)
      (hr : root ∈ roots τ σ p i) : ∀ d j, dist (localTorusPositionProject b.side (origin i) j)
        (staticProbeRootAnchor b τ σ root (p.1.1.1, p.1.2) d j) ≤ 3 * H / 2 :=
    hChart τ σ root (i, k) (splitTiltedSubperiodArms b (Frozen root) p) ((hMem τ σ p i root).mp hr)
  exact hFixed full a T hm S hε hμ hA hβ hSide hl ht hClock hu hu₁ hMesh hH hSpeed hBox hRadius hrStay hrClear
    hStay origin x hWide (fun i ↦ hx (i, k) (x i) (hX i)) M cutoff hCutoff hShort roots hM
    (fun τ σ p i root hr ↦ hGate τ σ root (i, k) _ ((hMem τ σ p i root).mp hr)) hNear

end
end BoseEinstein
