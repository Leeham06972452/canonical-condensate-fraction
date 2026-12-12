import BoseEinstein.SparseProbeBoundedColdQuarterContactPhysical
import BoseEinstein.SparseProbeColdQuarterContactScales

/-! Choose physical cold contact scales in the order required for absorption. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Any prescribed contact error per coarse chart volume, congestion cap,
and quarter volume is achieved by uniformly small microscopic scales. -/
theorem exists_sparseProbeBoundedColdQuarter_contactMean_small {Mμ R₀ A rStay rClear η : ℝ}
    (hMμ : 0 ≤ Mμ) (hR₀ : 0 ≤ R₀) (hA : 0 ≤ A) (hStay : 0 < rStay) (hClear : 0 < rClear) (hη : 0 < η) :
    ∃ duration ∈ Ioc (0 : ℝ) (1 / 4), ∃ arm > (0 : ℝ),
    ∀ {I Q : Type*} [Fintype I] [Fintype Q] (full : Box) (a : BoundedRepulsion) (T : Temperature)
      {n m : ℕ} (hn : 0 < n) (hm : m + 1 ≤ full.particles) (sites : I × Q ↪ Child n)
      {ε μ l t u H : ℝ},
      0 ≤ ε → μ ≤ Mμ → 1 ≤ T.val⁻¹ → 2 ≤ full.side.val ^ 2 →
      ∀ (hl : 0 < l) (ht : 0 < t), l + t = T.val⁻¹ / 2 →
      0 < u → u ≤ 1 / 2 → u ^ 2 ≤ duration / 2 → duration ≤ t → 8 * u ^ 2 ≤ t → u * t ≤ arm →
      1 ≤ H → 3 * H ≤ t → 6 * H < full.side.val → a.range ≤ u * R₀ → rStay + a.range ≤ 1 →
      ∀ (origin : I → Point),
    let S := Finset.univ.map sites
    BoundedQuarterWideDensityCaps full a T S ε μ (6 * H)
      (fun i ↦ localTorusPositionProject full.side (origin i)) A →
    (∀ h x, x ∈ sparseProbeCell full.side (sites h) (1 / 4) → ∀ k,
      dist (localTorusPositionProject full.side (origin h.1) k) (x k) ≤ 3 * H / 2) →
    ∀ (M : ℕ),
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
    q * quarterRetainedRootMean b v T l ht S w old
      (fun τ σ root i e ↦ ENNReal.ofReal (boundedQuarterCenteredBathLoss b a t τ σ root i e)) ≤
      (Fintype.card Q : ℝ≥0∞) * ((2 * ENNReal.ofReal ((5 * H) ^ 3)) * ((Fintype.card I : ℝ≥0∞) * (M : ℝ≥0∞)) *
        ENNReal.ofReal η) * ENNReal.ofReal ((torusMeshWidth b.side n / 4) ^ 3) := by
  obtain ⟨C, hC, K₀, hK₀, hPhysical⟩ := exists_sparseProbeBoundedColdQuarter_contactMean hMμ hR₀
  obtain ⟨duration, hd, hScales⟩ := exists_coldQuarterContactScales hC hA hStay hClear hη hK₀
  obtain ⟨K₁, hK₁, hPhysical⟩ := hPhysical (duration / 2) (half_pos hd.1)
  obtain ⟨arm, hArm, hScales⟩ := hScales hK₁
  refine ⟨duration, hd, arm, hArm, ?_⟩
  intro I Q _ _ full a T n m hn hm sites ε μ l t u H hε hμ hβ hSide hl ht hClock hu hu₁ huDuration htDuration hMesh huArm
    hH hSpeed hBox hRadius hStayRange origin S hWide hx M b v w q cell near old hOld hOne hGate hChart
  obtain ⟨cutoff, hCutoff, hTime, _, hError⟩ := hScales hu huDuration htDuration hMesh huArm
  have hCover : duration / 2 + u ^ 2 ≤ t * (cutoff : ℝ) := by rw [hTime]; linarith only [huDuration]
  exact (hPhysical full a T hn hm sites hε hμ hA hβ hSide hl ht hClock hu hu₁ hMesh hH hSpeed hBox hRadius hStay hClear
    hStayRange origin hWide hx M cutoff hCutoff (hTime.trans_le hd.2) hCover old hOld hOne hGate hChart).trans
    (mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' le_rfl hError)) le_rfl)

end
end BoseEinstein
