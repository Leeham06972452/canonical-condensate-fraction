import BoseEinstein.SparseProbeColdQuarterBathMarginal
import BoseEinstein.SparseProbeBoundedQuarterBathCaps
import BoseEinstein.SparseProbeInitialBathCellGeometry

/-! A buffered estimate of the actual old bath visit and movement on the cold prefix. -/

namespace BoseEinstein

open Set MeasureTheory ProbabilityTheory GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener
open OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

set_option maxHeartbeats 3200000 in
/-- The moved old paths that could meet a retained anchor in its initial
prefix contribute a vanishing, uniformly buffered term. The normalized
branch sum uses the same quarter field and sector as its physical bath. -/
theorem exists_sparseProbeColdQuarter_oldPrefixBudget {Mμ : ℝ} (hMμ : 0 ≤ Mμ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧
    ∀ {I : Type*} [Fintype I] (full : Box) (a : BoundedRepulsion) (T : Temperature)
      {n m : ℕ} (hm : m + 1 ≤ full.particles) (S : Finset (Child n)) {ε μ A distance l t rClear rVisit : ℝ},
      0 ≤ ε → μ ≤ Mμ → 0 ≤ A → 1 ≤ T.val⁻¹ → 2 ≤ full.side.val ^ 2 →
      ∀ (hl : 0 < l) (ht : 0 < t), l + t = T.val⁻¹ / 2 → 0 < rClear → 0 ≤ rVisit →
      ∀ (reference center : I → Torus full.side),
      BoundedQuarterWideDensityCaps full a T S ε μ distance reference A →
      (∀ i, torusDistance full.side (reference i) (center i) ≤ distance) →
      ∀ (side : Fin 2) (cutoff : Time), 0 < (cutoff : ℝ) → t * (cutoff : ℝ) ≤ 1 / 4 →
    let b := full.withParticles (m + 1)
    let v := Interaction.bounded a
    let w := sparseProbeQuarterField full.side S ε
    let q := ENNReal.ofReal (staticFieldSectorWeight full v T w (-1) μ ⟨m + 1, by omega⟩)
    let Z := canonicalStaticFieldLoopMeasure b v T w (-1) univ
    let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
    q * ((Z⁻¹ * c ^ 2) * ∑ τ : Equiv.Perm (Fin b.particles), ∑ σ : Equiv.Perm (Fin b.particles),
      ∫⁻ p, (∑ j : Fin b.particles, sparseProbeInitialBathCellCount b.side center rClear rVisit
        (configurationPrefix 1 b.side cutoff (onePathAt j (sparseProbeQuarterSubperiodIncomingPath b t side p))))
        ∂staticProbeSubperiodLiftedBranch b v l ht τ σ w) ≤
      ((Fintype.card I : ℝ≥0∞) * ENNReal.ofReal (1 + 2 * A) * ENNReal.ofReal (4 * Real.pi * (1 + rVisit) ^ 3)) *
        (ENNReal.ofReal (Real.sqrt (t * (cutoff : ℝ)) / (rClear / 2)) * K) := by
  obtain ⟨C, hC, hBath⟩ := exists_sparseProbeBoundedQuarterBath_le_uniform_of_wideDensityCaps
    (b₀ := 1) (by norm_num) hMμ
  obtain ⟨K, hK, hLocal⟩ := exists_sparseProbeInitialBathCellCount_tilted_le
  refine ⟨C * K, ENNReal.mul_ne_top hC hK, ?_⟩
  intro I _ full a T n m hm S ε μ A distance l t rClear rVisit hε hμ hA hβ hSide hl ht hClock
    hrClear hrVisit reference center hWide hCenter side cutoff hCutoff hShort b v w q Z c
  let start := suffixTime (subperiodCutTime l t hl ht) 0
  have hStart : (start : ℝ) < 1 := sparseProbeColdQuarterBathWindow_start_lt_one hl ht 0 (by norm_num)
  have hTime : sparseProbeBathBinDuration T start cutoff = t * (cutoff : ℝ) := by
    rw [sparseProbeColdQuarterBathWindow_duration T hl ht hClock 0 cutoff]
    show t * (1 - 0) * (cutoff : ℝ) = _
    ring
  obtain ⟨buffer, _, _, hDom, hCap⟩ := hBath full a T hm S hε hμ hA hβ (by simpa only [mul_one] using hSide)
    reference hWide (side = 1) start cutoff hStart hCutoff (hTime.trans_le hShort)
  let qPrev := ENNReal.ofReal (staticFieldSectorWeight full v T w (-1) μ ⟨m, by omega⟩)
  let D := sparseProbeSmoothedBathDensity b v T w buffer q qPrev
  have hw : Measurable w := sparseProbeQuarterField_measurable full.side S ε
  have hwAbs (x : Torus full.side) : |w x| ≤ ε / (torusMeshWidth full.side n) ^ 2 := by
    rw [abs_of_nonneg (sparseProbeQuarterField_nonneg full.side S hε x)]
    exact sparseProbeQuarterField_le full.side S hε x
  have hD : Measurable D := measurable_sparseProbeSmoothedBathDensity b v T hw buffer q qPrev
  have : SFinite ((volume : Measure (Torus b.side)).withDensity D) := Measure.withDensity.instSFinite
  have hTime₀ : 0 ≤ sparseProbeBathBinDuration T start cutoff := by rw [hTime]; positivity
  have hTime₁ : sparseProbeBathBinDuration T start cutoff ≤ 1 := hTime.trans_le (hShort.trans (by norm_num))
  let F := sparseProbeInitialBathCellCount b.side center rClear rVisit
  have hF : Measurable F := measurable_sparseProbeInitialBathCellCount b.side center rClear rVisit
  have hRead := lintegral_sparseProbeColdQuarterBathWindow_eq_intensity b v T
    (boundedPartitionFunction_pos b a T) hl ht hClock hw hwAbs side 0 cutoff hF
  simp only [sparseProbeColdQuarterBathWindow_prefix] at hRead
  change _ = ∫⁻ γ, F γ ∂sparseProbeBathIntensity b v T w 1 (side = 1) start cutoff at hRead
  change q * ((Z⁻¹ * c ^ 2) * ∑ τ, ∑ σ, ∫⁻ p, (∑ j, F
    (configurationPrefix 1 b.side cutoff (onePathAt j (sparseProbeQuarterSubperiodIncomingPath b t side p))))
      ∂staticProbeSubperiodLiftedBranch b v l ht τ σ w) ≤ _
  rw [hRead, lintegral_sparseProbeBathIntensity b v T w 1 (side = 1) start cutoff hF, one_mul,
    ← lintegral_sparseProbeBathIntensity b v T w q (side = 1) start cutoff hF]
  refine (hLocal b v T w q (side = 1) start cutoff hrClear hrVisit hTime₀ hTime₁ center hD
    ((Fintype.card I : ℝ≥0∞) * ENNReal.ofReal (1 + 2 * A)) C (hCap center hCenter) hDom).trans_eq ?_
  rw [hTime]
  ac_rfl

end
end BoseEinstein
