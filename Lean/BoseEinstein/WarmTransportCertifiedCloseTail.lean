import BoseEinstein.WarmTransportRoundedJointSeparation
import BoseEinstein.WarmTransportCertifiedJointSiteTests

/-! The phase-separation fields of the certified warm site tests. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting GoodSiteWitness
open scoped Classical ENNReal

noncomputable section

/-- A geometric close-pair estimate on the actual mesh supplies the
phase-separation field of the certified warm shortage theorem. -/
theorem measure_warmTransportCanonicalSiteFailureColor_phase_le
    (b : Box) (v : Interaction) (T : Temperature) (α : Icc (0 : ℝ) 1)
    {m n N : ℕ} (hMesh : m = n * N) {period ζ : ℝ}
    (V : Finset GoodSiteWitness.Position) (hV : BalancedPeriodicSites n N period ζ V)
    (k cap Q quota : ℕ) (reg clearance diameter : ℝ)
    (center : GoodSiteWitness.Position → Torus b.side) (region : GoodSiteWitness.Position → Set (Torus b.side))
    (hCenter : ∀ w (hw : w ∈ V), center w = torusMeshCenter b.side
      (fun j : Fin 3 ↦ (⟨w j, hMesh ▸ hV.2.1 w hw j⟩ : Fin m)))
    (p : ℝ≥0∞) (hTail : warmTransportMeshPhaseTail b v T
      (subperiodWitnessSites V (fun w hw j ↦ hMesh ▸ hV.2.1 w hw j)) clearance p) (phase : Bool) :
    canonicalMarkedLoopMeasure b v T α {z | ∀ w ∈ V,
      z ∈ warmTransportCanonicalSiteFailureColor b T k (torusMeshWidth b.side m) reg clearance cap
        Q quota diameter center region (.inr phase) w} ≤ p ^ V.card := by
  subst m
  exact measure_warmTransportWitnessPhaseClosePairs_le_of_mesh b v T α V hV center hCenter
    (if phase then 1 else 0) p (hTail α _)

/-- The probability that every site fails at either warm cut is geometric
even when the failing phase varies from site to site. -/
theorem measure_warmTransportAllHalfSeparationFail_le
    (b : Box) (v : Interaction) (T : Temperature) (α : Icc (0 : ℝ) 1)
    (hZ : 0 < interactionPartitionFunction b v T) {n N : ℕ} {period ζ r clearance : ℝ}
    (V : Finset GoodSiteWitness.Position) (hV : BalancedPeriodicSites n N period ζ V)
    (center : GoodSiteWitness.Position → Torus b.side) {p : ℝ≥0∞} (hp : p ≤ 1)
    (hPhases : ∀ S : Finset GoodSiteWitness.Position, BalancedPeriodicSites n N period ζ S → ∀ phase : Bool,
      canonicalMarkedLoopMeasure b v T α {z | ∀ w ∈ S, canonicalPhaseClosePair b (if phase then 1 else 0)
        (warmTransportOpenSiteBall b r (center w)) clearance (canonicalLoopHalfPath b T false z.1)} ≤ p ^ S.card) :
    canonicalMarkedLoopMeasure b v T α {z | ∀ w ∈ V,
      WarmTransportHalfSeparationFail b T r clearance (center w) z.1} ≤ goodSiteJointFailureBase 2 p ^ V.card := by
  let μ := canonicalMarkedLoopMeasure b v T α
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b v T) := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure (MarkedSegment.markLaw α : Measure (Fin b.particles → Bool)) := by
    unfold MarkedSegment.markLaw
    infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ canonicalMarkedLoopMeasure; infer_instance
  let test (phase : Bool) (w : GoodSiteWitness.Position) : Set (CanonicalMarkedLoopSample b) :=
    {z | canonicalPhaseClosePair b (if phase then 1 else 0)
      (warmTransportOpenSiteBall b r (center w)) clearance (canonicalLoopHalfPath b T false z.1)}
  let q := p ^ (1 / (16 : ℝ))
  have hq : q ≤ 1 := (ENNReal.rpow_le_rpow hp (by positivity)).trans_eq (ENNReal.one_rpow _)
  have hTest (S : Finset GoodSiteWitness.Position) (hSV : S ⊆ V) (hS : OpenArmBalanced S (blockAt N))
      (phase : Bool) : μ {z | ∀ w ∈ S, z ∈ test phase w} ≤ q ^ ((4 * Fintype.card Bool ^ 2) * S.card) := by
    have hPow : q ^ ((4 * Fintype.card Bool ^ 2) * S.card) = p ^ S.card := by
      rw [show 4 * Fintype.card Bool ^ 2 = 16 by simp, pow_mul]
      congr 1
      change (p ^ (1 / (16 : ℝ))) ^ (16 : ℕ) = p
      rw [← ENNReal.rpow_mul_natCast]
      norm_num
    rw [hPow]
    by_cases hNonempty : S.Nonempty
    · exact hPhases S (hV.mono_balanced hSV hNonempty hS) phase
    · rw [Finset.not_nonempty_iff_eq_empty.mp hNonempty]
      simp
  calc
    _ ≤ μ {z | ∀ w ∈ V, ∃ phase, z ∈ test phase w} := by
      apply measure_mono
      intro z hz w hw
      rcases hz w hw with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    _ ≤ (2 : ℝ≥0∞) * (2 * q) ^ V.card := by
      simpa only [Fintype.card_bool, Nat.cast_ofNat] using
        measure_openArm_allBad_le μ V (blockAt N) hV.2.2.1 test (by simp) hq hTest
    _ ≤ (2 : ℝ≥0∞) ^ V.card * (2 * q) ^ V.card :=
      mul_le_mul' (by simpa only [pow_one] using
        pow_le_pow_right' (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Finset.one_le_card.mpr hV.1)) le_rfl
    _ = _ := by rw [← mul_pow, goodSiteJointFailureBase, ← mul_assoc]; rfl

end
end BoseEinstein
