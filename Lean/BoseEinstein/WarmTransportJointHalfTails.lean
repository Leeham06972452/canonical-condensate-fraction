import BoseEinstein.WarmTransportHalfKernelDegrees
import BoseEinstein.WarmTransportCanonicalSiteHalfPaths

/-! Joint warm visitor and irregularity tests under the original marked loop law. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting GoodSiteWitness
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private sum_testedMeshVisitorWeight_eq from BoseEinstein.CanonicalMarkedJointIrregularity
open private measure_exp_score_ge_le from BoseEinstein.CanonicalColdEligibleSupply
open private two_mul_coldSiteExp_le_pow from BoseEinstein.CanonicalSubperiodColdBalancedTails

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature) (α : Icc (0 : ℝ) 1)

local notation "Ω" => CanonicalMarkedLoopSample b
local notation "μ" => canonicalMarkedLoopMeasure b v T α
local notation "D" => (Nat.cast ((2 * coldNativeSiteOverlap + 1) ^ 3 : ℕ) : ℝ)

/-- The Laplace moment of a warm half-period score on the original marked law. -/
def warmTransportHalfScoreMoment {m : ℕ} (S : Finset (Child m)) (R η : ℝ)
    (E : Set (ConfigurationPath 1 b.side)) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b (coldNativeUpperSiteScore b S R η E)
    (canonicalMarkedFirstHalf b T p))) ∂μ

/-- Localized coefficients at the warm half-period control its true Laplace moment. -/
theorem warmTransportHalfScoreMoment_le_of_kernel {m : ℕ} (S : Finset (Child m))
    (hS : S.Nonempty) (R : ℝ) {η : ℝ} (hη : 0 ≤ η)
    {E : Set (ConfigurationPath 1 b.side)} (hE : MeasurableSet E)
    (h : ℝ) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (q : ℝ≥0∞) (Y : ℝ)
    (hMajor : ∀ e, bridgeEndpointKernel (b.withParticles 1) (T.val⁻¹ / 2)
      (fun ω ↦ ENNReal.ofReal (Real.exp (coldNativeUpperSiteScore b S R η E ω) - 1)) e ≤
        q * coldSingletonLocalizedHeatTest b h ψ e)
    (hCoeff : ∀ j ≤ b.particles, canonicalColdCloseKernelCoefficient b v T (T.val⁻¹ / 2) h ψ q j ≤
      ((2 : ℝ≥0∞)⁻¹) ^ j * ENNReal.ofReal (Real.exp ((S.card : ℝ) * Y))) :
    warmTransportHalfScoreMoment b v T α S R η E ≤
      ENNReal.ofReal (Real.exp ((S.card : ℝ) * (Y + Real.log 2))) := by
  have hF : Measurable (coldNativeUpperSiteScore b S R η E) :=
    measurable_testedMeshVisitorWeight S (torusMeshCenter b.side) (200 * R) coldNativeSiteOverlap η hE
  have hF₀ := testedMeshVisitorWeight_nonneg S (torusMeshCenter b.side) (200 * R) coldNativeSiteOverlap hη E
  have hSum := lintegral_canonicalMarkedWarmHalf_expScore_le_of_localizedKernel b v T α
    hF hF₀ h hψ q ((S.card : ℝ) * Y) hMajor hCoeff
  refine hSum.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have hCard : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr hS
  rw [mul_add]
  linarith only [le_mul_of_one_le_left (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hCard]

private def warmHalfVisitors (R : ℝ) (E : Set (ConfigurationPath 1 b.side)) (x : Torus b.side)
    (p : Ω) (s : Bool) : Finset (Fin b.particles) :=
  canonicalHalfTestedLabels b (E ∩ {ω | pathVisitsBall b.side (200 * R) x 0 ω})
    (canonicalLoopHalfPath b T s p.1)

private theorem joint_warmHalfVisitors_le {m : ℕ} (S : Finset (Child m))
    (R : ℝ) (k : ℕ) {η : ℝ} (hη : 0 ≤ η) {E : Set (ConfigurationPath 1 b.side)} (hE : MeasurableSet E)
    {A : Set Ω} (hLocal : ∀ p ∈ A, ∀ i ∈ S, k ≤
      (warmHalfVisitors b T R E (torusMeshCenter b.side i) p false).card +
        (warmHalfVisitors b T R E (torusMeshCenter b.side i) p true).card)
    {Y : ℝ} (hMoment : warmTransportHalfScoreMoment b v T α S R η E ≤
      ENNReal.ofReal (Real.exp ((S.card : ℝ) * Y))) :
    μ A ≤ 2 * ENNReal.ofReal (Real.exp ((S.card : ℝ) * (Y - η * k / (2 * D)))) := by
  let F := coldNativeUpperSiteScore b S R η E
  let x := (S.card : ℝ) * (η * k / (2 * D))
  let score (s : Bool) (p : Ω) := canonicalColdArcTotalScore b F (canonicalLoopHalfPath b T s p.1)
  let H (s : Bool) : Set Ω := {p | x ≤ score s p}
  have hF : Measurable F := measurable_testedMeshVisitorWeight S (torusMeshCenter b.side) (200 * R)
    coldNativeSiteOverlap η hE
  have hScoreMeas (s : Bool) : Measurable (score s) := (measurable_canonicalColdArcTotalScore b hF).comp
    ((measurable_canonicalLoopHalfPath b T s).comp measurable_fst)
  have hs₀ : μ (H false) ≤ ENNReal.ofReal (Real.exp ((S.card : ℝ) * (Y - η * k / (2 * D)))) := by
    rw [mul_sub]
    exact measure_exp_score_ge_le _ (hScoreMeas false) hMoment
  have hs₁ : μ (H true) ≤ ENNReal.ofReal (Real.exp ((S.card : ℝ) * (Y - η * k / (2 * D)))) := by
    have hSwap := measurePreserving_canonicalMarkedSwapBranches b v T α
    rw [show H true = canonicalMarkedSwapBranches b ⁻¹' H false from rfl,
      hSwap.measure_preimage (measurableSet_le measurable_const (hScoreMeas false)).nullMeasurableSet]
    exact hs₀
  have hSub : A ⊆ H false ∪ H true := by
    intro p hp
    let C (i : Child m) (s : Bool) : ℝ :=
      (warmHalfVisitors b T R E (torusMeshCenter b.side i) p s).card
    have hCount : (S.card : ℝ) * k ≤ ∑ i ∈ S, (C i false + C i true) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i hi ↦ by have h := hLocal p hp i hi; dsimp only [C]; exact_mod_cast h
    have hScore (s : Bool) : score s p = (η / D) * ∑ i ∈ S, C i s :=
      sum_testedMeshVisitorWeight_eq S (torusMeshCenter b.side) (200 * R) coldNativeSiteOverlap η E
        (canonicalLoopHalfPath b T s p.1)
    have hSum : 2 * x ≤ score false p + score true p := by
      rw [hScore false, hScore true, ← mul_add, ← Finset.sum_add_distrib]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hCount (div_nonneg hη (by positivity)))
      dsimp only [x]
      ring_nf
      exact le_rfl
    exact or_iff_not_imp_left.mpr (fun h ↦ by
      change ¬ x ≤ score false p at h
      change x ≤ score true p
      linarith)
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans
    ((add_le_add hs₀ hs₁).trans_eq (two_mul _).symm))

/-- The two physical warm half-periods jointly satisfy the visitor cap once
their one-sided score moment has a sufficiently small per-site budget. -/
theorem measure_joint_warmTransportHalfVisitorFail_le {m : ℕ} (S : Finset (Child m))
    (hS : S.Nonempty) (R : ℝ) (cap : ℕ) {η Y : ℝ} (hη : 0 ≤ η) {p : ℝ≥0∞}
    (hBase : 2 * ENNReal.ofReal (Real.exp (Y - η * (cap + 1 : ℕ) / (2 * D))) ≤ p)
    (hMoment : warmTransportHalfScoreMoment b v T α S R η univ ≤
      ENNReal.ofReal (Real.exp ((S.card : ℝ) * Y))) :
    μ {ω | ∀ i ∈ S, WarmTransportHalfVisitorFail b T R cap (torusMeshCenter b.side i) ω.1} ≤
      p ^ S.card := by
  have hTail := joint_warmHalfVisitors_le b v T α S R (cap + 1) hη MeasurableSet.univ
    (A := {ω | ∀ i ∈ S, WarmTransportHalfVisitorFail b T R cap (torusMeshCenter b.side i) ω.1})
    (fun ω hω i hi ↦ by
      simpa only [warmHalfVisitors, Set.univ_inter] using Nat.succ_le_of_lt (hω i hi)) hMoment
  exact hTail.trans ((two_mul_coldSiteExp_le_pow (Finset.card_pos.mpr hS) _).trans (pow_le_pow_left' hBase _))

/-- The joint warm irregular-visitor test uses the exact projected event,
with no independence assumed between the physical halves. -/
theorem measure_joint_warmTransportHalfRegularFail_le {m : ℕ} (S : Finset (Child m))
    (hS : S.Nonempty) (R u : ℝ) {η Y : ℝ} (hη : 0 ≤ η) {p : ℝ≥0∞}
    {E : Set (ConfigurationPath 1 b.side)} (hE : MeasurableSet E)
    (hIrregular : goodSiteExactProjectedIrregular b.side (T.val⁻¹ / 2) u ⊆ E)
    (hBase : 2 * ENNReal.ofReal (Real.exp (Y - η / (2 * D))) ≤ p)
    (hMoment : warmTransportHalfScoreMoment b v T α S R η E ≤
      ENNReal.ofReal (Real.exp ((S.card : ℝ) * Y))) :
    μ {ω | ∀ i ∈ S, WarmTransportHalfRegularFail b T R u (torusMeshCenter b.side i) ω.1} ≤
      p ^ S.card := by
  have hTail := joint_warmHalfVisitors_le b v T α S R 1 hη hE
    (A := {ω | ∀ i ∈ S, WarmTransportHalfRegularFail b T R u (torusMeshCenter b.side i) ω.1})
    (fun ω hω i hi ↦ by
      obtain ⟨s, j, hVisit, hBad⟩ := hω i hi
      let C (a : Bool) := warmHalfVisitors b T R E (torusMeshCenter b.side i) ω a
      have hj : j ∈ C s := by
        simp only [C, warmHalfVisitors, canonicalHalfTestedLabels, Finset.mem_filter, Finset.mem_univ,
          true_and, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨hIrregular hBad, hVisit⟩
      have hOne : 1 ≤ (C s).card := Finset.card_pos.mpr ⟨j, hj⟩
      change 1 ≤ (C false).card + (C true).card
      cases s
      · exact hOne.trans (Nat.le_add_right _ _)
      · exact hOne.trans (Nat.le_add_left _ _)) hMoment
  rw [Nat.cast_one, mul_one] at hTail
  exact hTail.trans ((two_mul_coldSiteExp_le_pow (Finset.card_pos.mpr hS) _).trans (pow_le_pow_left' hBase _))

/-- Convert the visitor test on valid mesh cells to the witness coordinates
used by the canonical certified tests. -/
theorem measure_warmTransportWitnessVisitorFail_le_of_mesh
    {m : ℕ} (V : Finset GoodSiteWitness.Position) (hValid : ∀ w ∈ V, ∀ j, w j < m)
    (R : ℝ) (cap : ℕ) (center : GoodSiteWitness.Position → Torus b.side)
    (hCenter : ∀ w (hw : w ∈ V), center w = torusMeshCenter b.side (fun j ↦ ⟨w j, hValid w hw j⟩))
    {p : ℝ≥0∞}
    (hMesh : μ {ω | ∀ i ∈ subperiodWitnessSites V hValid,
      WarmTransportHalfVisitorFail b T R cap (torusMeshCenter b.side i) ω.1} ≤ p ^ V.card) :
    μ {ω | ∀ w ∈ V, WarmTransportHalfVisitorFail b T R cap (center w) ω.1} ≤ p ^ V.card := by
  refine (measure_mono ?_).trans hMesh
  intro z hz i hi
  obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hi
  exact hCenter w.val w.property ▸ hz w.val w.property

end
end BoseEinstein
