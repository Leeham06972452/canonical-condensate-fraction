import BoseEinstein.CanonicalTerminalSymmetricCut
import BoseEinstein.LocalCubeRestrictionFormDerivative

/-! # Local quadratic forms in the actual sharp-cut spectator columns -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology
open private cutInsideMeasure_eq_pi from BoseEinstein.CanonicalTerminalOccupationProjection

noncomputable section

section Product

variable {X Y J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Parseval in the spectator variable. It applies to any local test wave
and keeps the exact product-wave partial trace. -/
theorem hasSum_localExchangeOutputColumn_test_sq
    (B : HilbertBasis J ℂ (Lp ℂ 2 ν)) (f : Lp ℂ 2 (μ.prod ν)) (a : Lp ℂ 2 μ) :
    HasSum (fun j ↦ ‖⟪a, localExchangeOutputColumn f (B j)⟫_ℂ‖ ^ 2)
      (‖partialInnerProductL a f‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (B.repr (partialInnerProductL a f))
  rw [B.repr.norm_map] at h
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, HilbertBasis.repr_apply_apply,
    inner_localExchangeOutputColumn, cutProductL2_partialInnerProductL] using h

/-- The spectator sum for one local test is its integrated squared fibre
coefficient. -/
theorem tsum_localExchangeOutputColumn_test_sq
    (B : HilbertBasis J ℂ (Lp ℂ 2 ν)) (f : Lp ℂ 2 (μ.prod ν)) (a : Lp ℂ 2 μ) :
    (∑' j, ‖⟪a, localExchangeOutputColumn f (B j)⟫_ℂ‖ ^ 2) =
      ∫ y, ‖∫ x, conj (a x) * f (x, y) ∂μ‖ ^ 2 ∂ν := by
  rw [(hasSum_localExchangeOutputColumn_test_sq B f a).tsum_eq, ← integral_lp_norm_sq]
  apply integral_congr_ae
  filter_upwards [partialInnerProductL_ae a f] with y hy
  rw [hy]
  rfl

end Product

section Cut

variable (b : Box) (S : Finset (Fin b.particles)) {Q : Set (Fin 3 → ℝ)}
  [IsFiniteMeasure ((volume : Measure (Fin 3 → ℝ)).restrict Q)]

private instance finite_cutInsideMeasure' :
    IsFiniteMeasure (cutInsideMeasure b S Q) := by
  rw [cutInsideMeasure_eq_pi]
  infer_instance

private instance finite_cutOutsideMeasure' :
    IsFiniteMeasure (cutOutsideMeasure b S Q) := by
  unfold cutOutsideMeasure
  infer_instance

variable {K J : Type*} (A : K → Lp ℂ 2 (cutInsideMeasure b S Q)) (D : Finset K)
  (e : K → ℝ)

/-- Finite spectral quadratic form on the actual joint cut wave, expressed
by its partial inner products in the Cartesian local variables. -/
def cutBranchLocalQuadraticForm (u : LocalCubeCutL2 b S Q) : ℝ :=
  ∑ k ∈ D, e k * ‖partialInnerProductL (μ := cutInsideMeasure b S Q)
    (ν := cutOutsideMeasure b S Q) (A k) u‖ ^ 2

private theorem continuous_cutBranchLocalQuadraticForm :
    Continuous (cutBranchLocalQuadraticForm b S A D e) := by
  exact continuous_finsetSum _ (fun k _ ↦
    continuous_const.mul (((partialInnerProductL
      (μ := cutInsideMeasure b S Q) (ν := cutOutsideMeasure b S Q) (A k)).continuous.norm).pow 2))

/-- A finite sum of local modal energies in the actual partial trace agrees
exactly with the joint quadratic form. -/
theorem cutBranchLocalQuadraticForm_eq_tsum_columns
    (B : HilbertBasis J ℂ (Lp ℂ 2 (cutOutsideMeasure b S Q))) (u : LocalCubeCutL2 b S Q) :
    cutBranchLocalQuadraticForm b S A D e u =
      ∑' j, ∑ k ∈ D, e k * ‖⟪A k, localExchangeOutputColumn
        (μ := cutInsideMeasure b S Q) (ν := cutOutsideMeasure b S Q) u (B j)⟫_ℂ‖ ^ 2 := by
  unfold cutBranchLocalQuadraticForm
  rw [Summable.tsum_finsetSum]
  · exact Finset.sum_congr rfl (fun k _ ↦
      ((hasSum_localExchangeOutputColumn_test_sq
        (μ := cutInsideMeasure b S Q) (ν := cutOutsideMeasure b S Q) B u (A k)).mul_left (e k)).tsum_eq.symm)
  · intro k _
    exact (hasSum_localExchangeOutputColumn_test_sq
      (μ := cutInsideMeasure b S Q) (ν := cutOutsideMeasure b S Q) B u (A k)).summable.mul_left _

private theorem cutBranchLocalQuadraticForm_le_of_smoothJet
    (hBound : ∀ f : LocalCubeInside b S → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      (∑ k ∈ D, e k * ‖∫ x, conj (A k x) * f x ∂cutInsideMeasure b S Q‖ ^ 2) ≤
        ∑ p : LocalCubeDirection b S,
          ∫ x, ‖fderiv ℝ f x (Pi.single p.1 (Pi.single p.2 1))‖ ^ 2 ∂cutInsideMeasure b S Q)
    (u : LocalCubeCutJet b S Q) (hu : u ∈ localCubeSmoothJets b S Q) :
    cutBranchLocalQuadraticForm b S A D e u.1 ≤ ∑ p, ‖u.2 p‖ ^ 2 := by
  obtain ⟨F, hSmooth, hf, hg⟩ := hu
  let μ := cutInsideMeasure b S Q
  let ν := cutOutsideMeasure b S Q
  let W (k : K) := partialInnerProductL (μ := μ) (ν := ν) (A k) u.1
  let G (p : LocalCubeDirection b S) (y : LocalCubeOutside b S) :=
    ∫ x, ‖u.2 p (x, y)‖ ^ 2 ∂μ
  have hA : ∀ᵐ y ∂ν, ∀ k : D,
      W k.val y = ∫ x, conj (A k.val x) * u.1 (x, y) ∂μ :=
    ae_all_iff.mpr fun k ↦ partialInnerProductL_ae (A k.val) u.1
  have hF := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hf)
  have hG := ae_all_iff.mpr (fun p : LocalCubeDirection b S ↦
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hg p)))
  have hPoint : ∀ᵐ y ∂ν, ∑ k ∈ D, e k * ‖W k y‖ ^ 2 ≤ ∑ p, G p y := by
    filter_upwards [hA, hF, hG] with y hy hFy hGy
    have hW (k : K) (hk : k ∈ D) : W k y = ∫ x, conj (A k x) * F (x, y) ∂μ := by
      rw [hy ⟨k, hk⟩]
      exact integral_congr_ae (hFy.mono fun x hx ↦ congrArg (conj (A k x) * ·) hx)
    have hDer (p : LocalCubeDirection b S) :
        G p y = ∫ x, ‖fderiv ℝ (fun x ↦ F (x, y)) x (Pi.single p.1 (Pi.single p.2 1))‖ ^ 2 ∂μ :=
      integral_congr_ae ((hGy p).mono (fun x hx ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hx))
    rw [Finset.sum_congr rfl (fun k hk ↦ by rw [hW k hk])]
    simp only [hDer]
    exact hBound _ (hSmooth y)
  have hWInt (k : K) : Integrable (fun y ↦ e k * ‖W k y‖ ^ 2) ν :=
    ((Lp.memLp (W k)).integrable_norm_pow (by norm_num)).const_mul _
  have hGInt (p : LocalCubeDirection b S) : Integrable (G p) ν :=
    ((Lp.memLp (u.2 p)).integrable_norm_pow (by norm_num)).integral_prod_right
  have h := integral_mono_ae (integrable_finsetSum D (fun k _ ↦ hWInt k))
    (integrable_finsetSum Finset.univ (fun p _ ↦ hGInt p)) hPoint
  rw [integral_finsetSum _ (fun k _ ↦ hWInt k), integral_finsetSum _ (fun p _ ↦ hGInt p)] at h
  have hE (p : LocalCubeDirection b S) : (∫ y, G p y ∂ν) = ‖u.2 p‖ ^ 2 := by
    rw [← integral_lp_norm_sq]
    exact (integral_prod_symm _ ((Lp.memLp (u.2 p)).integrable_norm_pow (by norm_num))).symm
  simp only [integral_const_mul, integral_lp_norm_sq, hE] at h
  exact h

set_option maxHeartbeats 750000 in
/-- Closure of the finite spectral inequality in the graph norm. -/
private theorem cutBranchLocalQuadraticForm_le_of_closure
    (hBound : ∀ f : LocalCubeInside b S → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      (∑ k ∈ D, e k * ‖∫ x, conj (A k x) * f x ∂cutInsideMeasure b S Q‖ ^ 2) ≤
        ∑ p : LocalCubeDirection b S,
          ∫ x, ‖fderiv ℝ f x (Pi.single p.1 (Pi.single p.2 1))‖ ^ 2 ∂cutInsideMeasure b S Q)
    (w : LocalCubeCutJet b S Q) (hw : w ∈ closure (localCubeSmoothJets b S Q)) :
    cutBranchLocalQuadraticForm b S A D e w.1 ≤ ∑ p, ‖w.2 p‖ ^ 2 := by
  let C : Set (LocalCubeCutJet b S Q) :=
    {z | cutBranchLocalQuadraticForm b S A D e z.1 ≤ ∑ p, ‖z.2 p‖ ^ 2}
  have hLeft : Continuous (fun z : LocalCubeCutJet b S Q ↦
      cutBranchLocalQuadraticForm b S A D e z.1) :=
    (continuous_cutBranchLocalQuadraticForm b S A D e).comp continuous_fst
  have hRight : Continuous (fun z : LocalCubeCutJet b S Q ↦
      ∑ p : LocalCubeDirection b S, ‖z.2 p‖ ^ 2) := by
    apply continuous_finsetSum
    intro p _
    have hp : Continuous (fun z : LocalCubeCutJet b S Q ↦ z.2 p) :=
      (continuous_apply p).comp continuous_snd
    exact hp.norm.pow 2
  have hC : IsClosed C := isClosed_le hLeft hRight
  have hIn : localCubeSmoothJets b S Q ⊆ C := fun z hz ↦
    cutBranchLocalQuadraticForm_le_of_smoothJet b S A D e hBound z hz
  exact closure_minimal hIn hC hw

variable (hQ : MeasurableSet Q) (hSub : Q ⊆ localHalfOpenCube 0 b.side.val)

set_option maxHeartbeats 750000 in
/-- A finite local quadratic bound established on smooth Cartesian fibres
passes to every physical sharp-cut form-domain wave. This controls the
actual spectator columns of the Gibbs reduction, including the cut faces. -/
theorem cutBranch_columnsQuadraticForm_le_of_mem_formDomain
    (B : HilbertBasis J ℂ (Lp ℂ 2 (cutOutsideMeasure b S Q)))
    (hBound : ∀ f : LocalCubeInside b S → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      (∑ k ∈ D, e k * ‖∫ x, conj (A k x) * f x ∂cutInsideMeasure b S Q‖ ^ 2) ≤
        ∑ p : LocalCubeDirection b S,
          ∫ x, ‖fderiv ℝ f x (Pi.single p.1 (Pi.single p.2 1))‖ ^ 2 ∂cutInsideMeasure b S Q)
    {v : Interaction} {u : Jet b} (hu : u ∈ formDomain b v) :
    (∑' j, ∑ k ∈ D, e k * ‖⟪A k, localExchangeOutputColumn
      (μ := cutInsideMeasure b S Q) (ν := cutOutsideMeasure b S Q)
      (localCubeCutRestrict b S hQ hSub u.1) (B j)⟫_ℂ‖ ^ 2) ≤
        ∑ p : LocalCubeDirection b S, ‖(localCubeCutRestrictJet b S hQ hSub u).2 p‖ ^ 2 := by
  let w : LocalCubeCutJet b S Q := localCubeCutRestrictJet b S hQ hSub u
  have hw : w ∈ closure (localCubeSmoothJets b S Q) :=
    localCubeCutRestrictJet_of_mem_formDomain b S hQ hSub hu
  have h := cutBranchLocalQuadraticForm_le_of_closure b S A D e hBound w hw
  rw [cutBranchLocalQuadraticForm_eq_tsum_columns b S A D e B w.1] at h
  exact h

end Cut

end
end BoseEinstein
