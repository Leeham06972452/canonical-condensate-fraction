import BoseEinstein.SparseFieldBoundedColdSingletonTrace
import BoseEinstein.SparseFieldColdDyadicSpectrum
import BoseEinstein.CanonicalColdShiftedSpectralInterpolation

/-! Affine interpolation of the actual bounded attractive singleton windows. -/
namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

open private natMultiple_pos from BoseEinstein.SparseFieldColdTiltedSpectral
open private dyadicTime_pos from BoseEinstein.StaticProbeHardSphereEigen
open private summable_coldDiagonalTraceTerm from BoseEinstein.CanonicalMarkedColdSpectralInterpolation

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The actual attractive heat weights remain summable at every positive dyadic multiple
of the reference time, in the same basis. -/
theorem summable_staticProbeBoundedAttractiveHeatWeight_dyadicMultiple
    (b : Box) (a : BoundedRepulsion) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b (.bounded a) T)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    {t : ℝ} (ht : 0 < t) {I : Type} (U : HilbertBasis I ℂ (BosonicL2 b)) (E : I → ℝ)
    (hEigen : ∀ i, staticProbeBoundedHeat b a (measurable_const.sub hf)
      (fun x ↦ sub_nonneg.mpr (hfC x)) ht (U i) = (Real.exp (-t * E i) : ℂ) • U i)
    (p n : ℕ) :
    let s := ((n : ℝ) + 1) * (t * (1 / 2 : ℝ) ^ p)
    Summable (fun i ↦ Real.exp (-s * (E i - C * b.particles))) := by
  intro s
  let w (x : Torus b.side) := C - f x
  let hw : Measurable w := measurable_const.sub hf
  let hw₀ (x : Torus b.side) : 0 ≤ w x := sub_nonneg.mpr (hfC x)
  have hwC (x : Torus b.side) : |w x| ≤ C :=
    (abs_of_nonneg (hw₀ x)).trans_le (sub_le_self _ (hf₀ x))
  have hs : 0 < s := natMultiple_pos (dyadicTime_pos ht p) n
  let R : Temperature := ⟨s⁻¹, inv_pos.mpr hs⟩
  have hZ' := interactionPartitionFunction_pos_of_pos b (.bounded a) T R hZ
  have hRt : R.val⁻¹ = s := inv_inv s
  have hTime : ((n : ℝ) + 1) * (t * (1 / 2 : ℝ) ^ (p + 1)) = R.val⁻¹ / 2 := by
    rw [hRt, pow_succ]
    change ((n : ℝ) + 1) * (t * ((1 / 2 : ℝ) ^ p * (1 / 2))) = _
    dsimp only [s]
    ring
  let A (τ : {u : ℝ // 0 < u}) := staticProbeBoundedHeat b a hw hw₀ τ.property
  have hAtime : (⟨_, natMultiple_pos (dyadicTime_pos ht (p + 1)) n⟩ : {u : ℝ // 0 < u}) =
      ⟨R.val⁻¹ / 2, half_pos (inv_pos.mpr R.property)⟩ := Subtype.ext hTime
  have hR (i : I) : A ⟨R.val⁻¹ / 2, half_pos (inv_pos.mpr R.property)⟩ (U i) =
      (Real.exp (-(R.val⁻¹ / 2) * E i) : ℂ) • U i := by
    have h := staticProbeBoundedHeat_dyadicMultiple_apply_of_apply b a hw hw₀ hwC ht (U i) (hEigen i) (p + 1) n
    change A ⟨_, natMultiple_pos (dyadicTime_pos ht (p + 1)) n⟩ (U i) = _ at h
    rw [hAtime] at h
    simpa only [hTime, mul_assoc] using h
  have hS : Summable (fun i ↦ Real.exp (-s * E i)) :=
    (staticProbeBoundedSpectralBoltzmann_hasSum b a R hZ' hw hw₀ hwC U E hR).summable.congr (fun i ↦ by
      rw [boltzmannWeight, div_eq_mul_inv]
      change Real.exp (-E i * R.val⁻¹) = _
      rw [hRt]
      congr 1
      ring)
  refine (hS.mul_left (Real.exp (s * C * b.particles))).congr fun i ↦ ?_
  rw [← Real.exp_add]
  congr 1
  ring

set_option maxHeartbeats 2300000 in
/-- The original compensated singleton trace is controlled by its two
one-particle endpoint moments, with the fugacity shift on the bath term. -/
theorem boundedColdAttractiveSingletonTrace_le_shifted_affine
    (b : Box) (m : ℕ) (a : BoundedRepulsion) (T : Temperature) {s : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (g : Lp ℂ 2 (volume : Measure (Torus b.side))) (g₀ : Torus b.side → ℂ)
    (hg : Measurable g₀) {M : ℝ} (hM : 0 ≤ M) (hgB : ∀ x, ‖g₀ x‖ ≤ M) (hgEq : g =ᵐ[volume] g₀)
    {I J : Type} [Countable J]
    (U : HilbertBasis I ℂ (BosonicL2 (b.withParticles m)))
    (V : HilbertBasis J ℂ (BosonicL2 (b.withParticles (m + 1))))
    (E : I → ℝ) (F : J → ℝ)
    (hU : ∀ i, staticProbeBoundedAttractiveHeat (b.withParticles m) a hf hfC hs (U i) =
      (Real.exp (-s * E i) : ℂ) • U i)
    (hV : ∀ j, staticProbeBoundedAttractiveHeat (b.withParticles (m + 1)) a hf hfC (sub_pos.mpr hShort) (V j) =
      (Real.exp (-(T.val⁻¹ - s) * F j) : ℂ) • V j)
    (hE : Summable (boltzmannWeight E T)) (hF : Summable (boltzmannWeight F T))
    (hEpos : 0 < partitionFunction E T) (hFpos : 0 < partitionFunction F T)
    (hW : Summable (fun j ↦ Real.exp (-(T.val⁻¹ - s) * F j))) {χ : ℝ} (hχ : 0 < χ) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    letI : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
    letI : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
    let D := boundedColdSmearedAnnihilationProduct b m 1 (fun _ ↦ g)
    let r := s / T.val⁻¹
    χ ^ r * ((m + 1 : ℕ) * (∫ p : LabelledEndpoints B,
      (symmetrizedAttractiveKernel B (.bounded a) (T.val⁻¹ - s) f p : ℂ) *
        coldBoundedAttractiveSingletonSmearedTest b m a s f g₀ p ∂EndpointVolume B).re) ≤
      (1 - r) * (∑' j, boltzmannWeight F T j * ‖D (V j)‖ ^ 2) +
        r * (χ * ∑' i, boltzmannWeight E T i * ‖D.adjoint (U i)‖ ^ 2) := by
  intro A B D r
  let _ : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
  let _ : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
  let x := boltzmannWeight E T
  let y := boltzmannWeight F T
  have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hr : 0 ≤ r := div_nonneg hs.le hβ.le
  have hr' : r ≤ 1 := (div_le_one₀ hβ).mpr hShort.le
  have hEq := descFactorial_mul_integral_coldBoundedAttractiveSingletonSmearedTest_eq_trace b m a T hs hShort
    hf hf₀ hfC g g₀ hg hM hgB hgEq U V E F hU hV hE hF hEpos hFpos hW
  dsimp only at hEq
  simp_rw [bufferedSpectralEntry_self_eq_ofReal] at hEq
  have hBound := tsum_coldDiagonalTraceTerm_le_shifted_affine U V x y
    (fun i ↦ (boltzmannWeight_pos E T i).le) (fun j ↦ (boltzmannWeight_pos F T j).le)
    hE hF hEpos hFpos hχ D hr hr'
  have hSummable := summable_coldDiagonalTraceTerm U V x y
    (fun i ↦ (boltzmannWeight_pos E T i).le) (fun j ↦ (boltzmannWeight_pos F T j).le)
    hE hF hEpos hFpos D hr hr'
  change ((m + 1 : ℕ) : ℂ) * (∫ p : LabelledEndpoints B,
      (symmetrizedAttractiveKernel B (.bounded a) (T.val⁻¹ - s) f p : ℂ) *
        coldBoundedAttractiveSingletonSmearedTest b m a s f g₀ p ∂EndpointVolume B) =
    ∑' p, ((coldDiagonalTraceTerm U V x y D r p : ℝ) : ℂ) at hEq
  have hCast := Complex.ofRealCLM.map_tsum hSummable
  change ((∑' p, coldDiagonalTraceTerm U V x y D r p : ℝ) : ℂ) =
    ∑' p, ((coldDiagonalTraceTerm U V x y D r p : ℝ) : ℂ) at hCast
  rw [← hCast] at hEq
  have hRe := congrArg Complex.re hEq
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.ofReal_re] at hRe
  rw [hRe]
  exact hBound

end
end BoseEinstein
