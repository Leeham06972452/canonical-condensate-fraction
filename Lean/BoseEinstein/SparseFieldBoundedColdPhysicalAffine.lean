import BoseEinstein.SparseFieldBoundedColdSingletonAffine

/-! Physical dyadic singleton trace for bounded repulsion. -/
namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

open private dyadicTime_pos from BoseEinstein.StaticProbeHardSphereEigen
open private natMultiple_pos from BoseEinstein.SparseFieldColdTiltedSpectral

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Both physical attractive windows share the full thermal spectral basis. -/
def boundedColdAttractiveSpectrum (b : Box) (a : BoundedRepulsion) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) :=
  staticProbeBoundedSpectralResolution b a (measurable_const.sub hf)
    (hfc.mono fun _ hx ↦ continuousAt_const.sub hx) (fun x ↦ sub_nonneg.mpr (hfC x))
    (fun x ↦ (abs_of_nonneg (sub_nonneg.mpr (hfC x))).trans_le (sub_le_self _ (hf₀ x)))
    (half_pos (inv_pos.mpr T.property))

theorem hasSum_boundedColdAttractiveSpectrum (b : Box) (a : BoundedRepulsion) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) :
    let S := boundedColdAttractiveSpectrum b a T hf hfc hf₀ hfC
    HasSum (boltzmannWeight (fun i ↦ S.energy i - C * b.particles) T)
      (canonicalStaticFieldLoopMeasure b (.bounded a) T f 1 univ).toReal :=
  hasSum_staticProbeBoundedAttractiveBoltzmannWeight b a T (boundedPartitionFunction_pos b a T) hf hfc hf₀ hfC

theorem countable_boundedColdAttractiveSpectrum (b : Box) (a : BoundedRepulsion) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) :
    Countable (boundedColdAttractiveSpectrum b a T hf hfc hf₀ hfC).Index := by
  let S := boundedColdAttractiveSpectrum b a T hf hfc hf₀ hfC
  let W := boltzmannWeight (fun i ↦ S.energy i - C * b.particles) T
  have hS : Summable W := (hasSum_boundedColdAttractiveSpectrum b a T hf hfc hf₀ hfC).summable
  have hSupp : Function.support W = univ := eq_univ_of_forall fun i ↦ (boltzmannWeight_pos _ _ i).ne'
  exact Set.countable_univ_iff.mp (hSupp ▸ hS.countable_support)

theorem boundedColdAttractiveSpectrum_dyadic_apply (b : Box) (a : BoundedRepulsion) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) (p n : ℕ)
    {s : ℝ} (hs : 0 < s) (hTime : s = ((n : ℝ) + 1) * (T.val⁻¹ / 2 * (1 / 2 : ℝ) ^ p)) :
    let S := boundedColdAttractiveSpectrum b a T hf hfc hf₀ hfC
    ∀ i, staticProbeBoundedAttractiveHeat b a hf hfC hs (S.basis i) =
      (Real.exp (-s * (S.energy i - C * b.particles)) : ℂ) • S.basis i := by
  intro S i
  let ht := half_pos (inv_pos.mpr T.property)
  let A (x : {t : ℝ // 0 < t}) := staticProbeBoundedAttractiveHeat b a hf hfC x.property
  have h := staticProbeBoundedAttractiveHeat_dyadicMultiple_apply_of_complement b a hf hf₀ hfC
    ht (S.basis i) (S.heat_eigen i) p n
  change A ⟨_, natMultiple_pos (dyadicTime_pos ht p) n⟩ (S.basis i) = _ at h
  rw [show (⟨_, natMultiple_pos (dyadicTime_pos ht p) n⟩ : {t : ℝ // 0 < t}) = ⟨s, hs⟩
      from Subtype.ext hTime.symm, ← hTime] at h
  exact h

set_option maxHeartbeats 2200000 in
/-- The bounded attractive bath and complementary window give an affine
upper bound in the exact thermal eigenbases. -/
theorem boundedColdAttractiveSingletonTrace_le_physical_dyadic_affine
    (b : Box) (m : ℕ) (a : BoundedRepulsion) (T : Temperature)
    {s : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (p n k : ℕ)
    (hTimeA : s = ((n : ℝ) + 1) * (T.val⁻¹ / 2 * (1 / 2 : ℝ) ^ p))
    (hTimeB : T.val⁻¹ - s = ((k : ℝ) + 1) * (T.val⁻¹ / 2 * (1 / 2 : ℝ) ^ p))
    (g : Lp ℂ 2 (volume : Measure (Torus b.side))) (g₀ : Torus b.side → ℂ)
    (hg : Measurable g₀) {M : ℝ} (hM : 0 ≤ M) (hgB : ∀ x, ‖g₀ x‖ ≤ M)
    (hgEq : g =ᵐ[volume] g₀) {χ : ℝ} (hχ : 0 < χ) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    let U := boundedColdAttractiveSpectrum A a T hf hfc hf₀ hfC
    let V := boundedColdAttractiveSpectrum B a T hf hfc hf₀ hfC
    let E (i : U.Index) := U.energy i - C * A.particles
    let F (j : V.Index) := V.energy j - C * B.particles
    letI : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
    letI : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
    let D := boundedColdSmearedAnnihilationProduct b m 1 (fun _ ↦ g)
    let r := s / T.val⁻¹
    χ ^ r * ((m + 1 : ℕ) * (∫ q : LabelledEndpoints B,
      (symmetrizedAttractiveKernel B (.bounded a) (T.val⁻¹ - s) f q : ℂ) *
        coldBoundedAttractiveSingletonSmearedTest b m a s f g₀ q ∂EndpointVolume B).re) ≤
      (1 - r) * (∑' j, boltzmannWeight F T j * ‖D (V.basis j)‖ ^ 2) +
        r * (χ * ∑' i, boltzmannWeight E T i * ‖D.adjoint (U.basis i)‖ ^ 2) := by
  intro A B U V E F D r
  let _ : Countable V.Index := countable_boundedColdAttractiveSpectrum B a T hf hfc hf₀ hfC
  have hPos (X : Box) (f : Torus X.side → ℝ) (hf : Measurable f)
      (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) :
      0 < (canonicalStaticFieldLoopMeasure X (.bounded a) T f 1 univ).toReal := by
    have h := staticProbeAttractiveLoopMass_pos_lt_top X (.bounded a) T (boundedPartitionFunction_pos X a T) hf hf₀ hfC
    exact ENNReal.toReal_pos h.1.ne' h.2.ne
  have hE := hasSum_boundedColdAttractiveSpectrum A a T hf hfc hf₀ hfC
  have hF := hasSum_boundedColdAttractiveSpectrum B a T hf hfc hf₀ hfC
  have hEpos : 0 < partitionFunction E T := by
    change HasSum (boltzmannWeight E T) _ at hE
    rw [partitionFunction, hE.tsum_eq]
    exact hPos A f hf hf₀ hfC
  have hFpos : 0 < partitionFunction F T := by
    change HasSum (boltzmannWeight F T) _ at hF
    rw [partitionFunction, hF.tsum_eq]
    exact hPos B f hf hf₀ hfC
  have hW : Summable (fun j ↦ Real.exp (-(T.val⁻¹ - s) * F j)) := by
    have h := summable_staticProbeBoundedAttractiveHeatWeight_dyadicMultiple B a T
      (boundedPartitionFunction_pos B a T) hf hf₀ hfC (half_pos (inv_pos.mpr T.property))
      V.basis V.energy V.heat_eigen p k
    change Summable (fun j ↦ Real.exp (-(((k : ℝ) + 1) * (T.val⁻¹ / 2 * (1 / 2 : ℝ) ^ p)) * F j)) at h
    rwa [← hTimeB] at h
  exact boundedColdAttractiveSingletonTrace_le_shifted_affine b m a T hs hShort hf hf₀ hfC
    g g₀ hg hM hgB hgEq U.basis V.basis E F
    (boundedColdAttractiveSpectrum_dyadic_apply A a T hf hfc hf₀ hfC p n hs hTimeA)
    (boundedColdAttractiveSpectrum_dyadic_apply B a T hf hfc hf₀ hfC p k (sub_pos.mpr hShort) hTimeB)
    hE.summable hF.summable hEpos hFpos hW hχ

end
end BoseEinstein
