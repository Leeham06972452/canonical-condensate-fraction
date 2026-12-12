import BoseEinstein.SparseFieldColdPhysicalAffine
import BoseEinstein.CanonicalColdShiftedSpectralInterpolation

/-! Interpolate physical bath and full traces after shifting the bath by the chemical potential. -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

open private summable_coldDiagonalTraceTerm from BoseEinstein.CanonicalMarkedColdSpectralInterpolation
open private coldDyadicWindow_complement from BoseEinstein.SparseFieldColdPhysicalAffine
open private natMultiple_pos from BoseEinstein.SparseFieldColdTiltedSpectral
open private dyadicTime_pos from BoseEinstein.StaticProbeHardSphereEigen

noncomputable section

set_option maxHeartbeats 4200000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The physical mixed bridge is bounded by the two Gibbs endpoint moments with the exact
time weights. The creation term uses the hard-sphere compressed adjoint. -/
theorem integral_coldAttractiveSingletonSmearedTest_normalized_le_shifted_affine (b : Box) (m : ℕ)
    (a : {a : ℝ // 0 < a}) (T : Temperature) {s : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (g : Lp ℂ 2 (volume : Measure (Torus b.side))) (g₀ : Torus b.side → ℂ)
    (hg : Measurable g₀) {M : ℝ} (hM : 0 ≤ M) (hgB : ∀ x, ‖g₀ x‖ ≤ M) (hgEq : g =ᵐ[volume] g₀)
    {I J : Type} [Countable J]
    (U : HilbertBasis I ℂ (HardSphereL2 (b.withParticles m) a.val))
    (V : HilbertBasis J ℂ (HardSphereL2 (b.withParticles (m + 1)) a.val))
    (E : I → ℝ) (F : J → ℝ)
    (hU : ∀ i, staticProbeAttractiveHeat (b.withParticles m) a hf hfC hs (U i) = (Real.exp (-s * E i) : ℂ) • U i)
    (hV : ∀ j, staticProbeAttractiveHeat (b.withParticles (m + 1)) a hf hfC (sub_pos.mpr hShort) (V j) =
      (Real.exp (-(T.val⁻¹ - s) * F j) : ℂ) • V j)
    (hE : Summable (boltzmannWeight E T)) (hF : Summable (boltzmannWeight F T))
    (hEpos : 0 < partitionFunction E T) (hFpos : 0 < partitionFunction F T)
    (hW : Summable (fun j ↦ Real.exp (-(T.val⁻¹ - s) * F j))) {χ : ℝ} (hχ : 0 < χ) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    letI := completeSpace_hardSphereSector A a.val
    letI := completeSpace_hardSphereSector B a.val
    let D : HardSphereL2 B a.val →L[ℂ] HardSphereL2 A a.val :=
      hardSphereBathAnnihilation b m (Fin.last m) a.val g MeasurableSet.univ
    let D' := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HardSphereL2 B a.val) (F := HardSphereL2 A a.val) D
    let r := s / T.val⁻¹
    let Z := partitionFunction F T
    χ ^ r * (((m + 1 : ℕ) : ℝ) * (∫ p : LabelledEndpoints B,
      (symmetrizedAttractiveKernel B (.hardSphere a) (T.val⁻¹ - s) f p : ℂ) *
        coldAttractiveSingletonSmearedTest b m a s f g₀ p ∂EndpointVolume B).re / Z) ≤
      (1 - r) * ((∑' j, boltzmannWeight F T j * ‖D (V j)‖ ^ 2) / Z) +
      r * (χ * ((∑' i, boltzmannWeight E T i * ‖D' (U i)‖ ^ 2) / Z)) := by
  intro A B D D' r Z
  have : CompleteSpace (HardSphereL2 A a.val) := completeSpace_hardSphereSector A a.val
  have : CompleteSpace (HardSphereL2 B a.val) := completeSpace_hardSphereSector B a.val
  let x := boltzmannWeight E T
  let y := boltzmannWeight F T
  have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hr : 0 ≤ r := div_nonneg hs.le hβ.le
  have hr' : r ≤ 1 := (div_le_one₀ hβ).mpr hShort.le
  have hEq := descFactorial_mul_integral_coldAttractiveSingletonSmearedTest_eq_trace b m a T hs hShort
    hf hf₀ hfC g g₀ hg hM hgB hgEq U V E F hU hV hE hF hEpos hFpos hW
  dsimp only at hEq
  simp_rw [bufferedSpectralEntry_self_eq_ofReal] at hEq
  have hx (i : I) : 0 ≤ x i := (boltzmannWeight_pos E T i).le
  have hy (j : J) : 0 ≤ y j := (boltzmannWeight_pos F T j).le
  have hSum := tsum_coldDiagonalTraceTerm_le_shifted_affine U V x y hx hy hE hF hEpos hFpos hχ D hr hr'
  have hSumm := summable_coldDiagonalTraceTerm U V x y hx hy hE hF hEpos hFpos D hr hr'
  let trace := coldDiagonalTraceTerm U V x y D r
  change _ = ∑' p, ((trace p : ℝ) : ℂ) at hEq
  rw [show (∑' p, ((trace p : ℝ) : ℂ)) = ((∑' p, trace p : ℝ) : ℂ)
      from (Complex.ofRealCLM.map_tsum hSumm).symm] at hEq
  have hRe := congrArg Complex.re hEq
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.ofReal_re] at hRe
  let normal : ℝ := ∑' j, y j * ‖D (V j)‖ ^ 2
  let anti : ℝ := ∑' i, x i * ‖D' (U i)‖ ^ 2
  have hTrace : χ ^ r * (∑' p, trace p) ≤ (1 - r) * normal + r * (χ * anti) := hSum
  change _ ≤ (1 - r) * (normal / Z) + r * (χ * (anti / Z))
  calc
    _ = χ ^ r * (∑' p, trace p) / Z := by rw [hRe, mul_div_assoc]
    _ ≤ ((1 - r) * normal + r * (χ * anti)) / Z := div_le_div_of_nonneg_right hTrace hFpos.le
    _ = _ := by rw [add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc]

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 250000 in
/-- Normalized actual mixed bridge at the dyadic cut. Both endpoint traces use the same
thermal normalization, so the bath term retains its physical sector partition ratio. -/
theorem canonicalHardSphereAttractiveSingletonBridge_le_shifted_affine (b : Box) (m : ℕ)
    (a : {a : ℝ // 0 < a}) (T : Temperature) (p : ℕ)
    (hZA : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    (hZB : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (g : Lp ℂ 2 (volume : Measure (Torus b.side))) (g₀ : Torus b.side → ℂ)
    (hg : Measurable g₀) {M : ℝ} (hM : 0 ≤ M) (hgB : ∀ x, ‖g₀ x‖ ≤ M) (hgEq : g =ᵐ[volume] g₀) {χ : ℝ} (hχ : 0 < χ) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    letI := completeSpace_hardSphereSector A a.val
    letI := completeSpace_hardSphereSector B a.val
    let SA := staticProbeAttractiveThermalBasis A a T hf hfc hf₀ hfC
    let SB := staticProbeAttractiveThermalBasis B a T hf hfc hf₀ hfC
    let x := boltzmannWeight (fun i ↦ SA.energy i - C * A.particles) T
    let y := boltzmannWeight (fun j ↦ SB.energy j - C * B.particles) T
    let D : HardSphereL2 B a.val →L[ℂ] HardSphereL2 A a.val :=
      hardSphereBathAnnihilation b m (Fin.last m) a.val g MeasurableSet.univ
    let D' := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HardSphereL2 B a.val) (F := HardSphereL2 A a.val) D
    let s := coldDyadicWindow T p
    let r := s / T.val⁻¹
    let Z := (canonicalStaticFieldLoopMeasure B (.hardSphere a) T f 1 univ).toReal
    χ ^ r * (((m + 1 : ℕ) : ℝ) * (∫ q : LabelledEndpoints B,
      (symmetrizedAttractiveKernel B (.hardSphere a) (T.val⁻¹ - s) f q : ℂ) *
        coldAttractiveSingletonSmearedTest b m a s f g₀ q ∂EndpointVolume B).re / Z) ≤
      (1 - r) * ((∑' j, y j * ‖D (SB.basis j)‖ ^ 2) / Z) +
      r * (χ * ((∑' i, x i * ‖D' (SA.basis i)‖ ^ 2) / Z)) := by
  intro A B SA SB x y D D' s r Z
  have hSA : HasSum x (canonicalStaticFieldLoopMeasure A (.hardSphere a) T f 1 univ).toReal :=
    hasSum_staticProbeAttractiveBoltzmannWeight A a T hZA hf hfc hf₀ hfC
  have hSB : HasSum y Z := hasSum_staticProbeAttractiveBoltzmannWeight B a T hZB hf hfc hf₀ hfC
  have hPA : 0 < partitionFunction (fun i ↦ SA.energy i - C * A.particles) T := by
    rw [partitionFunction, hSA.tsum_eq]
    have h := staticProbeAttractiveLoopMass_pos_lt_top A (.hardSphere a) T hZA hf hf₀ hfC
    exact ENNReal.toReal_pos h.1.ne' h.2.ne
  have hPB : 0 < partitionFunction (fun j ↦ SB.energy j - C * B.particles) T := by
    rw [partitionFunction, hSB.tsum_eq]
    have h := staticProbeAttractiveLoopMass_pos_lt_top B (.hardSphere a) T hZB hf hf₀ hfC
    exact ENNReal.toReal_pos h.1.ne' h.2.ne
  have hUniv : Function.support y = univ :=
    Set.eq_univ_of_forall (fun j ↦ (boltzmannWeight_pos _ T j).ne')
  let _ : Countable SB.Index := Set.countable_univ_iff.mp (hUniv ▸ hSB.summable.countable_support)
  let n := (2 : ℕ) ^ (p + 1) - 2
  have hShort := coldDyadicWindow_lt_period T p
  have hs := coldDyadicWindow_pos T p
  have hRef : 0 < T.val⁻¹ / 2 := half_pos (inv_pos.mpr T.property)
  have hMul : ((n : ℝ) + 1) * s = T.val⁻¹ - s := coldDyadicWindow_complement T p
  have hHeatA (i : SA.Index) : staticProbeAttractiveHeat A a hf hfC hs (SA.basis i) =
      (Real.exp (-s * (SA.energy i - C * A.particles)) : ℂ) • SA.basis i := by
    have h := staticProbeAttractiveHeat_dyadicMultiple_apply_of_complement A a hf hf₀ hfC hRef
      (SA.basis i) (SA.heat_eigen i) p 0
    let H (τ : {u : ℝ // 0 < u}) := staticProbeAttractiveHeat A a hf hfC τ.property
    change H ⟨_, natMultiple_pos (dyadicTime_pos hRef p) 0⟩ (SA.basis i) = _ at h
    have hTime : ((0 : ℕ) : ℝ) + 1 = 1 := by simp
    have hTime' : (⟨_, natMultiple_pos (dyadicTime_pos hRef p) 0⟩ : {u : ℝ // 0 < u}) = ⟨s, hs⟩ :=
      Subtype.ext (by change (((0 : ℕ) : ℝ) + 1) * s = s; rw [hTime, one_mul])
    rw [hTime'] at h
    simpa only [s, coldDyadicWindow, hTime, one_mul, H] using h
  have hHeatB (j : SB.Index) : staticProbeAttractiveHeat B a hf hfC (sub_pos.mpr hShort) (SB.basis j) =
      (Real.exp (-(T.val⁻¹ - s) * (SB.energy j - C * B.particles)) : ℂ) • SB.basis j := by
    have h := staticProbeAttractiveHeat_dyadicMultiple_apply_of_complement B a hf hf₀ hfC hRef
      (SB.basis j) (SB.heat_eigen j) p n
    let H (τ : {u : ℝ // 0 < u}) := staticProbeAttractiveHeat B a hf hfC τ.property
    change H ⟨_, natMultiple_pos (dyadicTime_pos hRef p) n⟩ (SB.basis j) = _ at h
    have hTime : (⟨_, natMultiple_pos (dyadicTime_pos hRef p) n⟩ : {u : ℝ // 0 < u}) =
        ⟨T.val⁻¹ - s, sub_pos.mpr hShort⟩ := Subtype.ext hMul
    rw [hTime] at h
    change _ = (Real.exp (-(((n : ℝ) + 1) * s) * (SB.energy j - C * B.particles)) : ℂ) • SB.basis j at h
    rwa [hMul] at h
  have hW := summable_staticProbeAttractiveHeatWeight_dyadicMultiple B a T hZB hf hf₀ hfC hRef
    SB.basis SB.energy SB.heat_eigen p n
  change Summable (fun j ↦ Real.exp (-(((n : ℝ) + 1) * s) * (SB.energy j - C * B.particles))) at hW
  rw [hMul] at hW
  have h := integral_coldAttractiveSingletonSmearedTest_normalized_le_shifted_affine b m a T hs hShort hf hf₀ hfC
    g g₀ hg hM hgB hgEq SA.basis SB.basis _ _ hHeatA hHeatB hSA.summable hSB.summable hPA hPB hW hχ
  dsimp only at h
  have hPartition : partitionFunction (fun j ↦ SB.energy j - C * B.particles) T = Z := hSB.tsum_eq
  rwa [hPartition] at h


end
end BoseEinstein
