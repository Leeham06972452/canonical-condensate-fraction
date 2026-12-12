import BoseEinstein.SparseFieldColdDyadicSpectrum
import BoseEinstein.SparseFieldColdSingletonTrace

/-! Physical normal and anti-normal endpoint interpolation at the cold dyadic cut. -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

open private natMultiple_pos from BoseEinstein.SparseFieldColdTiltedSpectral
open private dyadicTime_pos from BoseEinstein.StaticProbeHardSphereEigen

noncomputable section

/-- Use the repulsive-complement thermal basis with its attractive-sector energies restored. -/
def staticProbeAttractiveThermalBasis (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) :=
  let w (x : Torus b.side) := C - f x
  let hw : Measurable w := measurable_const.sub hf
  let hw₀ : ∀ x, 0 ≤ w x := fun x ↦ sub_nonneg.mpr (hfC x)
  let hwC : ∀ x, |w x| ≤ C := fun x ↦ (abs_of_nonneg (hw₀ x)).trans_le (sub_le_self _ (hf₀ x))
  let hwc : ∀ᵐ x ∂volume, ContinuousAt w x := hfc.mono (fun _ hx ↦ continuousAt_const.sub hx)
  staticProbeSpectralResolution b a hw hwc hw₀ hwC (half_pos (inv_pos.mpr T.property))

/-- The length of the whole two-sided window when its half-length is chosen on the dyadic grid. -/
def coldDyadicWindow (T : Temperature) (p : ℕ) : ℝ := (T.val⁻¹ / 2) * (1 / 2 : ℝ) ^ p

theorem coldDyadicWindow_pos (T : Temperature) (p : ℕ) : 0 < coldDyadicWindow T p :=
  dyadicTime_pos (half_pos (inv_pos.mpr T.property)) p

private theorem coldDyadicWindow_mul_count (T : Temperature) (p : ℕ) :
    (((2 ^ (p + 1) : ℕ) : ℝ)) * coldDyadicWindow T p = T.val⁻¹ := by
  push_cast
  rw [pow_succ]
  have hPow : (2 : ℝ) ^ p * (1 / 2 : ℝ) ^ p = 1 := by rw [← mul_pow]; norm_num
  unfold coldDyadicWindow
  calc
    _ = T.val⁻¹ * ((2 : ℝ) ^ p * (1 / 2 : ℝ) ^ p) := by ring
    _ = _ := by rw [hPow, mul_one]

private theorem le_two_pow_succ (p : ℕ) : 2 ≤ (2 : ℕ) ^ (p + 1) := by
  rw [pow_succ]
  have h : 1 ≤ (2 : ℕ) ^ p := by have := pow_pos (by decide : (0 : ℕ) < 2) p; omega
  omega

theorem coldDyadicWindow_lt_period (T : Temperature) (p : ℕ) : coldDyadicWindow T p < T.val⁻¹ := by
  have hp : (2 : ℝ) ≤ (((2 ^ (p + 1) : ℕ) : ℝ)) := by exact_mod_cast le_two_pow_succ p
  have h := mul_le_mul_of_nonneg_right hp (coldDyadicWindow_pos T p).le
  rw [coldDyadicWindow_mul_count] at h
  linarith only [h, coldDyadicWindow_pos T p]

private theorem coldDyadicWindow_complement (T : Temperature) (p : ℕ) :
    ((((2 ^ (p + 1) - 2 : ℕ) : ℝ)) + 1) * coldDyadicWindow T p = T.val⁻¹ - coldDyadicWindow T p := by
  rw [Nat.cast_sub (le_two_pow_succ p)]
  push_cast
  have h := coldDyadicWindow_mul_count T p
  push_cast at h
  linarith only [h]

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 250000 in
/-- Normalized actual mixed bridge at the dyadic cut. Both endpoint traces use the same
thermal normalization, so the bath term retains its physical sector partition ratio. -/
theorem canonicalHardSphereAttractiveSingletonBridge_le_affine (b : Box) (m : ℕ)
    (a : {a : ℝ // 0 < a}) (T : Temperature) (p : ℕ)
    (hZA : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    (hZB : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (g : Lp ℂ 2 (volume : Measure (Torus b.side))) (g₀ : Torus b.side → ℂ)
    (hg : Measurable g₀) {M : ℝ} (hM : 0 ≤ M) (hgB : ∀ x, ‖g₀ x‖ ≤ M) (hgEq : g =ᵐ[volume] g₀) :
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
    ((m + 1 : ℕ) : ℝ) * (∫ q : LabelledEndpoints B,
      (symmetrizedAttractiveKernel B (.hardSphere a) (T.val⁻¹ - s) f q : ℂ) *
        coldAttractiveSingletonSmearedTest b m a s f g₀ q ∂EndpointVolume B).re / Z ≤
      (1 - r) * ((∑' j, y j * ‖D (SB.basis j)‖ ^ 2) / Z) +
      r * ((∑' i, x i * ‖D' (SA.basis i)‖ ^ 2) / Z) := by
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
  have h := integral_coldAttractiveSingletonSmearedTest_normalized_le_affine b m a T hs hShort hf hf₀ hfC
    g g₀ hg hM hgB hgEq SA.basis SB.basis _ _ hHeatA hHeatB hSA.summable hSB.summable hPA hPB hW
  dsimp only at h
  have hPartition : partitionFunction (fun j ↦ SB.energy j - C * B.particles) T = Z := hSB.tsum_eq
  rwa [hPartition] at h

end
end BoseEinstein
