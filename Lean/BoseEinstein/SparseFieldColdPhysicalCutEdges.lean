import BoseEinstein.SparseFieldColdEndpointMoments
import BoseEinstein.SparseFieldColdEndpointDiagonal
import BoseEinstein.SparseFieldColdPhysicalShiftedAffine

/-! The cold affine bridge estimate with its endpoint terms on the physical one-body cuts. -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

open private ofReal_tsum_div_le from BoseEinstein.CanonicalColdSingletonAntiHeat
open private ofReal_weighted_add_le from BoseEinstein.CanonicalColdSingletonAffineHeat

noncomputable section

set_option maxHeartbeats 6500000 in
set_option synthInstance.maxHeartbeats 280000 in
/-- The two endpoint traces are the physical cut tests and the one-particle return mass.
The unnormalized bath term keeps its actual particle-sector mass. -/
theorem canonicalHardSphereAttractiveSingletonBridge_le_cutEdges (b : Box) (m : ℕ)
    (a : {a : ℝ // 0 < a}) (T : Temperature) (p : ℕ)
    (hZA : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    (hZB : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (u : Lp ℂ 2 (volume : Measure (Torus b.side))) {g : Torus b.side → ℝ}
    (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x) {M : ℝ} (hM : 0 ≤ M) (hgB : ∀ x, g x ≤ M)
    (hgEq : u =ᵐ[volume] fun x ↦ (g x : ℂ)) {χ : ℝ} (hχ : 0 < χ) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    let s := coldDyadicWindow T p
    let r := s / T.val⁻¹
    let μ₀ := canonicalStaticFieldLoopMeasure A (.hardSphere a) T f 1
    let μ₁ := canonicalStaticFieldLoopMeasure B (.hardSphere a) T f 1
    let Z₀ := μ₀ univ
    let Z₁ := μ₁ univ
    let c := ∫⁻ x, ENNReal.ofReal (g x)
    let d := ∫⁻ x, ENNReal.ofReal (g x ^ 2)
    let Cut₀ := ∫⁻ q, ENNReal.ofReal (cutFieldSum A g q.2.1.1) ∂μ₀
    let Cut₁ := ∫⁻ q, ENNReal.ofReal (cutFieldSum B g q.2.1.1) ∂μ₁
    ENNReal.ofReal (χ ^ r) * ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * (∫ q : LabelledEndpoints B,
      (symmetrizedAttractiveKernel B (.hardSphere a) (T.val⁻¹ - s) f q : ℂ) *
        coldAttractiveSingletonSmearedTest b m a s f (fun x ↦ (g x : ℂ)) q ∂EndpointVolume B).re / Z₁.toReal) ≤
      ENNReal.ofReal (1 - r) * (Z₁⁻¹ * (c * Cut₁)) +
        ENNReal.ofReal r * (ENNReal.ofReal χ * (Z₁⁻¹ * (d * Z₀ + c * Cut₀))) := by
  intro A B s r μ₀ μ₁ Z₀ Z₁ c d Cut₀ Cut₁
  have : CompleteSpace (HardSphereL2 A a.val) := completeSpace_hardSphereSector A a.val
  have : CompleteSpace (HardSphereL2 B a.val) := completeSpace_hardSphereSector B a.val
  let SA := staticProbeAttractiveThermalBasis A a T hf hfc hf₀ hfC
  let SB := staticProbeAttractiveThermalBasis B a T hf hfc hf₀ hfC
  let x := boltzmannWeight (fun i ↦ SA.energy i - C * A.particles) T
  let y := boltzmannWeight (fun j ↦ SB.energy j - C * B.particles) T
  let D : HardSphereL2 B a.val →L[ℂ] HardSphereL2 A a.val :=
    hardSphereBathAnnihilation b m (Fin.last m) a.val u MeasurableSet.univ
  let D' := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HardSphereL2 B a.val) (F := HardSphereL2 A a.val) D
  let N (j : SB.Index) := ‖D (SB.basis j)‖ ^ 2
  let P (i : SA.Index) := ‖D' (SA.basis i)‖ ^ 2
  let C₀ (i : SA.Index) := ∫⁻ X : Configuration A,
    ENNReal.ofReal (cutFieldSum A g X) * ENNReal.ofReal (‖(SA.basis i).val.val X‖ ^ 2)
  let C₁ (j : SB.Index) := ∫⁻ X : Configuration B,
    ENNReal.ofReal (cutFieldSum B g X) * ENNReal.ofReal (‖(SB.basis j).val.val X‖ ^ 2)
  have hNx (i : SA.Index) : 0 ≤ x i := (boltzmannWeight_pos _ _ _).le
  have hNy (j : SB.Index) : 0 ≤ y j := (boltzmannWeight_pos _ _ _).le
  have h₀ := staticProbeAttractiveLoopMass_pos_lt_top A (.hardSphere a) T hZA hf hf₀ hfC
  have h₁ := staticProbeAttractiveLoopMass_pos_lt_top B (.hardSphere a) T hZB hf hf₀ hfC
  change 0 < Z₀ ∧ Z₀ < ∞ at h₀
  change 0 < Z₁ ∧ Z₁ < ∞ at h₁
  have hZ₁ : 0 < Z₁.toReal := ENNReal.toReal_pos h₁.1.ne' h₁.2.ne
  have hSA : HasSum x Z₀.toReal := hasSum_staticProbeAttractiveBoltzmannWeight A a T hZA hf hfc hf₀ hfC
  have hZ₀ : (∑' i, ENNReal.ofReal (x i)) = Z₀ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hNx hSA.summable, hSA.tsum_eq, ENNReal.ofReal_toReal h₀.2.ne]
  have hCut₀ : Cut₀ = ∑' i, ENNReal.ofReal (x i) * C₀ i :=
    lintegral_staticProbeAttractiveCutField_eq_trace A a T hf hfc hf₀ hfC hg hg₀ hgB
  have hCut₁ : Cut₁ = ∑' j, ENNReal.ofReal (y j) * C₁ j :=
    lintegral_staticProbeAttractiveCutField_eq_trace B a T hf hfc hf₀ hfC hg hg₀ hgB
  have hNormal (j : SB.Index) : ENNReal.ofReal (N j) ≤ c * C₁ j :=
    hardSphereBathAnnihilation_norm_sq_le_cutField b m a u hg hg₀ hgEq (SB.basis j)
  have hAnti (i : SA.Index) : ENNReal.ofReal (P i) ≤ d + c * C₀ i := by
    let t := T.val⁻¹ / 2
    have ht : 0 < t := half_pos (inv_pos.mpr T.property)
    have hEigen : staticProbeAttractiveHeat A a hf hfC ht (SA.basis i) =
        (Real.exp (-t * (SA.energy i - C * A.particles)) : ℂ) • SA.basis i := by
      unfold staticProbeAttractiveHeat
      rw [smul_apply, SA.heat_eigen i, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      apply congrArg Real.exp
      change t * C * A.particles + -t * SA.energy i = -t * (SA.energy i - C * A.particles)
      ring
    obtain ⟨_, _, hG, hGB, hGEq⟩ := exists_bounded_staticProbeAttractiveEigenvector_representative A a hf hf₀ hfC ht
      (SA.basis i) hEigen
    have hAdj := hardSphereBathAnnihilation_adjoint_norm_sq_le_ring_add_cutField b m a u hg hg₀ hM hgB hgEq
      (SA.basis i) hG hGB hGEq
    change ENNReal.ofReal (P i) ≤ d * ENNReal.ofReal (‖SA.basis i‖ ^ 2) + c * C₀ i at hAdj
    simpa only [SA.basis.orthonormal.norm_eq_one, one_pow, ENNReal.ofReal_one, mul_one] using hAdj
  have hNorm : ENNReal.ofReal ((∑' j, y j * N j) / Z₁.toReal) ≤ Z₁⁻¹ * (c * Cut₁) := by
    refine (ofReal_tsum_div_le hZ₁ hNy (fun j ↦ sq_nonneg ‖D (SB.basis j)‖)).trans ?_
    rw [ENNReal.ofReal_toReal h₁.2.ne]
    gcongr
    calc
      _ ≤ ∑' j, ENNReal.ofReal (y j) * (c * C₁ j) :=
        ENNReal.tsum_le_tsum fun j ↦ mul_le_mul' le_rfl (hNormal j)
      _ = ∑' j, c * (ENNReal.ofReal (y j) * C₁ j) := tsum_congr fun j ↦ mul_left_comm _ _ _
      _ = c * Cut₁ := by rw [ENNReal.tsum_mul_left, ← hCut₁]
  have hAntiNorm : ENNReal.ofReal ((∑' i, x i * P i) / Z₁.toReal) ≤ Z₁⁻¹ * (d * Z₀ + c * Cut₀) := by
    refine (ofReal_tsum_div_le hZ₁ hNx (fun i ↦ sq_nonneg ‖D' (SA.basis i)‖)).trans ?_
    rw [ENNReal.ofReal_toReal h₁.2.ne]
    gcongr
    calc
      _ ≤ ∑' i, ENNReal.ofReal (x i) * (d + c * C₀ i) :=
        ENNReal.tsum_le_tsum fun i ↦ mul_le_mul' le_rfl (hAnti i)
      _ = d * Z₀ + c * Cut₀ := by
        simp_rw [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, hZ₀, mul_comm Z₀ d]
        congr 1
        calc
          _ = ∑' i, c * (ENNReal.ofReal (x i) * C₀ i) := tsum_congr fun i ↦ mul_left_comm _ _ _
          _ = c * Cut₀ := by rw [ENNReal.tsum_mul_left, ← hCut₀]
  have hg' : Measurable (fun x ↦ (g x : ℂ)) := Complex.continuous_ofReal.measurable.comp hg
  have hgB' (x : Torus b.side) : ‖(g x : ℂ)‖ ≤ M := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hg₀ x)]
    exact hgB x
  have hAffine := canonicalHardSphereAttractiveSingletonBridge_le_shifted_affine b m a T p hZA hZB hf hfc hf₀ hfC
    u (fun x ↦ (g x : ℂ)) hg' hM hgB' hgEq hχ
  have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hr : 0 ≤ r := div_nonneg (coldDyadicWindow_pos T p).le hβ.le
  have hr' : r ≤ 1 := (div_le_one₀ hβ).mpr (coldDyadicWindow_lt_period T p).le
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hχ.le r)]
  refine (ENNReal.ofReal_le_ofReal hAffine).trans ?_
  apply ofReal_weighted_add_le hr hr' hNorm
  rw [ENNReal.ofReal_mul hχ.le]
  exact mul_le_mul' le_rfl hAntiNorm

end
end BoseEinstein
