import BoseEinstein.SparseFieldTimeCut
import BoseEinstein.BoundedKernelTrace
import BoseEinstein.HardSphereRealMultiplication

/-!
# The canonical cut insertion in the physical heat trace

The cut kernel is the heat operator followed by real multiplication by
the square root of the insertion. Parseval identifies the path moment
with the squared norms of these tilted half-period heat outputs.
-/

namespace BoseEinstein

open MeasureTheory Filter
open OAI.HardSphere
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section

set_option maxHeartbeats 850000 in
/-- The cut expectation of `w ^ 2` is the squared norm trace of the
half-period heat operator with multiplication by `w` on its output. -/
theorem canonicalCutLaw_multiplierSq_eq_occupationTrace (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) (w : Configuration b → ℝ) (hw : Measurable w)
    (hw₀ : ∀ X, 0 ≤ w X) {C : ℝ} (hC : ∀ X, w X ≤ C)
    (hwLp : MemLp (fun X ↦ (w X : ℂ)) ∞ volume) :
    let t := T.val⁻¹ / 2
    let ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
    let M := boundedRealMultiplication w hwLp
    ENNReal.ofReal (interactionPartitionFunction b v T) *
        (∫⁻ X, ENNReal.ofReal (w X ^ 2) ∂canonicalCutLaw b v T) =
      ∑' n : Occupation b.particles,
        ENNReal.ofReal (‖M (labelledHeat b v t ht ((occupationBasis b) n).val)‖ ^ 2) := by
  intro t ht M
  obtain ⟨G, _, hG⟩ := interactionKernel_bounded b v ht
  let Q (p : LabelledEndpoints b) := w p.1 * interactionKernel b v t p
  let K (p : LabelledEndpoints b) := ENNReal.ofReal (Q p)
  let A := M.comp (labelledHeat b v t ht)
  have hQ₀ (p : LabelledEndpoints b) : 0 ≤ Q p :=
    mul_nonneg (hw₀ p.1) (interactionKernel_nonneg b v t p)
  have hK : Measurable K :=
    ((hw.comp measurable_fst).mul (measurable_interactionKernel b v t)).ennreal_ofReal
  have hB (p : LabelledEndpoints b) : K p ≤ ENNReal.ofReal (C * G) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul (hC p.1) (hG p)
      (interactionKernel_nonneg b v t p) ((hw₀ p.1).trans (hC p.1)))
  have hFin : ENNReal.ofReal (C * G) ≠ ∞ := ENNReal.ofReal_ne_top
  have hRow (X : Configuration b) : boundedEndpointKernelRow b hK hFin hB X =
      (w X : ℂ) • heatKernelRow b v ht X := by
    apply Lp.ext
    filter_upwards [boundedEndpointKernelRow_ae b hK hFin hB X, heatKernelRow_ae b v ht X,
      Lp.coeFn_smul (w X : ℂ) (heatKernelRow b v ht X)] with Y hL hH hS
    rw [hL, hS, Pi.smul_apply, smul_eq_mul, hH]
    change ((ENNReal.ofReal (w X * interactionKernel b v t (X, Y))).toReal : ℂ) = _
    have hn : 0 ≤ w X * interactionKernel b v t (X, Y) := hQ₀ (X, Y)
    rw [ENNReal.toReal_ofReal hn, Complex.ofReal_mul]
  have hA (n : Occupation b.particles) : A ((occupationBasis b) n).val =ᵐ[volume]
      fun X ↦ ⟪boundedEndpointKernelRow b hK hFin hB X, ((occupationBasis b) n).val⟫_ℂ := by
    let f := ((occupationBasis b) n).val
    filter_upwards [boundedRealMultiplication_ae w hwLp (labelledHeat b v t ht f),
      labelledHeat_ae_inner_heatKernelRow b v ht f] with X hM hH
    change M (labelledHeat b v t ht f) X = (w X : ℂ) * labelledHeat b v t ht f X at hM
    change M (labelledHeat b v t ht f) X = _
    rw [hM, hH, hRow X, inner_smul_left, Complex.conj_ofReal]
  let F (X : Configuration b) := ENNReal.ofReal (w X ^ 2)
  have hF : Measurable F := (hw.pow_const 2).ennreal_ofReal
  change _ = ∑' n : Occupation b.particles, ENNReal.ofReal (‖A ((occupationBasis b) n).val‖ ^ 2)
  rw [canonicalCutLaw_lintegral_mul_partition b v T hZ F hF,
    lintegral_permutationLoopMeasure_cut b v ht F hF,
    occupationTrace_eq_boundedEndpointKernel b hK hFin hB A hA]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  apply lintegral_congr
  intro p
  change ENNReal.ofReal (w p.1 ^ 2) * ENNReal.ofReal (permutationLoopPair b v t σ p) =
    ENNReal.ofReal (Q p) * ENNReal.ofReal (Q (p.1, relabelConfiguration b σ p.2))
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (hQ₀ p)]
  congr 1
  unfold permutationLoopPair Q
  ring

/-- The exponential cut insertion in the occupation-basis heat trace. -/
theorem canonicalCutLaw_expFieldSum_eq_occupationTrace (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) (ψ : Torus b.side → ℝ) (hψ : Measurable ψ)
    {C : ℝ} (hC : ∀ x, ψ x ≤ C) {s : ℝ} (hs : 0 ≤ s) :
    let t := T.val⁻¹ / 2
    let ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
    let M := boundedRealMultiplication (cutFieldMultiplier b ψ s) (cutFieldMultiplier_memLp b hψ hC hs)
    ENNReal.ofReal (interactionPartitionFunction b v T) *
        (∫⁻ X, ENNReal.ofReal (Real.exp (s * cutFieldSum b ψ X)) ∂canonicalCutLaw b v T) =
      ∑' n : Occupation b.particles,
        ENNReal.ofReal (‖M (labelledHeat b v t ht ((occupationBasis b) n).val)‖ ^ 2) := by
  intro t ht M
  simp_rw [← cutFieldMultiplier_sq b ψ s]
  exact canonicalCutLaw_multiplierSq_eq_occupationTrace b v T hZ (cutFieldMultiplier b ψ s)
    (measurable_cutFieldMultiplier b hψ s) (fun _ ↦ (Real.exp_pos _).le)
    (cutFieldMultiplier_le b hC hs) (cutFieldMultiplier_memLp b hψ hC hs)

private theorem adjointTrace_eq_supportedTrace {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : Box) (B : HilbertBasis ι ℂ H) (J : H →ₗᵢ[ℂ] BosonicL2 b)
    (L R : ConfigurationL2 b →L[ℂ] ConfigurationL2 b)
    (hAdj : ∀ x y, ⟪L x, y⟫_ℂ = ⟪x, R y⟫_ℂ)
    (hL : ∀ n : Occupation b.particles, ∃ x, (J x).val = L ((occupationBasis b) n).val)
    (hR : ∀ i, R (J (B i)).val ∈ bosonicSubmodule b) :
    (∑' n : Occupation b.particles, ENNReal.ofReal (‖L ((occupationBasis b) n).val‖ ^ 2)) =
      ∑' i, ENNReal.ofReal (‖R (J (B i)).val‖ ^ 2) := by
  let O := occupationBasis b
  let U (i : ι) (n : Occupation b.particles) :=
    ENNReal.ofReal (‖⟪L (O n).val, (J (B i)).val⟫_ℂ‖ ^ 2)
  have hRow (n : Occupation b.particles) : (∑' i, U i n) = ENNReal.ofReal (‖L (O n).val‖ ^ 2) := by
    obtain ⟨x, hx⟩ := hL n
    have hN : ‖L (O n).val‖ = ‖x‖ := by rw [← hx]; exact J.norm_map _
    have hPair (i : ι) : U i n = ENNReal.ofReal (‖⟪B i, x⟫_ℂ‖ ^ 2) := by
      unfold U
      rw [← hx]
      change ENNReal.ofReal (‖⟪J x, J (B i)⟫_ℂ‖ ^ 2) = _
      rw [J.inner_map_map, norm_inner_symm]
    simp_rw [hPair, tsum_ofReal_norm_sq_inner_basis, hN]
  have hCol (i : ι) : (∑' n, U i n) = ENNReal.ofReal (‖R (J (B i)).val‖ ^ 2) := by
    let x : BosonicL2 b := ⟨R (J (B i)).val, hR i⟩
    have hPair (n : Occupation b.particles) : U i n = ENNReal.ofReal (‖⟪O n, x⟫_ℂ‖ ^ 2) := by
      unfold U
      rw [hAdj]
      rfl
    simp_rw [hPair, tsum_ofReal_norm_sq_inner_basis]
    rfl
  calc
    _ = ∑' n, ∑' i, U i n := tsum_congr fun n ↦ (hRow n).symm
    _ = ∑' i, ∑' n, U i n := ENNReal.tsum_comm
    _ = _ := tsum_congr hCol

private theorem occupationTrace_cut_eq_weightedEigenTrace {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : Box) (T : Temperature) (B : HilbertBasis ι ℂ H) (J : H →ₗᵢ[ℂ] BosonicL2 b)
    (A M : ConfigurationL2 b →L[ℂ] ConfigurationL2 b) (hA : IsSelfAdjoint A) (hM : IsSelfAdjoint M)
    (E : ι → ℝ)
    (hRange : ∀ y : BosonicL2 b, ∃ x, (J x).val = A y.val)
    (hSym : ∀ y : BosonicL2 b, M y.val ∈ bosonicSubmodule b)
    (hEigen : ∀ i, A (J (B i)).val = (Real.exp (-(T.val⁻¹ / 2) * E i) : ℂ) • (J (B i)).val) :
    (∑' n : Occupation b.particles, ENNReal.ofReal (‖M (A ((occupationBasis b) n).val)‖ ^ 2)) =
      ∑' i, ENNReal.ofReal (boltzmannWeight E T i * ‖M (J (B i)).val‖ ^ 2) := by
  let L := A.comp M
  let R := M.comp A
  have hAdj (x y : ConfigurationL2 b) : ⟪L x, y⟫_ℂ = ⟪x, R y⟫_ℂ := by
    calc
      _ = ⟪M x, A y⟫_ℂ := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA (M x) y
      _ = _ := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hM x (A y)
  have hL (n : Occupation b.particles) : ∃ x, (J x).val = L ((occupationBasis b) n).val :=
    hRange ⟨_, hSym ((occupationBasis b) n)⟩
  have hR (y : BosonicL2 b) : R y.val ∈ bosonicSubmodule b := by
    obtain ⟨x, hx⟩ := hRange y
    change M (A y.val) ∈ bosonicSubmodule b
    rw [← hx]
    exact hSym (J x)
  let I : BosonicL2 b →ₗᵢ[ℂ] BosonicL2 b := ⟨LinearMap.id, fun _ ↦ rfl⟩
  have hLI (n : Occupation b.particles) : ∃ x, (I x).val = L ((occupationBasis b) n).val := by
    obtain ⟨x, hx⟩ := hL n
    exact ⟨J x, hx⟩
  calc
    _ = ∑' n, ENNReal.ofReal (‖L ((occupationBasis b) n).val‖ ^ 2) :=
      (adjointTrace_eq_supportedTrace b (occupationBasis b) I L R hAdj hLI
        (fun n ↦ hR ((occupationBasis b) n))).symm
    _ = ∑' i, ENNReal.ofReal (‖R (J (B i)).val‖ ^ 2) :=
      adjointTrace_eq_supportedTrace b B J L R hAdj hL (fun i ↦ hR (J (B i)))
    _ = _ := by
      apply tsum_congr
      intro i
      change ENNReal.ofReal (‖M (A (J (B i)).val)‖ ^ 2) = _
      rw [hEigen, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
      have hW : Real.exp (-(T.val⁻¹ / 2) * E i) ^ 2 = boltzmannWeight E T i := by
        rw [pow_two, ← Real.exp_add]
        unfold boltzmannWeight
        congr 1
        simp only [div_eq_mul_inv]
        ring
      rw [hW]

set_option maxHeartbeats 850000 in
/-- The expectation of a squared cut multiplier equals the corresponding
Gibbs-weighted sum over the physical energy eigenvectors. -/
theorem canonicalCutLaw_multiplierSq_eq_physicalTrace (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) (w : Configuration b → ℝ) (hw : Measurable w)
    (hw₀ : ∀ X, 0 ≤ w X) {C : ℝ} (hC : ∀ X, w X ≤ C)
    (hSym : ∀ (σ : Equiv.Perm (Fin b.particles)) X, w (relabelConfiguration b σ X) = w X)
    (hwLp : MemLp (fun X ↦ (w X : ℂ)) ∞ volume) :
    let M := boundedRealMultiplication w hwLp
    ENNReal.ofReal (interactionPartitionFunction b v T) *
        (∫⁻ X, ENNReal.ofReal (w X ^ 2) ∂canonicalCutLaw b v T) =
      match v with
      | .bounded u => ∑' i, ENNReal.ofReal (boltzmannWeight (boundedEigenenergy b u) T i *
          ‖M (boundedEigenbasis b u i).val‖ ^ 2)
      | .hardSphere a => ∑' i, ENNReal.ofReal (boltzmannWeight (hardSphereEigenenergy b a) T i *
          ‖M (hardSphereEigenbasis b a i).val.val‖ ^ 2) := by
  intro M
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
  have hM : IsSelfAdjoint M := isSelfAdjoint_boundedRealMultiplication w hwLp
  have hPreserve (y : BosonicL2 b) : M y.val ∈ bosonicSubmodule b :=
    bosonic_boundedRealMultiplication b w hwLp hSym y
  rw [canonicalCutLaw_multiplierSq_eq_occupationTrace b v T hZ w hw hw₀ hC hwLp]
  change (∑' n : Occupation b.particles,
    ENNReal.ofReal (‖M (labelledHeat b v t ht ((occupationBasis b) n).val)‖ ^ 2)) = _
  cases v with
  | bounded u =>
    let J : BosonicL2 b →ₗᵢ[ℂ] BosonicL2 b := ⟨LinearMap.id, fun _ ↦ rfl⟩
    have hR (y : BosonicL2 b) : ∃ x : BosonicL2 b, (J x).val = labelledHeat b (.bounded u) t ht y.val := by
      refine ⟨boundedHeat b u t y, ?_⟩
      have he := DFunLike.congr_fun (softConfigurationHeat_comp_subtypeL b u ht.le) y
      change softConfigurationHeat b u t y.val = (boundedHeat b u t y).val at he
      rw [softConfigurationHeat_of_nonneg b u ht.le] at he
      exact he.symm
    have hE (i : BoundedEigenIndex b u) : labelledHeat b (.bounded u) t ht (J (boundedEigenbasis b u i)).val =
        (Real.exp (-t * boundedEigenenergy b u i) : ℂ) • (J (boundedEigenbasis b u i)).val := by
      rw [labelledHeat, ← softConfigurationHeat_of_nonneg b u ht.le]
      exact softConfigurationHeat_boundedEigenbasis b u ht.le i
    exact occupationTrace_cut_eq_weightedEigenTrace b T (boundedEigenbasis b u) J _ M
      (isSelfAdjoint_labelledHeat b (.bounded u) ht) hM (boundedEigenenergy b u) hR hPreserve hE
  | hardSphere a =>
    let J : HardSphereL2 b a.val →ₗᵢ[ℂ] BosonicL2 b := (hardSphereSubmodule b a.val).subtypeₗᵢ
    have hR (y : BosonicL2 b) : ∃ x, (J x).val = labelledHeat b (.hardSphere a) t ht y.val :=
      exists_hardSphereL2_killedTransition b a t y
    exact occupationTrace_cut_eq_weightedEigenTrace b T (hardSphereEigenbasis b a) J _ M
      (isSelfAdjoint_labelledHeat b (.hardSphere a) ht) hM (hardSphereEigenenergy b a) hR hPreserve
      (killedTransition_hardSphereEigenvector b a ht)

/-- The cut exponential moment is the Gibbs-weighted sum of the tilted
physical eigenvector norms. Hard-sphere eigenvectors are extended by zero. -/
theorem canonicalCutLaw_expFieldSum_eq_physicalTrace (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) (ψ : Torus b.side → ℝ) (hψ : Measurable ψ)
    {C : ℝ} (hC : ∀ x, ψ x ≤ C) {s : ℝ} (hs : 0 ≤ s) :
    let M := boundedRealMultiplication (cutFieldMultiplier b ψ s) (cutFieldMultiplier_memLp b hψ hC hs)
    ENNReal.ofReal (interactionPartitionFunction b v T) *
        (∫⁻ X, ENNReal.ofReal (Real.exp (s * cutFieldSum b ψ X)) ∂canonicalCutLaw b v T) =
      match v with
      | .bounded u => ∑' i, ENNReal.ofReal (boltzmannWeight (boundedEigenenergy b u) T i *
          ‖M (boundedEigenbasis b u i).val‖ ^ 2)
      | .hardSphere a => ∑' i, ENNReal.ofReal (boltzmannWeight (hardSphereEigenenergy b a) T i *
          ‖M (hardSphereEigenbasis b a i).val.val‖ ^ 2) := by
  intro M
  simp_rw [← cutFieldMultiplier_sq b ψ s]
  exact canonicalCutLaw_multiplierSq_eq_physicalTrace b v T hZ (cutFieldMultiplier b ψ s)
    (measurable_cutFieldMultiplier b hψ s) (fun _ ↦ (Real.exp_pos _).le)
    (cutFieldMultiplier_le b hC hs) (fun σ X ↦ by
      unfold cutFieldMultiplier
      rw [cutFieldSum_relabel b ψ σ X]) (cutFieldMultiplier_memLp b hψ hC hs)

end
end BoseEinstein
