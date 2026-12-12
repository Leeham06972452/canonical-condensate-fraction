import BoseEinstein.SparseFieldColdSingletonPairing

/-! The mixed and affine singleton traces for the attractive cold windows. -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

open private boltzmannWeight_rpow_eq_heatWeight summable_bufferedBoltzmannEntry
  from BoseEinstein.HardSphereMarkedSpectralTrace
open private summable_coldDiagonalTraceTerm from BoseEinstein.CanonicalMarkedColdSpectralInterpolation

noncomputable section

set_option maxHeartbeats 1500000 in
private theorem staticProbeAttractiveHeat_pairing_hasSum (b : Box) (a : {a : ℝ // 0 < a})
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hfC : ∀ x, f x ≤ C)
    {s : ℝ} (hs : 0 < s) {I : Type}
    (U : HilbertBasis I ℂ (HardSphereL2 b a.val)) (E : I → ℝ)
    (hEigen : ∀ i, staticProbeAttractiveHeat b a hf hfC hs (U i) = (Real.exp (-s * E i) : ℂ) • U i)
    (x y : HardSphereL2 b a.val) :
    HasSum (fun i ↦ (Real.exp (-s * E i) : ℂ) * ⟪U i, y⟫_ℂ * conj ⟪U i, x⟫_ℂ)
      ⟪x, staticProbeAttractiveHeat b a hf hfC hs y⟫_ℂ := by
  let H := staticProbeAttractiveHeat b a hf hfC hs
  let L : HardSphereL2 b a.val →L[ℂ] ℂ := innerSL ℂ x
  have h := ((U.hasSum_repr y).mapL H).mapL L
  change HasSum _ (L (H y))
  convert h using 1
  funext i
  change _ = L (H (U.repr y i • U i))
  rw [map_smul, map_smul, HilbertBasis.repr_apply_apply]
  change _ = ⟪U i, y⟫_ℂ • ⟪x, staticProbeAttractiveHeat b a hf hfC hs (U i)⟫_ℂ
  rw [hEigen i, inner_smul_right, smul_eq_mul, ← inner_conj_symm x (U i)]
  ring

set_option maxHeartbeats 4400000 in
/-- The attractive full endpoint bridge and separate attractive bath bridge form the mixed
spectral trace in the two corresponding hard-sphere sectors. -/
theorem descFactorial_mul_integral_coldAttractiveSingletonSmearedTest_eq_trace (b : Box) (m : ℕ)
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
    (hW : Summable (fun j ↦ Real.exp (-(T.val⁻¹ - s) * F j))) :
    let D := hardSphereBathAnnihilation b m (Fin.last m) a.val g MeasurableSet.univ
    ((m + 1 : ℕ) : ℂ) * (∫ p : LabelledEndpoints (b.withParticles (m + 1)),
      (symmetrizedAttractiveKernel (b.withParticles (m + 1)) (.hardSphere a) (T.val⁻¹ - s) f p : ℂ) *
        coldAttractiveSingletonSmearedTest b m a s f g₀ p ∂EndpointVolume (b.withParticles (m + 1))) =
      ∑' p, bufferedSpectralEntry U V (boltzmannWeight E T) (boltzmannWeight F T) D D (s / T.val⁻¹) p := by
  intro D
  let A := b.withParticles m
  let B := b.withParticles (m + 1)
  let β := T.val⁻¹
  let t := β - s
  let r := s / β
  have hβ : 0 < β := inv_pos.mpr T.property
  have ht : 0 < t := sub_pos.mpr hShort
  have hr : 0 ≤ r := div_nonneg hs.le hβ.le
  have hr' : r ≤ 1 := (div_le_one₀ hβ).mpr hShort.le
  have hTimeA : T.val⁻¹ * r = s := mul_div_cancel₀ s hβ.ne'
  have hTimeB : T.val⁻¹ * (1 - r) = t := by
    change β * (1 - r) = _
    rw [mul_sub, mul_one, hTimeA]
  let Φ := coldAttractiveSingletonSmearedTest b m a s f g₀
  let z (j : J) := (V j).val.val
  let w (j : J) := Real.exp (-t * F j)
  let Q (j : J) := ∫ p : LabelledEndpoints B, conj (z j p.1) * z j p.2 * Φ p ∂EndpointVolume B
  let G := bufferedSpectralEntry U V (boltzmannWeight E T) (boltzmannWeight F T) D D r
  let n : ℂ := (m + 1 : ℕ)
  obtain ⟨L, hL, hΦ⟩ := exists_bound_coldAttractiveSingletonSmearedTest b m a hs hf hf₀ hfC hM hgB
  have hTest := integral_symmetrizedAttractiveKernel_eq_tsum B a hf hf₀ hfC ht V F hV hW hL
    (measurable_coldAttractiveSingletonSmearedTest b m a s hf hf₀ hfC hg) hΦ
  have hInt (j : J) :
      (∫ p : LabelledEndpoints B, (w j : ℂ) * conj (z j p.1) * z j p.2 * Φ p ∂EndpointVolume B) =
        (w j : ℂ) * Q j := by
    dsimp only [Q]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun p ↦ by ac_rfl)
  have : CompleteSpace (HardSphereL2 A a.val) := completeSpace_hardSphereSector A a.val
  have : CompleteSpace (HardSphereL2 B a.val) := completeSpace_hardSphereSector B a.val
  have hSum : Summable G := summable_bufferedBoltzmannEntry
    (H := HardSphereL2 A a.val) (K := HardSphereL2 B a.val) U V U.orthonormal V.orthonormal
    E F T hE hF hEpos hFpos D D hr hr'
  have hPair (j : J) : n * Q j = ⟪D (V j), staticProbeAttractiveHeat A a hf hfC hs (D (V j))⟫_ℂ := by
    obtain ⟨_, _, hφ, hφB, hRep⟩ := exists_bounded_staticProbeAttractiveEigenvector_representative B a hf hf₀ hfC ht (V j) (hV j)
    exact integral_coldAttractiveSingletonSmearedTest_pairing b m a hs hf hf₀ hfC g g₀ hg hM hgB hgEq (V j) hφ hφB hRep
  have hCol (j : J) : HasSum (fun i ↦ G (i, j)) ((w j : ℂ) * (n * Q j)) := by
    rw [hPair]
    have h := (staticProbeAttractiveHeat_pairing_hasSum A a hf hfC hs U E hU (D (V j)) (D (V j))).mul_left (w j : ℂ)
    convert h using 1
    funext i
    dsimp only [G, bufferedSpectralEntry]
    rw [boltzmannWeight_rpow_eq_heatWeight, boltzmannWeight_rpow_eq_heatWeight, hTimeA, hTimeB, Complex.ofReal_mul]
    dsimp only [w]
    ring
  let e := Equiv.prodComm J I
  have hSwap : Summable (G ∘ e) := e.summable_iff.mpr hSum
  have hDouble : (∑' j, ∑' i, G (i, j)) = ∑' p, G p :=
    (hSwap.tsum_prod' (fun j ↦ (hCol j).summable)).symm.trans (e.tsum_eq G)
  change n * (∫ p, (symmetrizedAttractiveKernel B (.hardSphere a) t f p : ℂ) * Φ p ∂EndpointVolume B) = ∑' p, G p
  rw [hTest]
  change n * (∑' j, ∫ p : LabelledEndpoints B, (w j : ℂ) * conj (z j p.1) * z j p.2 * Φ p ∂EndpointVolume B) = _
  simp_rw [hInt, ← tsum_mul_left]
  refine (tsum_congr (fun j ↦ ?_)).trans hDouble
  rw [(hCol j).tsum_eq]
  ring

set_option maxHeartbeats 4200000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The physical mixed bridge is bounded by the two Gibbs endpoint moments with the exact
time weights. The creation term uses the hard-sphere compressed adjoint. -/
theorem integral_coldAttractiveSingletonSmearedTest_normalized_le_affine (b : Box) (m : ℕ)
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
    (hW : Summable (fun j ↦ Real.exp (-(T.val⁻¹ - s) * F j))) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    letI := completeSpace_hardSphereSector A a.val
    letI := completeSpace_hardSphereSector B a.val
    let D : HardSphereL2 B a.val →L[ℂ] HardSphereL2 A a.val :=
      hardSphereBathAnnihilation b m (Fin.last m) a.val g MeasurableSet.univ
    let D' := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HardSphereL2 B a.val) (F := HardSphereL2 A a.val) D
    let r := s / T.val⁻¹
    let Z := partitionFunction F T
    ((m + 1 : ℕ) : ℝ) * (∫ p : LabelledEndpoints B,
      (symmetrizedAttractiveKernel B (.hardSphere a) (T.val⁻¹ - s) f p : ℂ) *
        coldAttractiveSingletonSmearedTest b m a s f g₀ p ∂EndpointVolume B).re / Z ≤
      (1 - r) * ((∑' j, boltzmannWeight F T j * ‖D (V j)‖ ^ 2) / Z) +
      r * ((∑' i, boltzmannWeight E T i * ‖D' (U i)‖ ^ 2) / Z) := by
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
  have hSum := tsum_coldDiagonalTraceTerm_le_affine U V x y hx hy hE hF hEpos hFpos D hr hr'
  have hSumm := summable_coldDiagonalTraceTerm U V x y hx hy hE hF hEpos hFpos D hr hr'
  let trace := coldDiagonalTraceTerm U V x y D r
  change _ = ∑' p, ((trace p : ℝ) : ℂ) at hEq
  rw [show (∑' p, ((trace p : ℝ) : ℂ)) = ((∑' p, trace p : ℝ) : ℂ)
      from (Complex.ofRealCLM.map_tsum hSumm).symm] at hEq
  have hRe := congrArg Complex.re hEq
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.ofReal_re] at hRe
  let normal : ℝ := ∑' j, y j * ‖D (V j)‖ ^ 2
  let anti : ℝ := ∑' i, x i * ‖D' (U i)‖ ^ 2
  have hTrace : (∑' p, trace p) ≤ (1 - r) * normal + r * anti := hSum
  change _ ≤ (1 - r) * (normal / Z) + r * (anti / Z)
  calc
    _ = (∑' p, trace p) / Z := congrArg (fun q : ℝ ↦ q / Z) hRe
    _ ≤ ((1 - r) * normal + r * anti) / Z := div_le_div_of_nonneg_right hTrace hFpos.le
    _ = _ := by rw [add_div, mul_div_assoc, mul_div_assoc]

end
end BoseEinstein
