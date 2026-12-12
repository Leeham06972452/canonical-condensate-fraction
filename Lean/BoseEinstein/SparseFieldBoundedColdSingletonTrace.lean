import BoseEinstein.SparseFieldBoundedColdSingletonPairing

/-! The mixed and affine singleton traces for the attractive cold windows. -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

open private boltzmannWeight_rpow_eq_heatWeight summable_bufferedBoltzmannEntry
  from BoseEinstein.HardSphereMarkedSpectralTrace
open private summable_coldDiagonalTraceTerm from BoseEinstein.CanonicalMarkedColdSpectralInterpolation

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem staticProbeBoundedAttractiveHeat_pairing_hasSum (b : Box) (a : BoundedRepulsion)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hfC : ∀ x, f x ≤ C)
    {s : ℝ} (hs : 0 < s) {I : Type}
    (U : HilbertBasis I ℂ (BosonicL2 b)) (E : I → ℝ)
    (hEigen : ∀ i, staticProbeBoundedAttractiveHeat b a hf hfC hs (U i) = (Real.exp (-s * E i) : ℂ) • U i)
    (x y : BosonicL2 b) :
    HasSum (fun i ↦ (Real.exp (-s * E i) : ℂ) * ⟪U i, y⟫_ℂ * conj ⟪U i, x⟫_ℂ)
      ⟪x, staticProbeBoundedAttractiveHeat b a hf hfC hs y⟫_ℂ := by
  let H := staticProbeBoundedAttractiveHeat b a hf hfC hs
  let L : BosonicL2 b →L[ℂ] ℂ := innerSL ℂ x
  have h := ((U.hasSum_repr y).mapL H).mapL L
  change HasSum _ (L (H y))
  convert h using 1
  funext i
  change _ = L (H (U.repr y i • U i))
  rw [map_smul, map_smul, HilbertBasis.repr_apply_apply]
  change _ = ⟪U i, y⟫_ℂ • ⟪x, staticProbeBoundedAttractiveHeat b a hf hfC hs (U i)⟫_ℂ
  rw [hEigen i, inner_smul_right (𝕜 := ℂ) x (U i), smul_eq_mul]
  have hInner : ⟪x, U i⟫_ℂ = conj ⟪U i, x⟫_ℂ := (inner_conj_symm (𝕜 := ℂ) x (U i)).symm
  rw [hInner]
  ring

set_option maxHeartbeats 4400000 in
/-- The attractive full endpoint bridge and separate attractive bath bridge form the mixed
spectral trace in the two corresponding bounded-repulsion sectors. -/
theorem descFactorial_mul_integral_coldBoundedAttractiveSingletonSmearedTest_eq_trace (b : Box) (m : ℕ)
    (a : BoundedRepulsion) (T : Temperature) {s : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (g : Lp ℂ 2 (volume : Measure (Torus b.side))) (g₀ : Torus b.side → ℂ)
    (hg : Measurable g₀) {M : ℝ} (hM : 0 ≤ M) (hgB : ∀ x, ‖g₀ x‖ ≤ M) (hgEq : g =ᵐ[volume] g₀)
    {I J : Type} [Countable J]
    (U : HilbertBasis I ℂ (BosonicL2 (b.withParticles m)))
    (V : HilbertBasis J ℂ (BosonicL2 (b.withParticles (m + 1))))
    (E : I → ℝ) (F : J → ℝ)
    (hU : ∀ i, staticProbeBoundedAttractiveHeat (b.withParticles m) a hf hfC hs (U i) = (Real.exp (-s * E i) : ℂ) • U i)
    (hV : ∀ j, staticProbeBoundedAttractiveHeat (b.withParticles (m + 1)) a hf hfC (sub_pos.mpr hShort) (V j) =
      (Real.exp (-(T.val⁻¹ - s) * F j) : ℂ) • V j)
    (hE : Summable (boltzmannWeight E T)) (hF : Summable (boltzmannWeight F T))
    (hEpos : 0 < partitionFunction E T) (hFpos : 0 < partitionFunction F T)
    (hW : Summable (fun j ↦ Real.exp (-(T.val⁻¹ - s) * F j))) :
    let D := boundedColdSmearedAnnihilationProduct b m 1 (fun _ ↦ g)
    ((m + 1 : ℕ) : ℂ) * (∫ p : LabelledEndpoints (b.withParticles (m + 1)),
      (symmetrizedAttractiveKernel (b.withParticles (m + 1)) (.bounded a) (T.val⁻¹ - s) f p : ℂ) *
        coldBoundedAttractiveSingletonSmearedTest b m a s f g₀ p ∂EndpointVolume (b.withParticles (m + 1))) =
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
  let Φ := coldBoundedAttractiveSingletonSmearedTest b m a s f g₀
  let z (j : J) := (V j).val
  let w (j : J) := Real.exp (-t * F j)
  let Q (j : J) := ∫ p : LabelledEndpoints B, conj (z j p.1) * z j p.2 * Φ p ∂EndpointVolume B
  let G := bufferedSpectralEntry U V (boltzmannWeight E T) (boltzmannWeight F T) D D r
  let n : ℂ := (m + 1 : ℕ)
  obtain ⟨L, hL, hΦ⟩ := exists_bound_coldBoundedAttractiveSingletonSmearedTest b m a hs hf hf₀ hfC hM hgB
  have hTest := integral_symmetrizedBoundedAttractiveKernel_eq_tsum B a hf hf₀ hfC ht V F hV hW hL
    (measurable_coldBoundedAttractiveSingletonSmearedTest b m a s hf hf₀ hfC hg) hΦ
  have hInt (j : J) :
      (∫ p : LabelledEndpoints B, (w j : ℂ) * conj (z j p.1) * z j p.2 * Φ p ∂EndpointVolume B) =
        (w j : ℂ) * Q j := by
    dsimp only [Q]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun p ↦ by ac_rfl)
  have : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
  have : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
  have hSum : Summable G := summable_bufferedBoltzmannEntry
    (H := BosonicL2 A) (K := BosonicL2 B) U V U.orthonormal V.orthonormal
    E F T hE hF hEpos hFpos D D hr hr'
  have hPair (j : J) : n * Q j = ⟪D (V j), staticProbeBoundedAttractiveHeat A a hf hfC hs (D (V j))⟫_ℂ := by
    obtain ⟨_, _, hφ, hφB, hRep⟩ := exists_bounded_staticProbeBoundedAttractiveEigenvector_representative B a hf hf₀ hfC ht (V j) (hV j)
    exact integral_coldBoundedAttractiveSingletonSmearedTest_pairing b m a hs hf hf₀ hfC g g₀ hg hM hgB hgEq (V j) hφ hφB hRep
  have hCol (j : J) : HasSum (fun i ↦ G (i, j)) ((w j : ℂ) * (n * Q j)) := by
    rw [hPair]
    have h := (staticProbeBoundedAttractiveHeat_pairing_hasSum A a hf hfC hs U E hU (D (V j)) (D (V j))).mul_left (w j : ℂ)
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
  change n * (∫ p, (symmetrizedAttractiveKernel B (.bounded a) t f p : ℂ) * Φ p ∂EndpointVolume B) = ∑' p, G p
  rw [hTest]
  change n * (∑' j, ∫ p : LabelledEndpoints B, (w j : ℂ) * conj (z j p.1) * z j p.2 * Φ p ∂EndpointVolume B) = _
  simp_rw [hInt, ← tsum_mul_left]
  refine (tsum_congr (fun j ↦ ?_)).trans hDouble
  rw [(hCol j).tsum_eq]
  ring

end
end BoseEinstein
