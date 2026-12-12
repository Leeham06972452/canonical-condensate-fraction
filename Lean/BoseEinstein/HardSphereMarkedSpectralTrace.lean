import BoseEinstein.HardSphereSpectralKernelTest
import BoseEinstein.MarkedBufferWavePairing
import BoseEinstein.HardSphereBufferedUniform

/-!
# Identifying the marked endpoint density with the buffered trace
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem hardSphereHeat_pairing_hasSum (b : Box) (a : {a : ℝ // 0 < a}) {r : ℝ}
    (hr : 0 ≤ r) (x y : HardSphereL2 b a.val) :
    let U := hardSphereEigenbasis b a
    HasSum (fun i ↦ (Real.exp (-r * hardSphereEigenenergy b a i) : ℂ) *
      ⟪U i, y⟫_ℂ * conj ⟪U i, x⟫_ℂ) ⟪x, hardSphereHeat b a r hr y⟫_ℂ := by
  intro U
  let H := hardSphereHeat b a r hr
  let L : HardSphereL2 b a.val →L[ℂ] ℂ := innerSL ℂ x
  have h := ((U.hasSum_repr y).mapL H).mapL L
  change HasSum _ (L (H y))
  convert h using 1
  funext i
  change _ = L (H (U.repr y i • U i))
  rw [map_smul, map_smul, HilbertBasis.repr_apply_apply]
  change _ = ⟪U i, y⟫_ℂ • ⟪x, hardSphereHeat b a r hr (U i)⟫_ℂ
  rw [hardSphereHeat_eigenbasis b a, inner_smul_right, smul_eq_mul, ← inner_conj_symm x (U i)]
  ring

private theorem boltzmannWeight_rpow_eq_heatWeight {I : Type*} (E : I → ℝ) (T : Temperature)
    (s : ℝ) (i : I) : boltzmannWeight E T i ^ s = Real.exp (-(T.val⁻¹ * s) * E i) := by
  rw [boltzmannWeight, ← Real.exp_mul]
  congr 1
  rw [div_eq_mul_inv]
  ring

private theorem summable_bufferedBoltzmannEntry {I J H K : Type*}
    [NormedAddCommGroup H] [NormedAddCommGroup K] [InnerProductSpace ℂ H] [InnerProductSpace ℂ K]
    [CompleteSpace H] [CompleteSpace K] (u : I → H) (v : J → K) (hu : Orthonormal ℂ u)
    (hv : Orthonormal ℂ v) (E : I → ℝ) (F : J → ℝ) (T : Temperature)
    (hsE : Summable (boltzmannWeight E T)) (hsF : Summable (boltzmannWeight F T))
    (hE : 0 < partitionFunction E T) (hF : 0 < partitionFunction F T)
    (D A : K →L[ℂ] H) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    Summable (bufferedSpectralEntry u v (boltzmannWeight E T) (boltzmannWeight F T) D A s) := by
  have h := summable_norm_and_norm_tsum_bufferedSpectralTrace_le u v hu hv
    (boltzmannWeight E T) (boltzmannWeight F T)
    (fun i ↦ (boltzmannWeight_pos E T i).le) (fun i ↦ (boltzmannWeight_pos F T i).le)
    hsE hsF hE hF D A (A := ‖D‖ + 1) (B := ‖A‖ + 1) (by positivity) (by positivity)
    (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one) hs₀ hs₁
  exact h.1.of_norm

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The actual integrated endpoint kernel equals the mixed spectral trace
after multiplying by the factorial normalization of the marked paths. -/
theorem descFactorial_mul_hardSphereMarkedBufferKernel_eq_bufferedTrace
    (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a}) (T : Temperature) (hL : 1 ≤ b.side.val)
    (q : LabelledEndpoints (b.withParticles k))
    (hA : 0 < partitionFunction (hardSphereEigenenergy (b.withParticles m) a) T)
    (hB : 0 < partitionFunction (hardSphereEigenenergy (b.withParticles (m + k)) a) T) :
    let A := b.withParticles m
    let B := b.withParticles (m + k)
    let e : Fin m ⊕ Fin k ≃ Fin B.particles := finSumFinEquiv
    let h := T.val⁻¹ / 8
    let hh : 0 < h := div_pos (inv_pos.mpr T.property) (by norm_num)
    let t := T.val⁻¹ / 2
    let c := T.val⁻¹ / 4
    let Dx := hardSphereHeatAnnihilationProduct b a.val m hh hL k q.1
    let Dy := hardSphereHeatAnnihilationProduct b a.val m hh hL k q.2
    ((m + k).descFactorial k : ℂ) * ((hardSphereMarkedBufferKernel B e a h t c q).toReal : ℂ) =
      ∑' p, bufferedSpectralEntry (hardSphereEigenbasis A a) (hardSphereEigenbasis B a)
        (boltzmannWeight (hardSphereEigenenergy A a) T) (boltzmannWeight (hardSphereEigenenergy B a) T)
        Dy Dx (3 / 4) p := by
  intro A B e h hh t c Dx Dy
  let r := h + (t + h)
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hc : 0 < c := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hr : 0 < r := add_pos hh (add_pos ht hh)
  have hCeq : h + h = c := by dsimp only [h, c]; ring
  have hReq : T.val⁻¹ * (3 / 4) = r := by dsimp only [r, h, t]; ring
  have hCeq' : T.val⁻¹ * (1 - 3 / 4) = c := by dsimp only [c]; ring
  let F := markedBufferTest B e a h r q
  let z (i : HardSphereEigenIndex B a) := (hardSphereEigenvector B a i).val
  let w (i : HardSphereEigenIndex B a) := Real.exp (-c * hardSphereEigenenergy B a i)
  let D (i : HardSphereEigenIndex B a) := ∫ p : LabelledEndpoints B, conj (z i p.1) * z i p.2 * F p
    ∂EndpointVolume B
  let G := bufferedSpectralEntry (hardSphereEigenbasis A a) (hardSphereEigenbasis B a)
    (boltzmannWeight (hardSphereEigenenergy A a) T) (boltzmannWeight (hardSphereEigenenergy B a) T)
    Dy Dx (3 / 4)
  let n := (m + k).descFactorial k
  obtain ⟨C, hC, hFB⟩ := markedBufferTest_bounded B e a hh hr q
  have hTest := integral_symmetrizedHardSphereKernel_eq_tsum B a hh hh hC
    (measurable_markedBufferTest B e a h r q) hFB
  dsimp only at hTest
  rw [hCeq] at hTest
  have hInt (i : HardSphereEigenIndex B a) :
      (∫ p : LabelledEndpoints B, (w i : ℂ) * conj (z i p.1) * z i p.2 * F p ∂EndpointVolume B) =
        (w i : ℂ) * D i := by
    change _ = (w i : ℂ) *
      ∫ p : LabelledEndpoints B, conj (z i p.1) * z i p.2 * F p ∂EndpointVolume B
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun p ↦ by
      change (w i : ℂ) * conj (z i p.1) * z i p.2 * F p =
        (w i : ℂ) * (conj (z i p.1) * z i p.2 * F p)
      ac_rfl)
  have : CompleteSpace (HardSphereL2 A a.val) := completeSpace_hardSphereSector A a.val
  have : CompleteSpace (HardSphereL2 B a.val) := completeSpace_hardSphereSector B a.val
  have hSum : Summable G :=
    summable_bufferedBoltzmannEntry
      (H := HardSphereL2 A a.val) (K := HardSphereL2 B a.val)
      (hardSphereEigenbasis A a) (hardSphereEigenbasis B a)
      (hardSphereEigenbasis A a).orthonormal (hardSphereEigenbasis B a).orthonormal
      (hardSphereEigenenergy A a) (hardSphereEigenenergy B a) T
      (hardSphereBoltzmannTrace A a T).1 (hardSphereBoltzmannTrace B a T).1 hA hB Dy Dx
      (s := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hPair (i : HardSphereEigenIndex B a) :
      (n : ℂ) * D i = ⟪Dx (hardSphereEigenbasis B a i), hardSphereHeat A a r hr.le
        (Dy (hardSphereEigenbasis B a i))⟫_ℂ :=
    descFactorial_mul_integral_markedBufferTest_mul_eigenvector b m k a hh hr hL q i
  have hCol (i : HardSphereEigenIndex B a) : HasSum (fun j ↦ G (j, i)) ((w i : ℂ) * ((n : ℂ) * D i)) := by
    rw [hPair i]
    have hPairing := (hardSphereHeat_pairing_hasSum A a hr.le (Dx (hardSphereEigenbasis B a i))
      (Dy (hardSphereEigenbasis B a i))).mul_left (w i : ℂ)
    convert hPairing using 1
    funext j
    change bufferedSpectralEntry (hardSphereEigenbasis A a) (hardSphereEigenbasis B a)
      (boltzmannWeight (hardSphereEigenenergy A a) T) (boltzmannWeight (hardSphereEigenenergy B a) T)
      Dy Dx (3 / 4) (j, i) = _
    unfold bufferedSpectralEntry
    simp only [boltzmannWeight_rpow_eq_heatWeight, hReq, hCeq', Complex.ofReal_mul]
    change _ * _ * _ = (w i : ℂ) * (_ * _ * _)
    dsimp only [w]
    ring
  let I := HardSphereEigenIndex A a
  let J := HardSphereEigenIndex B a
  let eSwap := Equiv.prodComm J I
  have hSwap : Summable (G ∘ eSwap) := eSwap.summable_iff.mpr hSum
  have hDouble : (∑' i, ∑' j, G (j, i)) = ∑' p, G p := by
    have h := hSwap.tsum_prod' (fun i ↦ (hCol i).summable)
    exact h.symm.trans (eSwap.tsum_eq G)
  change (n : ℂ) * _ = ∑' p, G p
  rw [(hardSphereMarkedBufferKernel_ne_top_and_toComplex B e a hh ht hc q).2, hTest]
  change (n : ℂ) * (∑' i, ∫ p : LabelledEndpoints B,
    (w i : ℂ) * conj (z i p.1) * z i p.2 * F p ∂EndpointVolume B) = _
  simp_rw [hInt, ← tsum_mul_left]
  refine (tsum_congr (fun i ↦ ?_)).trans hDouble
  rw [(hCol i).tsum_eq]
  ring

end
end BoseEinstein
