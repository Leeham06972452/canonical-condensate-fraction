import BoseEinstein.CanonicalMarkedColdSmearedProduct
import BoseEinstein.CanonicalMarkedColdSpectralInterpolation
import BoseEinstein.HardSphereMarkedSpectralTrace

/-! # The mixed Gibbs trace for finitely many removed short arcs -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

open private integral_bounded_split_waves splitLoopEndpoints_joinConfiguration hardSphereHeat_kernelPairing
  from BoseEinstein.MarkedBufferWavePairing
open private hardSphereHeat_pairing_hasSum boltzmannWeight_rpow_eq_heatWeight
  summable_bufferedBoltzmannEntry from BoseEinstein.HardSphereMarkedSpectralTrace
noncomputable section

private def smearedArcWave (b : Box) (k : ℕ) (g : Fin k → Torus b.side → ℂ)
    (X : Configuration (b.withParticles k)) : ℂ := ∏ i, g i (X i)

private theorem measurable_smearedArcWave (b : Box) (k : ℕ)
    {g : Fin k → Torus b.side → ℂ} (hg : ∀ i, Measurable (g i)) :
    Measurable (smearedArcWave b k g) :=
  Finset.measurable_fun_prod _ fun i _ ↦ (hg i).comp (measurable_pi_apply i)

private theorem norm_smearedArcWave_le (b : Box) (k : ℕ)
    {g : Fin k → Torus b.side → ℂ} {M : ℝ} (hG : ∀ i x, ‖g i x‖ ≤ M) (X : Configuration (b.withParticles k)) :
    ‖smearedArcWave b k g X‖ ≤ M ^ k := by
  unfold smearedArcWave
  rw [norm_prod, ← show (∏ _ : Fin k, M) = M ^ k by simp]
  exact Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg (g i (X i))) (fun i _ ↦ hG i (X i))

/-- Test the full-sector endpoints against the bath heat kernel and one
rank-one product of smeared waves on the removed coordinates. -/
def coldArcSmearedProductTest (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a}) (s : ℝ)
    (g : Fin k → Torus b.side → ℂ) (p : LabelledEndpoints (b.withParticles (m + k))) : ℂ :=
  let q := splitLoopEndpoints (b.withParticles (m + k)) (finSumFinEquiv : Fin m ⊕ Fin k ≃ Fin (m + k)) p
  (interactionKernel (b.withParticles m) (.hardSphere a) s q.1 : ℂ) *
    (smearedArcWave b k g q.2.1 * conj (smearedArcWave b k g q.2.2))

theorem measurable_coldArcSmearedProductTest (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a})
    (s : ℝ) {g : Fin k → Torus b.side → ℂ} (hg : ∀ i, Measurable (g i)) :
    Measurable (coldArcSmearedProductTest b m k a s g) := by
  let E := splitLoopEndpoints (b.withParticles (m + k)) (finSumFinEquiv : Fin m ⊕ Fin k ≃ Fin (m + k))
  have hG := measurable_smearedArcWave b k hg
  exact ((Complex.continuous_ofReal.measurable.comp (measurable_interactionKernel _ (.hardSphere a) s)).comp
    E.measurable.fst).mul ((hG.comp E.measurable.snd.fst).mul
      (Complex.continuous_conj.measurable.comp (hG.comp E.measurable.snd.snd)))

private theorem exists_bound_coldArcSmearedProductTest (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a})
    {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M) {g : Fin k → Torus b.side → ℂ} (hG : ∀ i x, ‖g i x‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖coldArcSmearedProductTest b m k a s g p‖ ≤ C := by
  obtain ⟨K, hK, hBound⟩ := interactionKernel_bounded (b.withParticles m) (.hardSphere a) hs
  refine ⟨K * (M ^ k * M ^ k), by positivity, fun p ↦ ?_⟩
  unfold coldArcSmearedProductTest
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg
    (interactionKernel_nonneg _ (.hardSphere a) s _)]
  exact mul_le_mul (hBound _) (mul_le_mul (norm_smearedArcWave_le b k hG _)
    (norm_smearedArcWave_le b k hG _) (norm_nonneg _) (pow_nonneg hM _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hK

set_option maxHeartbeats 2200000 in
private theorem integral_coldArcSmearedProductTest_pairing (b : Box) (m k : ℕ)
    (a : {a : ℝ // 0 < a}) {s : ℝ} (hs : 0 < s)
    (g : Fin k → Lp ℂ 2 (volume : Measure (Torus b.side))) (g₀ : Fin k → Torus b.side → ℂ)
    (hg : ∀ i, Measurable (g₀ i)) {M : ℝ} (hM : 0 ≤ M) (hgB : ∀ i x, ‖g₀ i x‖ ≤ M)
    (hgEq : ∀ i, g i =ᵐ[volume] g₀ i) (i : HardSphereEigenIndex (b.withParticles (m + k)) a) :
    let A := b.withParticles m
    let B := b.withParticles (m + k)
    let ψ := hardSphereEigenbasis B a i
    let D := hardSphereSmearedAnnihilationProduct b a.val m k g
    ((m + k).descFactorial k : ℂ) * (∫ p : LabelledEndpoints B, conj (ψ.val.val p.1) * ψ.val.val p.2 *
      coldArcSmearedProductTest b m k a s g₀ p ∂EndpointVolume B) =
      ⟪D ψ, hardSphereHeat A a s hs.le (D ψ)⟫_ℂ := by
  intro A B ψ D
  obtain ⟨N, F, hF, hFB, hψ⟩ := exists_bounded_hardSphereEigenvector_representative B a i
  let X := Configuration A
  let Z := Configuration (b.withParticles k)
  let μ := (volume : Measure X)
  let ν := (volume : Measure Z)
  let E := splitLoopEndpoints B (finSumFinEquiv : Fin m ⊕ Fin k ≃ Fin B.particles)
  let K (p : X × X) := (interactionKernel A (.hardSphere a) s p : ℂ)
  let u (p : X × Z) := conj (smearedArcWave b k g₀ p.2) * F (joinConfiguration m k b.side p)
  let V (Y : X) := ∫ z, u (Y, z) ∂ν
  let d : ℂ := (Real.sqrt ((m + k).descFactorial k : ℝ) : ℂ)
  have hN : 0 ≤ N := (norm_nonneg (F 0)).trans (hFB _)
  have hK : Measurable K := Complex.continuous_ofReal.measurable.comp (measurable_interactionKernel A (.hardSphere a) s)
  have hu : Measurable u := (Complex.continuous_conj.measurable.comp
    ((measurable_smearedArcWave b k hg).comp measurable_snd)).mul
      (hF.comp (joinConfiguration_continuous m k b.side).measurable)
  have huB (p : X × Z) : ‖u p‖ ≤ M ^ k * N := by
    dsimp only [u]
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (norm_smearedArcWave_le b k hgB _) (hFB _) (norm_nonneg _) (pow_nonneg hM _)
  obtain ⟨K₀, hK₀, hKB⟩ := interactionKernel_bounded A (.hardSphere a) hs
  have hKBound (p : X × X) : ‖K p‖ ≤ K₀ := by
    dsimp only [K]
    rw [Complex.norm_real, Real.norm_of_nonneg (interactionKernel_nonneg A (.hardSphere a) s p)]
    exact hKB p
  have hV : (D ψ).val.val =ᵐ[μ] fun Y ↦ d * V Y := by
    simpa only [d, V, u, smearedArcWave, map_prod] using
      hardSphereSmearedAnnihilationProduct_ae_of_bounded b a.val m k g g₀ M hM hg hgB hgEq ψ F N hN hF hFB hψ
  have hRepack (p : (X × X) × (Z × Z)) : E.symm p =
      (joinConfiguration m k b.side (p.1.1, p.2.1), joinConfiguration m k b.side (p.1.2, p.2.2)) := by
    apply E.injective
    rw [E.apply_symm_apply]
    exact (splitLoopEndpoints_joinConfiguration b m k p.1 p.2).symm
  have hEndpoint :
      (∫ p : LabelledEndpoints B, conj (F p.1) * F p.2 * coldArcSmearedProductTest b m k a s g₀ p ∂EndpointVolume B) =
        ∫ q : LabelledEndpoints A, K q * (conj (V q.1) * V q.2) ∂EndpointVolume A := by
    let G := fun p : LabelledEndpoints B ↦ conj (F p.1) * F p.2 * coldArcSmearedProductTest b m k a s g₀ p
    have hE := measurePreserving_splitLoopEndpoints B (finSumFinEquiv : Fin m ⊕ Fin k ≃ Fin B.particles)
    calc
      _ = ∫ p : (X × X) × (Z × Z), G (E.symm p) ∂(μ.prod μ).prod (ν.prod ν) :=
        ((hE.symm E).integral_comp E.symm.measurableEmbedding G).symm
      _ = ∫ p : (X × X) × (Z × Z), K p.1 * (conj (u (p.1.1, p.2.1)) * u (p.1.2, p.2.2))
          ∂(μ.prod μ).prod (ν.prod ν) := by
        apply integral_congr_ae
        refine Eventually.of_forall (fun p ↦ ?_)
        have hEval : coldArcSmearedProductTest b m k a s g₀ (E.symm p) =
            K p.1 * (smearedArcWave b k g₀ p.2.1 * conj (smearedArcWave b k g₀ p.2.2)) := by
          change K (E (E.symm p)).1 * (smearedArcWave b k g₀ (E (E.symm p)).2.1 *
            conj (smearedArcWave b k g₀ (E (E.symm p)).2.2)) = _
          rw [E.apply_symm_apply]
        have h₀ := congrArg Prod.fst (hRepack p)
        have h₁ := congrArg Prod.snd (hRepack p)
        simp [G, hEval, h₀, h₁, u]
        ring
      _ = _ := integral_bounded_split_waves μ ν hK hu hu hK₀ (mul_nonneg (pow_nonneg hM _) hN) hKBound huB huB
  have hψ₁ := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Configuration B)))
    (ν := (volume : Measure (Configuration B)))).ae hψ
  have hψ₂ := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Configuration B)))
    (ν := (volume : Measure (Configuration B)))).ae hψ
  have hV₁ := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hV
  have hV₂ := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hV
  have hd : conj d = d := Complex.conj_ofReal _
  have hd₂ : d * d = ((m + k).descFactorial k : ℂ) := by
    rw [show d = (Real.sqrt ((m + k).descFactorial k : ℝ) : ℂ) from rfl, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    norm_cast
  calc
    _ = ((m + k).descFactorial k : ℂ) * (∫ p : LabelledEndpoints B, conj (F p.1) * F p.2 *
        coldArcSmearedProductTest b m k a s g₀ p ∂EndpointVolume B) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hψ₁, hψ₂] with p hp h'p
      change ψ.val.val p.1 = F p.1 at hp
      change ψ.val.val p.2 = F p.2 at h'p
      rw [hp, h'p]
    _ = _ := by
      rw [hEndpoint, hardSphereHeat_kernelPairing A a hs, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hV₁, hV₂] with p hp h'p
      change (D ψ).val.val p.1 = d * V p.1 at hp
      change (D ψ).val.val p.2 = d * V p.2 at h'p
      rw [hp, h'p, map_mul, hd, ← hd₂]
      dsimp only [K]
      ring

set_option maxHeartbeats 2300000 in
/-- The physical finite-product endpoint test at the complementary duration
has the exact spectral expansion in the bath and full sectors. -/
theorem descFactorial_mul_integral_coldArcSmearedProductTest_eq_trace (b : Box) (m k : ℕ)
    (a : {a : ℝ // 0 < a}) (T : Temperature) {s : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹)
    (g : Fin k → Lp ℂ 2 (volume : Measure (Torus b.side))) (g₀ : Fin k → Torus b.side → ℂ)
    (hg : ∀ i, Measurable (g₀ i)) {M : ℝ} (hM : 0 ≤ M) (hgB : ∀ i x, ‖g₀ i x‖ ≤ M) (hgEq : ∀ i, g i =ᵐ[volume] g₀ i)
    (hA : 0 < partitionFunction (hardSphereEigenenergy (b.withParticles m) a) T)
    (hB : 0 < partitionFunction (hardSphereEigenenergy (b.withParticles (m + k)) a) T) :
    let A := b.withParticles m
    let B := b.withParticles (m + k)
    let D := hardSphereSmearedAnnihilationProduct b a.val m k g
    ((m + k).descFactorial k : ℂ) * (∫ p : LabelledEndpoints B,
      (symmetrizedHeatKernel B (.hardSphere a) (T.val⁻¹ - s) p : ℂ) *
        coldArcSmearedProductTest b m k a s g₀ p ∂EndpointVolume B) =
      ∑' p, bufferedSpectralEntry (hardSphereEigenbasis A a) (hardSphereEigenbasis B a)
        (boltzmannWeight (hardSphereEigenenergy A a) T) (boltzmannWeight (hardSphereEigenenergy B a) T)
        D D (s / T.val⁻¹) p := by
  intro A B D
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
  let Φ := coldArcSmearedProductTest b m k a s g₀
  let z (i : HardSphereEigenIndex B a) := (hardSphereEigenvector B a i).val
  let w (i : HardSphereEigenIndex B a) := Real.exp (-t * hardSphereEigenenergy B a i)
  let V (i : HardSphereEigenIndex B a) := ∫ p : LabelledEndpoints B, conj (z i p.1) * z i p.2 * Φ p ∂EndpointVolume B
  let G := bufferedSpectralEntry (hardSphereEigenbasis A a) (hardSphereEigenbasis B a)
    (boltzmannWeight (hardSphereEigenenergy A a) T) (boltzmannWeight (hardSphereEigenenergy B a) T) D D r
  let n : ℂ := ((m + k).descFactorial k : ℂ)
  obtain ⟨C, hC, hΦ⟩ := exists_bound_coldArcSmearedProductTest b m k a hs hM hgB
  have hHalf := half_pos ht
  have hTest := integral_symmetrizedHardSphereKernel_eq_tsum B a hHalf hHalf hC
    (measurable_coldArcSmearedProductTest b m k a s hg) hΦ
  dsimp only at hTest
  rw [show t / 2 + t / 2 = t from by ring] at hTest
  have hInt (i : HardSphereEigenIndex B a) :
      (∫ p : LabelledEndpoints B, (w i : ℂ) * conj (z i p.1) * z i p.2 * Φ p ∂EndpointVolume B) =
        (w i : ℂ) * V i := by
    dsimp only [V]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun p ↦ by ac_rfl)
  have : CompleteSpace (HardSphereL2 A a.val) := completeSpace_hardSphereSector A a.val
  have : CompleteSpace (HardSphereL2 B a.val) := completeSpace_hardSphereSector B a.val
  have hSum : Summable G := summable_bufferedBoltzmannEntry
    (H := HardSphereL2 A a.val) (K := HardSphereL2 B a.val) (hardSphereEigenbasis A a) (hardSphereEigenbasis B a)
    (hardSphereEigenbasis A a).orthonormal (hardSphereEigenbasis B a).orthonormal
    (hardSphereEigenenergy A a) (hardSphereEigenenergy B a) T
    (hardSphereBoltzmannTrace A a T).1 (hardSphereBoltzmannTrace B a T).1 hA hB D D hr hr'
  have hPair (i : HardSphereEigenIndex B a) : n * V i =
      ⟪D (hardSphereEigenbasis B a i), hardSphereHeat A a s hs.le (D (hardSphereEigenbasis B a i))⟫_ℂ :=
    integral_coldArcSmearedProductTest_pairing b m k a hs g g₀ hg hM hgB hgEq i
  have hCol (i : HardSphereEigenIndex B a) : HasSum (fun j ↦ G (j, i)) ((w i : ℂ) * (n * V i)) := by
    rw [hPair]
    have h := (hardSphereHeat_pairing_hasSum A a hs.le (D (hardSphereEigenbasis B a i))
      (D (hardSphereEigenbasis B a i))).mul_left (w i : ℂ)
    convert h using 1
    funext j
    dsimp only [G, bufferedSpectralEntry]
    rw [boltzmannWeight_rpow_eq_heatWeight, boltzmannWeight_rpow_eq_heatWeight, hTimeA, hTimeB, Complex.ofReal_mul]
    dsimp only [w]
    ring
  let e := Equiv.prodComm (HardSphereEigenIndex B a) (HardSphereEigenIndex A a)
  have hSwap : Summable (G ∘ e) := e.summable_iff.mpr hSum
  have hDouble : (∑' i, ∑' j, G (j, i)) = ∑' p, G p :=
    (hSwap.tsum_prod' (fun i ↦ (hCol i).summable)).symm.trans (e.tsum_eq G)
  change n * (∫ p, (symmetrizedHeatKernel B (.hardSphere a) t p : ℂ) * Φ p ∂EndpointVolume B) = ∑' p, G p
  rw [hTest]
  change n * (∑' i, ∫ p : LabelledEndpoints B, (w i : ℂ) * conj (z i p.1) * z i p.2 * Φ p ∂EndpointVolume B) = _
  simp_rw [hInt, ← tsum_mul_left]
  refine (tsum_congr (fun i ↦ ?_)).trans hDouble
  rw [(hCol i).tsum_eq]
  ring

end
end BoseEinstein

