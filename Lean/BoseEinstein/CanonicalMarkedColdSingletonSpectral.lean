import BoseEinstein.CanonicalMarkedColdSpectralInterpolation
import BoseEinstein.CanonicalMarkedColdEndpointMajorant
import BoseEinstein.HardSphereMarkedSpectralTrace

/-! # The physically smeared one-arc trace in the cold comparison -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

open private integral_bounded_split_waves splitLoopEndpoints_joinConfiguration hardSphereHeat_kernelPairing
  from BoseEinstein.MarkedBufferWavePairing
open private hardSphereHeat_pairing_hasSum boltzmannWeight_rpow_eq_heatWeight
  summable_bufferedBoltzmannEntry from BoseEinstein.HardSphereMarkedSpectralTrace

noncomputable section

/-- Endpoint test with one removed arc, contracted against a smeared
creator and annihilator at the two ends of the full-sector kernel. -/
def coldArcSingletonSmearedTest (b : Box) (m : ℕ) (a : {a : ℝ // 0 < a}) (s : ℝ)
    (g : Torus b.side → ℂ) (p : LabelledEndpoints (b.withParticles (m + 1))) : ℂ :=
  let q := splitLoopEndpoints (b.withParticles (m + 1)) (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ Fin (m + 1)) p
  (interactionKernel (b.withParticles m) (.hardSphere a) s q.1 : ℂ) *
    (g (q.2.1 0) * conj (g (q.2.2 0)))

theorem measurable_coldArcSingletonSmearedTest (b : Box) (m : ℕ) (a : {a : ℝ // 0 < a})
    (s : ℝ) {g : Torus b.side → ℂ} (hg : Measurable g) : Measurable (coldArcSingletonSmearedTest b m a s g) := by
  let E := splitLoopEndpoints (b.withParticles (m + 1)) (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ Fin (m + 1))
  exact ((Complex.continuous_ofReal.measurable.comp (measurable_interactionKernel _ (.hardSphere a) s)).comp
    E.measurable.fst).mul ((hg.comp ((measurable_pi_apply 0).comp E.measurable.snd.fst)).mul
      (Complex.continuous_conj.measurable.comp (hg.comp ((measurable_pi_apply 0).comp E.measurable.snd.snd))))

theorem exists_bound_coldArcSingletonSmearedTest (b : Box) (m : ℕ) (a : {a : ℝ // 0 < a})
    {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M) {g : Torus b.side → ℂ} (hg : ∀ x, ‖g x‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖coldArcSingletonSmearedTest b m a s g p‖ ≤ C := by
  obtain ⟨K, hK, hBound⟩ := interactionKernel_bounded (b.withParticles m) (.hardSphere a) hs
  refine ⟨K * (M * M), by positivity, fun p ↦ ?_⟩
  unfold coldArcSingletonSmearedTest
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg
    (interactionKernel_nonneg _ (.hardSphere a) s _)]
  gcongr
  · exact hBound _
  · exact hg _
  · exact hg _

private theorem joinConfiguration_singleton_eq_merge (b : Box) (m : ℕ)
    (Y : Configuration (b.withParticles m)) (z : Configuration (b.withParticles 1)) :
    joinConfiguration m 1 b.side (Y, z) = mergeSingletonBath b m (Fin.last m) (z 0, Y) := by
  have h := mergeSingletonBath_last_joinConfiguration b m 0 Y z
  have h₀ : joinConfiguration m 0 b.side (Y, Fin.init z) = Y := by
    funext i
    have hi : Fin.castAdd 0 i = i := rfl
    nth_rw 1 [← hi]
    exact Fin.addCases_left i
  simpa only [Nat.add_zero, Fin.last_zero, h₀] using h.symm

set_option maxHeartbeats 2500000 in
private theorem integral_coldArcSingletonSmearedTest_pairing (b : Box) (m : ℕ) (a : {a : ℝ // 0 < a})
    {s : ℝ} (hs : 0 < s) (g : Lp ℂ 2 (volume : Measure (Torus b.side)))
    (g₀ : Torus b.side → ℂ) (hg : Measurable g₀) {M : ℝ} (hM : 0 ≤ M) (hgB : ∀ x, ‖g₀ x‖ ≤ M)
    (hgEq : g =ᵐ[volume] g₀) (i : HardSphereEigenIndex (b.withParticles (m + 1)) a) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    let ψ := hardSphereEigenbasis B a i
    let D := hardSphereBathAnnihilation b m (Fin.last m) a.val g MeasurableSet.univ
    ((m + 1 : ℕ) : ℂ) * (∫ p : LabelledEndpoints B, conj (ψ.val.val p.1) * ψ.val.val p.2 *
      coldArcSingletonSmearedTest b m a s g₀ p ∂EndpointVolume B) =
      ⟪D ψ, hardSphereHeat A a s hs.le (D ψ)⟫_ℂ := by
  intro A B ψ D
  obtain ⟨N, F, hF, hFB, hψ⟩ := exists_bounded_hardSphereEigenvector_representative B a i
  let C := b.withParticles 1
  let μ := (volume : Measure (Configuration A))
  let ν := (volume : Measure (Configuration C))
  let X := Configuration A
  let Z := Configuration C
  let E := splitLoopEndpoints B (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ Fin B.particles)
  let K (p : X × X) := (interactionKernel A (.hardSphere a) s p : ℂ)
  let u (p : X × Z) := conj (g₀ (p.2 0)) * F (joinConfiguration m 1 b.side p)
  let V (Y : X) := ∫ z, u (Y, z) ∂ν
  let d : ℂ := (Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ)
  have hN : 0 ≤ N := (norm_nonneg (F 0)).trans (hFB _)
  have hK : Measurable K := Complex.continuous_ofReal.measurable.comp (measurable_interactionKernel A (.hardSphere a) s)
  have hu : Measurable u := (Complex.continuous_conj.measurable.comp
    (hg.comp ((measurable_pi_apply 0).comp measurable_snd))).mul (hF.comp (joinConfiguration_continuous m 1 b.side).measurable)
  have huB (p : X × Z) : ‖u p‖ ≤ M * N := by
    dsimp only [u]
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hgB _) (hFB _) (norm_nonneg _) hM
  obtain ⟨K₀, hK₀, hKB⟩ := interactionKernel_bounded A (.hardSphere a) hs
  have hKBound (p : X × X) : ‖K p‖ ≤ K₀ := by
    dsimp only [K]
    rw [Complex.norm_real, Real.norm_of_nonneg (interactionKernel_nonneg A (.hardSphere a) s p)]
    exact hKB p
  have hV : D ψ |>.val.val =ᵐ[μ] fun Y ↦ d * V Y := by
    have hSwap := (Measure.measurePreserving_swap (μ := μ) (ν := (volume : Measure (Torus b.side)))).quasiMeasurePreserving
    have hFib := Measure.ae_ae_of_ae_prod
      (hSwap.ae ((measurePreserving_mergeSingletonBath b m (Fin.last m)).quasiMeasurePreserving.ae hψ))
    filter_upwards [hardSphereBathAnnihilation_ae b m (Fin.last m) g MeasurableSet.univ ψ, hFib] with Y hY hFY
    rw [hY, Measure.restrict_univ]
    congr 1
    calc
      _ = ∫ z : Torus b.side, conj (g₀ z) * F (mergeSingletonBath b m (Fin.last m) (z, Y)) := by
        apply integral_congr_ae
        filter_upwards [hgEq, hFY] with z hz hFz
        rw [hz]
        change _ * ψ.val.val (mergeSingletonBath b m (Fin.last m) (z, Y)) = _
        rw [show ψ.val.val (mergeSingletonBath b m (Fin.last m) (z, Y)) = _ from hFz]
        rfl
      _ = _ := by
        let G := fun z : Torus b.side ↦ conj (g₀ z) * F (mergeSingletonBath b m (Fin.last m) (z, Y))
        have hG : Measurable G := (Complex.continuous_conj.measurable.comp hg).mul
          (hF.comp ((measurePreserving_mergeSingletonBath b m (Fin.last m)).measurable.comp
            (measurable_id.prodMk measurable_const)))
        have hPres := measurePreserving_singletonConfiguration_apply C
        calc
          _ = ∫ z : Z, G (z 0) ∂ν := by
            rw [← hPres.map_eq, integral_map hPres.measurable.aemeasurable hG.aestronglyMeasurable]
          _ = _ := by
            apply integral_congr_ae
            refine Eventually.of_forall (fun z ↦ ?_)
            change G (z 0) = conj (g₀ (z 0)) * F (joinConfiguration m 1 b.side (Y, z))
            rw [joinConfiguration_singleton_eq_merge b m Y z]
  have hRepack (p : (X × X) × (Z × Z)) : E.symm p =
      (joinConfiguration m 1 b.side (p.1.1, p.2.1), joinConfiguration m 1 b.side (p.1.2, p.2.2)) := by
    apply E.injective
    rw [E.apply_symm_apply]
    exact (splitLoopEndpoints_joinConfiguration b m 1 p.1 p.2).symm
  have hEndpoint :
      (∫ p : LabelledEndpoints B, conj (F p.1) * F p.2 * coldArcSingletonSmearedTest b m a s g₀ p ∂EndpointVolume B) =
        ∫ q : LabelledEndpoints A, K q * (conj (V q.1) * V q.2) ∂EndpointVolume A := by
    let G := fun p : LabelledEndpoints B ↦ conj (F p.1) * F p.2 * coldArcSingletonSmearedTest b m a s g₀ p
    have hE := measurePreserving_splitLoopEndpoints B (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ Fin B.particles)
    calc
      _ = ∫ p : (X × X) × (Z × Z), G (E.symm p) ∂(μ.prod μ).prod (ν.prod ν) :=
        ((hE.symm E).integral_comp E.symm.measurableEmbedding G).symm
      _ = ∫ p : (X × X) × (Z × Z), K p.1 * (conj (u (p.1.1, p.2.1)) * u (p.1.2, p.2.2))
          ∂(μ.prod μ).prod (ν.prod ν) := by
        apply integral_congr_ae
        refine Eventually.of_forall (fun p ↦ ?_)
        have hEval : coldArcSingletonSmearedTest b m a s g₀ (E.symm p) =
            K p.1 * (g₀ (p.2.1 0) * conj (g₀ (p.2.2 0))) := by
          change K (E (E.symm p)).1 * (g₀ ((E (E.symm p)).2.1 0) * conj (g₀ ((E (E.symm p)).2.2 0))) = _
          rw [E.apply_symm_apply]
        have h₀ := congrArg Prod.fst (hRepack p)
        have h₁ := congrArg Prod.snd (hRepack p)
        simp [G, hEval, h₀, h₁, u]
        ring
      _ = _ := integral_bounded_split_waves μ ν hK hu hu hK₀ (mul_nonneg hM hN) hKBound huB huB
  have hψ₁ := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Configuration B)))
    (ν := (volume : Measure (Configuration B)))).ae hψ
  have hψ₂ := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Configuration B)))
    (ν := (volume : Measure (Configuration B)))).ae hψ
  have hV₁ := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hV
  have hV₂ := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hV
  have hd : conj d = d := Complex.conj_ofReal _
  have hd₂ : d * d = ((m + 1 : ℕ) : ℂ) := by
    change ((Real.sqrt ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * _ = _
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    norm_cast
  calc
    _ = ((m + 1 : ℕ) : ℂ) * (∫ p : LabelledEndpoints B, conj (F p.1) * F p.2 *
        coldArcSingletonSmearedTest b m a s g₀ p ∂EndpointVolume B) := by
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
/-- The one-label physical endpoint test at the complementary duration
has the exact spectral expansion in the bath and full sectors. -/
theorem descFactorial_mul_integral_coldArcSingletonSmearedTest_eq_trace (b : Box) (m : ℕ)
    (a : {a : ℝ // 0 < a}) (T : Temperature) {s : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹)
    (g : Lp ℂ 2 (volume : Measure (Torus b.side))) (g₀ : Torus b.side → ℂ)
    (hg : Measurable g₀) {M : ℝ} (hM : 0 ≤ M) (hgB : ∀ x, ‖g₀ x‖ ≤ M) (hgEq : g =ᵐ[volume] g₀)
    (hA : 0 < partitionFunction (hardSphereEigenenergy (b.withParticles m) a) T)
    (hB : 0 < partitionFunction (hardSphereEigenenergy (b.withParticles (m + 1)) a) T) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    let D := hardSphereBathAnnihilation b m (Fin.last m) a.val g MeasurableSet.univ
    ((m + 1 : ℕ) : ℂ) * (∫ p : LabelledEndpoints B,
      (symmetrizedHeatKernel B (.hardSphere a) (T.val⁻¹ - s) p : ℂ) *
        coldArcSingletonSmearedTest b m a s g₀ p ∂EndpointVolume B) =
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
  let Φ := coldArcSingletonSmearedTest b m a s g₀
  let z (i : HardSphereEigenIndex B a) := (hardSphereEigenvector B a i).val
  let w (i : HardSphereEigenIndex B a) := Real.exp (-t * hardSphereEigenenergy B a i)
  let V (i : HardSphereEigenIndex B a) := ∫ p : LabelledEndpoints B, conj (z i p.1) * z i p.2 * Φ p ∂EndpointVolume B
  let G := bufferedSpectralEntry (hardSphereEigenbasis A a) (hardSphereEigenbasis B a)
    (boltzmannWeight (hardSphereEigenenergy A a) T) (boltzmannWeight (hardSphereEigenenergy B a) T) D D r
  let n : ℂ := (m + 1 : ℕ)
  obtain ⟨C, hC, hΦ⟩ := exists_bound_coldArcSingletonSmearedTest b m a hs hM hgB
  have hHalf := half_pos ht
  have hTest := integral_symmetrizedHardSphereKernel_eq_tsum B a hHalf hHalf hC
    (measurable_coldArcSingletonSmearedTest b m a s hg) hΦ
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
    integral_coldArcSingletonSmearedTest_pairing b m a hs g g₀ hg hM hgB hgEq i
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
