import BoseEinstein.MarkedLastAnnihilation

/-!
# The joint heat-packet integral for consecutive annihilations
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1450000 in
private theorem integral_markedHeatWave_splitLast (b : Box) (m k : ℕ) {t : ℝ} (ht : 0 < t)
    (x : Configuration (b.withParticles (k + 1)))
    {F : Configuration (b.withParticles (m + (k + 1))) → ℂ} (hF : Measurable F)
    {M : ℝ} (hM : ∀ X, ‖F X‖ ≤ M) (Y : Configuration (b.withParticles m)) :
    (∫ z : Configuration (b.withParticles k), freeMarkedHeatWave (b.withParticles k) t (Fin.init x) z *
      markedLastHeatIntegral b (m + k) t (x (Fin.last k)) F (joinConfiguration m k b.side (Y, z))) =
      (Real.sqrt ((m + k + 1 : ℕ) : ℝ) : ℂ) *
        ∫ z : Configuration (b.withParticles (k + 1)), freeMarkedHeatWave (b.withParticles (k + 1)) t x z *
          F (joinConfiguration m (k + 1) b.side (Y, z)) := by
  let A := Configuration (b.withParticles k)
  let μ := (volume : Measure (Torus b.side))
  let ν := (volume : Measure A)
  let K := freeTorusHeatKernel b.side t (x (Fin.last k))
  let q := freeMarkedHeatWave (b.withParticles k) t (Fin.init x)
  let c : ℂ := Real.sqrt ((m + k + 1 : ℕ) : ℝ)
  let P (r : Torus b.side × A) := mergeSingletonBath b (m + k) (Fin.last (m + k))
    (r.1, joinConfiguration m k b.side (Y, r.2))
  let G (r : Torus b.side × A) := q r.2 * (((K r.1).toReal : ℂ) * F (P r))
  have hK : Measurable K := measurable_freeTorusHeatKernel_right b.side t (x (Fin.last k))
  have hKI : Integrable (fun z ↦ (K z).toReal) μ :=
    integrable_freeTorusHeatKernel_toReal b.side ht (x (Fin.last k))
  let Q (p : LabelledEndpoints (b.withParticles k)) := freeMarkedHeatWave (b.withParticles k) t p.1 p.2
  have hQ : Measurable Q := measurable_freeMarkedHeatWave (b.withParticles k) t
  have hPair : Measurable (fun z : A ↦ (Fin.init x, z)) := measurable_const.prodMk measurable_id
  have hq : Measurable q := by
    change Measurable (Q ∘ (fun z : A ↦ (Fin.init x, z)))
    exact hQ.comp hPair
  have hJoin : Measurable (fun p : Torus b.side × A ↦ (Y, p.2)) :=
    measurable_const.prodMk measurable_snd
  have hP : Measurable P := (measurePreserving_mergeSingletonBath b (m + k) (Fin.last (m + k))).measurable.comp
    (measurable_fst.prodMk ((joinConfiguration_continuous m k b.side).measurable.comp hJoin))
  have hG : Measurable G := (hq.comp measurable_snd).mul
    ((Complex.continuous_ofReal.measurable.comp (hK.ennreal_toReal.comp measurable_fst)).mul (hF.comp hP))
  obtain ⟨R, hR, hqB⟩ := freeMarkedHeatWave_bounded (b.withParticles k) ht
  have hGI : Integrable G (μ.prod ν) := by
    apply ((hKI.comp_fst ν).const_mul (R * M)).mono' hG.aestronglyMeasurable
    refine Eventually.of_forall (fun r ↦ ?_)
    change ‖q r.2 * (((K r.1).toReal : ℂ) * F (P r))‖ ≤ (R * M) * (K r.1).toReal
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    calc
      _ ≤ R * ((K r.1).toReal * M) := mul_le_mul (hqB _ _) (mul_le_mul_of_nonneg_left (hM _)
        ENNReal.toReal_nonneg) (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) hR
      _ = _ := by ring
  let E (z : Configuration (b.withParticles (k + 1))) := (z (Fin.last k), Fin.init z)
  have hE : MeasurePreserving E volume (μ.prod ν) := measurePreserving_markedLast_split b k
  calc
    _ = c * ∫ z, ∫ w, G (w, z) ∂μ ∂ν := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall (fun z ↦ ?_)
      change q z * (c * ∫ w, ((K w).toReal : ℂ) * F (P (w, z)) ∂μ) =
        c * ∫ w, q z * (((K w).toReal : ℂ) * F (P (w, z))) ∂μ
      rw [integral_const_mul, mul_left_comm]
    _ = c * ∫ r, G r ∂μ.prod ν := by
      rw [integral_prod_symm G hGI]
    _ = c * ∫ z, G (E z) := by
      rw [← hE.map_eq, integral_map hE.measurable.aemeasurable hG.aestronglyMeasurable]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      refine Eventually.of_forall (fun z ↦ ?_)
      change freeMarkedHeatWave (b.withParticles k) t (Fin.init x) (Fin.init z) *
        (((freeTorusHeatKernel b.side t (x (Fin.last k)) (z (Fin.last k))).toReal : ℂ) *
          F (mergeSingletonBath b (m + k) (Fin.last (m + k))
            (z (Fin.last k), joinConfiguration m k b.side (Y, Fin.init z)))) =
        freeMarkedHeatWave (b.withParticles (k + 1)) t x z * F (joinConfiguration m (k + 1) b.side (Y, z))
      rw [mergeSingletonBath_last_joinConfiguration b m k, freeMarkedHeatWave_split_last b t k x z, mul_assoc]

set_option maxHeartbeats 1650000 in
/-- Consecutive heat-packet annihilations give a single integral over the
marked coordinates with the square root of the falling factorial. -/
theorem hardSphereHeatAnnihilationProduct_ae_of_bounded (b : Box) (a : ℝ) (m : ℕ)
    {t : ℝ} (ht : 0 < t) (hL : 1 ≤ b.side.val) :
    ∀ (k : ℕ) (x : Configuration (b.withParticles k)) (ψ : HardSphereL2 (b.withParticles (m + k)) a)
      (F : Configuration (b.withParticles (m + k)) → ℂ) (M : ℝ),
      Measurable F → (∀ X, ‖F X‖ ≤ M) → ψ.val.val =ᵐ[volume] F →
      (hardSphereHeatAnnihilationProduct b a m ht hL k x ψ).val.val =ᵐ[volume]
        fun Y ↦ (Real.sqrt ((m + k).descFactorial k : ℝ) : ℂ) *
          ∫ z : Configuration (b.withParticles k), freeMarkedHeatWave (b.withParticles k) t x z *
            F (joinConfiguration m k b.side (Y, z)) := by
  intro k
  induction k with
  | zero =>
    intro x ψ F M hF hM hψ
    have hV : (volume : Measure (Configuration (b.withParticles 0))) univ = 1 := by
      simp only [configuration_volume_univ, Box.withParticles, pow_zero, ENNReal.ofReal_one]
    have hJ (Y : Configuration (b.withParticles m)) (z : Configuration (b.withParticles 0)) :
        joinConfiguration m 0 b.side (Y, z) = Y := by
      funext i
      have hi : Fin.castAdd 0 i = i := rfl
      rw [← hi, joinConfiguration, Fin.addCases_left]
      rfl
    filter_upwards [hψ] with Y hY
    change ψ.val.val Y = _
    rw [hY]
    simp only [Nat.descFactorial_zero, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_mul,
      freeMarkedHeatWave, Fin.prod_univ_zero, hJ, integral_const, measureReal_def, hV, ENNReal.toReal_one,
      one_smul]
  | succ k ih =>
    intro x ψ F M hF hM hψ
    let g := hardSphereBathAnnihilation b (m + k) (Fin.last (m + k)) a
      (freeHeatPacket b.side ht hL (x (Fin.last k))) MeasurableSet.univ ψ
    let G := markedLastHeatIntegral b (m + k) t (x (Fin.last k)) F
    have hG : Measurable G := measurable_markedLastHeatIntegral b (m + k) t _ hF
    have hB (Y : Configuration (b.withParticles (m + k))) :
        ‖G Y‖ ≤ Real.sqrt ((m + k + 1 : ℕ) : ℝ) * M := norm_markedLastHeatIntegral_le b (m + k) ht _ hM Y
    have hg : g.val.val =ᵐ[volume] G := hardSphereHeatAnnihilation_last_ae b (m + k) a ht hL _ ψ hψ
    have h := ih (Fin.init x) g G _ hG hB hg
    filter_upwards [h] with Y hY
    change (hardSphereHeatAnnihilationProduct b a m ht hL k (Fin.init x) g).val.val Y = _
    rw [hY]
    change (Real.sqrt ((m + k).descFactorial k : ℝ) : ℂ) *
      (∫ z : Configuration (b.withParticles k), freeMarkedHeatWave (b.withParticles k) t (Fin.init x) z *
        G (joinConfiguration m k b.side (Y, z))) = _
    rw [integral_markedHeatWave_splitLast b m k ht x hF hM Y,
      sqrt_markedDescFactorial_succ m k, Complex.ofReal_mul, mul_assoc]

end
end BoseEinstein
