import BoseEinstein.MarkedHeatAnnihilationProduct

/-! # Consecutive annihilations smeared by independently chosen waves -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal

noncomputable section

/-- Remove the distinguished particles at the last coordinates in order.
This uses the physical hard-sphere annihilator at every intermediate sector. -/
def hardSphereSmearedAnnihilationProduct (b : Box) (a : ℝ) (m : ℕ) :
    (k : ℕ) → (Fin k → Lp ℂ 2 (volume : Measure (Torus b.side))) →
      HardSphereL2 (b.withParticles (m + k)) a →L[ℂ] HardSphereL2 (b.withParticles m) a
  | 0, _ => ContinuousLinearMap.id ℂ _
  | k + 1, g =>
      (hardSphereSmearedAnnihilationProduct b a m k (fun i ↦ g i.castSucc)).comp
        (hardSphereBathAnnihilation b (m + k) (Fin.last (m + k)) a (g (Fin.last k)) MeasurableSet.univ)

private def smearedLastIntegral (b : Box) (n : ℕ) (g : Torus b.side → ℂ)
    (F : Configuration (b.withParticles (n + 1)) → ℂ) (Y : Configuration (b.withParticles n)) : ℂ :=
  (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) *
    ∫ x, conj (g x) * F (mergeSingletonBath b n (Fin.last n) (x, Y))

private theorem measurable_smearedLastIntegral (b : Box) (n : ℕ) {g : Torus b.side → ℂ}
    {F : Configuration (b.withParticles (n + 1)) → ℂ} (hg : Measurable g) (hF : Measurable F) :
    Measurable (smearedLastIntegral b n g F) := by
  unfold smearedLastIntegral
  let μ := (volume : Measure (Torus b.side))
  have hJ := (measurePreserving_mergeSingletonBath b n (Fin.last n)).measurable
  have hU : Measurable (fun p : Configuration (b.withParticles n) × Torus b.side ↦
      conj (g p.2) * F (mergeSingletonBath b n (Fin.last n) (p.2, p.1))) :=
    ((Complex.continuous_conj.measurable.comp hg).comp measurable_snd).mul
      (hF.comp (hJ.comp measurable_swap))
  exact (hU.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.const_mul _

private theorem norm_smearedLastIntegral_le (b : Box) (n : ℕ) {g : Torus b.side → ℂ}
    {F : Configuration (b.withParticles (n + 1)) → ℂ} {M N : ℝ}
    (hM : 0 ≤ M) (hG : ∀ x, ‖g x‖ ≤ M) (hF : ∀ X, ‖F X‖ ≤ N)
    (Y : Configuration (b.withParticles n)) :
    ‖smearedLastIntegral b n g F Y‖ ≤
      Real.sqrt ((n + 1 : ℕ) : ℝ) * (M * N * (volume : Measure (Torus b.side)).real univ) := by
  unfold smearedLastIntegral
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have h : ∀ x, ‖conj (g x) * F (mergeSingletonBath b n (Fin.last n) (x, Y))‖ ≤ M * N := by
    intro x
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hG x) (hF _) (norm_nonneg _) hM
  exact norm_integral_le_of_norm_le_const (μ := (volume : Measure (Torus b.side))) (Eventually.of_forall h)

private theorem hardSphereBathAnnihilation_ae_smearedLastIntegral (b : Box) (a : ℝ) (n : ℕ)
    (g : Lp ℂ 2 (volume : Measure (Torus b.side))) {g₀ : Torus b.side → ℂ}
    (ψ : HardSphereL2 (b.withParticles (n + 1)) a)
    {F : Configuration (b.withParticles (n + 1)) → ℂ}
    (hg : g =ᵐ[volume] g₀) (hF : ψ.val.val =ᵐ[volume] F) :
    (hardSphereBathAnnihilation b n (Fin.last n) a g MeasurableSet.univ ψ).val.val =ᵐ[volume]
      smearedLastIntegral b n g₀ F := by
  let μ := (volume : Measure (Configuration (b.withParticles n)))
  let ν := (volume : Measure (Torus b.side))
  have hSwap := (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving
  have hFib := Measure.ae_ae_of_ae_prod
    (hSwap.ae ((measurePreserving_mergeSingletonBath b n (Fin.last n)).quasiMeasurePreserving.ae hF))
  filter_upwards [hardSphereBathAnnihilation_ae b n (Fin.last n) g MeasurableSet.univ ψ, hFib] with Y hY hFY
  rw [hY, smearedLastIntegral, Measure.restrict_univ]
  congr 1
  apply integral_congr_ae
  filter_upwards [hg, hFY] with x hx hFx
  rw [hx]
  rw [show ψ.val.val (mergeSingletonBath b n (Fin.last n) (x, Y)) = _ from hFx]
  rfl

set_option maxHeartbeats 1500000 in
private theorem integral_smearedLastIntegral (b : Box) (m k : ℕ)
    (g : Fin (k + 1) → Torus b.side → ℂ) (hg : ∀ i, Measurable (g i))
    {M : ℝ} (hM : 0 ≤ M) (hG : ∀ i x, ‖g i x‖ ≤ M)
    {F : Configuration (b.withParticles (m + (k + 1))) → ℂ}
    (hF : Measurable F) {N : ℝ} (hB : ∀ X, ‖F X‖ ≤ N)
    (Y : Configuration (b.withParticles m)) :
    (∫ z : Configuration (b.withParticles k), (∏ i : Fin k, conj (g i.castSucc (z i))) *
      smearedLastIntegral b (m + k) (g (Fin.last k)) F (joinConfiguration m k b.side (Y, z))) =
      (Real.sqrt ((m + k + 1 : ℕ) : ℝ) : ℂ) *
        ∫ z : Configuration (b.withParticles (k + 1)), (∏ i, conj (g i (z i))) *
          F (joinConfiguration m (k + 1) b.side (Y, z)) := by
  let A := Configuration (b.withParticles k)
  let μ := (volume : Measure (Torus b.side))
  let ν := (volume : Measure A)
  let c : ℂ := Real.sqrt ((m + k + 1 : ℕ) : ℝ)
  let P (p : Torus b.side × A) := mergeSingletonBath b (m + k) (Fin.last (m + k))
    (p.1, joinConfiguration m k b.side (Y, p.2))
  let q (z : A) := ∏ i : Fin k, conj (g i.castSucc (z i))
  let G (p : Torus b.side × A) := q p.2 * (conj (g (Fin.last k) p.1) * F (P p))
  have hP : Measurable P := (measurePreserving_mergeSingletonBath b (m + k) (Fin.last (m + k))).measurable.comp
    (measurable_fst.prodMk ((joinConfiguration_continuous m k b.side).measurable.comp
      (measurable_const.prodMk measurable_snd)))
  have hq : Measurable q := Finset.measurable_fun_prod _ fun i _ ↦
    Complex.continuous_conj.measurable.comp ((hg i.castSucc).comp (measurable_pi_apply i))
  have hGm : Measurable G := (hq.comp measurable_snd).mul
    (((Complex.continuous_conj.measurable.comp (hg (Fin.last k))).comp measurable_fst).mul (hF.comp hP))
  have hGI : Integrable G (μ.prod ν) := by
    apply (integrable_const (M ^ k * (M * N))).mono' hGm.aestronglyMeasurable
    refine Eventually.of_forall (fun p ↦ ?_)
    dsimp only [G]
    rw [norm_mul, norm_mul, Complex.norm_conj]
    refine mul_le_mul ?_ (mul_le_mul (hG _ _) (hB _) (norm_nonneg _) hM)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (pow_nonneg hM _)
    dsimp only [q]
    rw [norm_prod, ← show (∏ _ : Fin k, M) = M ^ k by simp]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ by rw [Complex.norm_conj]; exact hG _ _)
  let E (z : Configuration (b.withParticles (k + 1))) := (z (Fin.last k), Fin.init z)
  have hE : MeasurePreserving E volume (μ.prod ν) := measurePreserving_markedLast_split b k
  calc
    _ = c * ∫ z, ∫ w, G (w, z) ∂μ ∂ν := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall (fun z ↦ ?_)
      change q z * (c * ∫ w, conj (g (Fin.last k) w) * F (P (w, z)) ∂μ) =
        c * ∫ w, q z * (conj (g (Fin.last k) w) * F (P (w, z))) ∂μ
      rw [integral_const_mul, mul_left_comm]
    _ = c * ∫ p, G p ∂μ.prod ν := by rw [integral_prod_symm G hGI]
    _ = c * ∫ z, G (E z) := by
      rw [← hE.map_eq, integral_map hE.measurable.aemeasurable hGm.aestronglyMeasurable]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      refine Eventually.of_forall (fun z ↦ ?_)
      change (∏ i : Fin k, conj (g i.castSucc (Fin.init z i))) *
        (conj (g (Fin.last k) (z (Fin.last k))) *
          F (mergeSingletonBath b (m + k) (Fin.last (m + k))
            (z (Fin.last k), joinConfiguration m k b.side (Y, Fin.init z)))) =
        (∏ i, conj (g i (z i))) * F (joinConfiguration m (k + 1) b.side (Y, z))
      rw [mergeSingletonBath_last_joinConfiguration b m k, Fin.prod_univ_castSucc, mul_assoc]
      rfl

set_option maxHeartbeats 1600000 in
/-- The actual hard-sphere operator product is the joint contraction
against the product of the smearing waves. The coefficient is the square
root of the ordered factorial count. -/
theorem hardSphereSmearedAnnihilationProduct_ae_of_bounded (b : Box) (a : ℝ) (m : ℕ)
    (k : ℕ) :
    ∀ (g : Fin k → Lp ℂ 2 (volume : Measure (Torus b.side)))
      (g₀ : Fin k → Torus b.side → ℂ) (M : ℝ), 0 ≤ M → (∀ i, Measurable (g₀ i)) →
      (∀ i x, ‖g₀ i x‖ ≤ M) → (∀ i, g i =ᵐ[volume] g₀ i) →
      ∀ (ψ : HardSphereL2 (b.withParticles (m + k)) a)
        (F : Configuration (b.withParticles (m + k)) → ℂ) (N : ℝ),
      0 ≤ N → Measurable F → (∀ X, ‖F X‖ ≤ N) → ψ.val.val =ᵐ[volume] F →
      (hardSphereSmearedAnnihilationProduct b a m k g ψ).val.val =ᵐ[volume]
        fun Y ↦ (Real.sqrt ((m + k).descFactorial k : ℝ) : ℂ) *
          ∫ z : Configuration (b.withParticles k), (∏ i, conj (g₀ i (z i))) *
            F (joinConfiguration m k b.side (Y, z)) := by
  induction k with
  | zero =>
    intro g g₀ M hM hg hG hgEq ψ F N hN hF hB hψ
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
      Fin.prod_univ_zero, hJ, integral_const, measureReal_def, hV, ENNReal.toReal_one, one_smul]
  | succ k ih =>
    intro g g₀ M hM hg hG hgEq ψ F N hN hF hB hψ
    let f := hardSphereBathAnnihilation b (m + k) (Fin.last (m + k)) a (g (Fin.last k)) MeasurableSet.univ ψ
    let G := smearedLastIntegral b (m + k) (g₀ (Fin.last k)) F
    have hGm : Measurable G := measurable_smearedLastIntegral b (m + k) (hg _) hF
    let C := Real.sqrt ((m + k + 1 : ℕ) : ℝ) * (M * N * (volume : Measure (Torus b.side)).real univ)
    have hC : 0 ≤ C := by
      dsimp only [C]
      exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg hM hN) ENNReal.toReal_nonneg)
    have hGB (Y : Configuration (b.withParticles (m + k))) : ‖G Y‖ ≤ C :=
      norm_smearedLastIntegral_le b (m + k) hM (hG _) hB Y
    have hf : f.val.val =ᵐ[volume] G := hardSphereBathAnnihilation_ae_smearedLastIntegral b a (m + k)
      (g (Fin.last k)) ψ (hgEq _) hψ
    have h := ih (fun i ↦ g i.castSucc) (fun i ↦ g₀ i.castSucc) M hM (fun i ↦ hg i.castSucc)
      (fun i ↦ hG i.castSucc) (fun i ↦ hgEq i.castSucc) f G C hC hGm hGB hf
    filter_upwards [h] with Y hY
    change (hardSphereSmearedAnnihilationProduct b a m k (fun i ↦ g i.castSucc) f).val.val Y = _
    rw [hY]
    rw [integral_smearedLastIntegral b m k g₀ hg hM hG hF hB Y,
      sqrt_markedDescFactorial_succ m k, Complex.ofReal_mul, mul_assoc]

end
end BoseEinstein
