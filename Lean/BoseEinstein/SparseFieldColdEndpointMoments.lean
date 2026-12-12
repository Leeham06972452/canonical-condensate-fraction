import BoseEinstein.SparseFieldColdPhysicalAffine
import BoseEinstein.CanonicalColdSingletonAffineHeat
import BoseEinstein.ColdNativeTerminalDiameter

/-! Pointwise normal and anti-normal cut readouts for the tilted thermal trace. -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

open private ofReal_norm_integral_weighted_sq_le lintegral_coldOrderedPositionWeight
  from BoseEinstein.CanonicalColdNormalHeat
open private coldOrderedPositionWeight_singleton_eq_cutFieldSum from BoseEinstein.ColdNativeTerminalDiameter

noncomputable section

set_option maxHeartbeats 2600000 in
/-- The normal singleton trace is bounded by the first spatial marginal with one copy of the
same nonnegative wave and its torus mass. -/
theorem hardSphereBathAnnihilation_norm_sq_le_cutField (b : Box) (m : ℕ) (a : {a : ℝ // 0 < a})
    (u : Lp ℂ 2 (volume : Measure (Torus b.side))) {g : Torus b.side → ℝ}
    (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x) (hgEq : u =ᵐ[volume] fun x ↦ (g x : ℂ))
    (ψ : HardSphereL2 (b.withParticles (m + 1)) a.val) :
    let B := b.withParticles (m + 1)
    let D := hardSphereBathAnnihilation b m (Fin.last m) a.val u MeasurableSet.univ
    ENNReal.ofReal (‖D ψ‖ ^ 2) ≤
      (∫⁻ x, ENNReal.ofReal (g x)) *
        ∫⁻ X : Configuration B, ENNReal.ofReal (cutFieldSum B g X) * ENNReal.ofReal (‖ψ.val.val X‖ ^ 2) := by
  intro B D
  let A := b.withParticles m
  let ν := (volume : Measure (Torus b.side))
  let μ := (volume : Measure (Configuration A))
  let merge := mergeSingletonBath b m (Fin.last m)
  let L (p : Torus b.side × Configuration A) := ENNReal.ofReal (g p.1) *
    ENNReal.ofReal (‖ψ.val.val (merge p)‖ ^ 2)
  let c : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (g x)
  let n : ℝ≥0∞ := ((m + 1 : ℕ) : ℝ≥0∞)
  have hMerge := measurePreserving_mergeSingletonBath b m (Fin.last m)
  have hMeas : Measurable ψ.val.val := (Lp.stronglyMeasurable _).measurable
  have hQ (Y : Configuration A) : Measurable fun x ↦ ψ.val.val (merge (x, Y)) :=
    hMeas.comp (hMerge.measurable.comp (measurable_id.prodMk measurable_const))
  have hL : Measurable L := (hg.ennreal_ofReal.comp measurable_fst).mul
    (((hMeas.comp hMerge.measurable).norm.pow_const 2).ennreal_ofReal)
  have hOut : ∀ᵐ Y ∂μ, ENNReal.ofReal (‖(D ψ).val.val Y‖ ^ 2) ≤ n * (c * ∫⁻ x, L (x, Y) ∂ν) := by
    filter_upwards [hardSphereBathAnnihilation_ae b m (Fin.last m) u MeasurableSet.univ ψ] with Y hY
    change (D ψ).val.val Y = _ at hY
    rw [hY, Measure.restrict_univ]
    have hInt : (∫ x, conj (u x) * ψ.val.val (merge (x, Y)) ∂ν) =
        ∫ x, (g x : ℂ) * ψ.val.val (merge (x, Y)) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hgEq] with x hx
      rw [hx, Complex.conj_ofReal]
    rw [hInt, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact mul_le_mul' le_rfl (ofReal_norm_integral_weighted_sq_le ν hg hg₀ (hQ Y))
  change ENNReal.ofReal (‖(D ψ).val.val‖ ^ 2) ≤ _
  rw [← lintegral_ofReal_sq_norm_Lp]
  refine (lintegral_mono_ae hOut).trans_eq ?_
  let root : Fin 1 ↪ Fin B.particles := ⟨fun _ ↦ Fin.last m, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hField := lintegral_coldOrderedPositionWeight B hg hg₀ ψ.val.val
    ((mem_bosonicSubmodule B ψ.val.val).mp ψ.val.property) root
  simp_rw [coldOrderedPositionWeight_singleton_eq_cutFieldSum B g] at hField
  simp only [Fin.prod_univ_one, Nat.descFactorial_one] at hField
  change _ = n * ∫⁻ X : Configuration B,
    ENNReal.ofReal (g (X (Fin.last m))) * ENNReal.ofReal (‖ψ.val.val X‖ ^ 2) at hField
  have hRoot : Measurable (fun X : Configuration B ↦
      ENNReal.ofReal (g (X (Fin.last m))) * ENNReal.ofReal (‖ψ.val.val X‖ ^ 2)) :=
    (hg.ennreal_ofReal.comp (measurable_pi_apply (Fin.last m))).mul ((hMeas.norm.pow_const 2).ennreal_ofReal)
  have hPull : (∫⁻ p, L p ∂ν.prod μ) = ∫⁻ X : Configuration B,
      ENNReal.ofReal (g (X (Fin.last m))) * ENNReal.ofReal (‖ψ.val.val X‖ ^ 2) := by
    rw [← hMerge.lintegral_comp hRoot]
    apply lintegral_congr
    rintro ⟨x, Y⟩
    change ENNReal.ofReal (g x) * _ = ENNReal.ofReal (g (mergeSingletonBath b m (Fin.last m) (x, Y) (Fin.last m))) * _
    rw [mergeSingletonBath_root]
  have hL' : Measurable (fun Y : Configuration A ↦ ∫⁻ x, L (x, Y) ∂ν) := hL.lintegral_prod_left'
  rw [lintegral_const_mul _ (hL'.const_mul c), lintegral_const_mul _ hL',
    ← lintegral_prod_symm' _ hL, hPull]
  rw [mul_left_comm n c, ← hField]

set_option maxHeartbeats 1600000 in
private theorem exists_bounded_pointwiseSymmetric_of_hardSphere (b : Box) (a : {a : ℝ // 0 < a})
    (ψ : HardSphereL2 b a.val) {C : ℝ} {G : Configuration b → ℂ}
    (hG : Measurable G) (hGB : ∀ X, ‖G X‖ ≤ C) (hGEq : ψ.val.val =ᵐ[volume] G) :
    ∃ F : Configuration b → ℂ, 0 ≤ C ∧ Measurable F ∧
      (∀ X, ‖F X‖ ≤ C) ∧ (ψ.val.val =ᵐ[volume] F) ∧
      (∀ τ X, F (relabelConfiguration b τ X) = F X) := by
  let u := ψ.val.val
  let d := (b.particles.factorial : ℂ)
  let F (X : Configuration b) := d⁻¹ *
    ∑ σ : Equiv.Perm (Fin b.particles), G (relabelConfiguration b σ X)
  have hC : 0 ≤ C := (norm_nonneg (G 0)).trans (hGB 0)
  have hF : Measurable F :=
    (Finset.measurable_fun_sum _ fun σ _ ↦ hG.comp (relabelConfiguration b σ).measurable).const_mul _
  have hd : (b.particles.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd' : d ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hNorm (X : Configuration b) : ‖F X‖ ≤ C := by
    unfold F
    rw [norm_mul, norm_inv, show ‖d‖ = (b.particles.factorial : ℝ) from Complex.norm_natCast _]
    calc
      _ ≤ (b.particles.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin b.particles),
          ‖G (relabelConfiguration b σ X)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ (b.particles.factorial : ℝ)⁻¹ * ∑ _ : Equiv.Perm (Fin b.particles), C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hGB _) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  have hBos := (mem_bosonicSubmodule b u).mp ψ.val.property
  have hAgree (σ : Equiv.Perm (Fin b.particles)) :
      ∀ᵐ X ∂(volume : Measure (Configuration b)), G (relabelConfiguration b σ X) = u X := by
    filter_upwards [(measurePreserving_relabelConfiguration b σ).quasiMeasurePreserving.ae hGEq, hBos σ]
      with X hG' hU
    have hEq : (fun i ↦ X (σ i)) = relabelConfiguration b σ X :=
      (funext (relabelConfiguration_apply b σ X)).symm
    exact hG'.symm.trans (show u (relabelConfiguration b σ X) = u X from hEq ▸ hU)
  refine ⟨F, hC, hF, hNorm, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hAgree] with X hX
    change u X = F X
    simp only [F, hX, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    exact (show d⁻¹ * (d * u X) = u X by rw [← mul_assoc, inv_mul_cancel₀ hd', one_mul]).symm
  · intro τ X
    have hRelabel (σ : Equiv.Perm (Fin b.particles)) :
        relabelConfiguration b σ (relabelConfiguration b τ X) = relabelConfiguration b (τ * σ) X := by
      funext i
      simp only [relabelConfiguration_apply, Equiv.Perm.mul_apply]
    unfold F
    simp only [hRelabel]
    exact congrArg (d⁻¹ * ·) (Equiv.sum_comp (Equiv.mulLeft τ) (fun σ ↦ G (relabelConfiguration b σ X)))

set_option maxHeartbeats 8200000 in
set_option synthInstance.maxHeartbeats 240000 in
/-- The compressed hard-sphere creator has the single ring and single cut marginal bounds. -/
theorem hardSphereBathAnnihilation_adjoint_norm_sq_le_ring_add_cutField
    (b : Box) (m : ℕ) (a : {a : ℝ // 0 < a}) (u : Lp ℂ 2 (volume : Measure (Torus b.side)))
    {g : Torus b.side → ℝ} (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x)
    {M : ℝ} (hM : 0 ≤ M) (hgB : ∀ x, g x ≤ M) (hgEq : u =ᵐ[volume] fun x ↦ (g x : ℂ))
    (ψ : HardSphereL2 (b.withParticles m) a.val) {G : Configuration (b.withParticles m) → ℂ}
    (hG : Measurable G) {N : ℝ} (hGB : ∀ X, ‖G X‖ ≤ N) (hGEq : ψ.val.val =ᵐ[volume] G) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    letI := completeSpace_hardSphereSector A a.val
    letI := completeSpace_hardSphereSector B a.val
    let D : HardSphereL2 B a.val →L[ℂ] HardSphereL2 A a.val :=
      hardSphereBathAnnihilation b m (Fin.last m) a.val u MeasurableSet.univ
    let D' := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HardSphereL2 B a.val) (F := HardSphereL2 A a.val) D
    ENNReal.ofReal (‖D' ψ‖ ^ 2) ≤ (∫⁻ x, ENNReal.ofReal (g x ^ 2)) * ENNReal.ofReal (‖ψ‖ ^ 2) +
      (∫⁻ x, ENNReal.ofReal (g x)) * ∫⁻ X : Configuration A,
        ENNReal.ofReal (cutFieldSum A g X) * ENNReal.ofReal (‖ψ.val.val X‖ ^ 2) := by
  intro A B D D'
  have : CompleteSpace (HardSphereL2 A a.val) := completeSpace_hardSphereSector A a.val
  have : CompleteSpace (HardSphereL2 B a.val) := completeSpace_hardSphereSector B a.val
  obtain ⟨F, hN, hF, hFB, hFEq, hSym⟩ := exists_bounded_pointwiseSymmetric_of_hardSphere A a ψ hG hGB hGEq
  have hAdj := singletonCreation_adjoint_norm_sq_le_ring_add_strings b m a u hg hg₀ hM hgB hgEq
    ψ F hF hN hFB hFEq hSym
  dsimp only at hAdj
  have hProd : hardSphereSmearedAnnihilationProduct b a.val m 1 (fun _ ↦ u) = D := by
    simp only [hardSphereSmearedAnnihilationProduct, ContinuousLinearMap.id_comp, D]
    rfl
  rw [hProd] at hAdj
  have hFNorm : (∫ X : Configuration A, ‖F X‖ ^ 2) = ‖ψ‖ ^ 2 := by
    rw [← integral_congr_ae (hFEq.mono (fun _ h ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) h)),
      ← OAI.IndicatorStrong.norm_sq_integral]
    rfl
  have hS (j : Fin m) :
      (∫ X : Configuration A, g (X j) * ‖F X‖ ^ 2) = ∫ X, g (X j) * ‖ψ.val.val X‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hFEq] with X hX
    rw [hX]
  rw [hFNorm] at hAdj
  have hSum : (∑ j : Fin m, (∫ x, g x) * ∫ X : Configuration A, g (X j) * ‖F X‖ ^ 2) =
      ∑ j : Fin m, (∫ x, g x) * ∫ X : Configuration A, g (X j) * ‖ψ.val.val X‖ ^ 2 :=
    Finset.sum_congr rfl (fun j _ ↦ congrArg ((∫ x, g x) * ·) (hS j))
  have hAdj' := hAdj.trans_eq (congrArg (((∫ x, g x ^ 2) * ‖ψ‖ ^ 2) + ·) hSum)
  refine (ENNReal.ofReal_le_ofReal hAdj').trans_eq ?_
  have hgI : Integrable g (volume : Measure (Torus b.side)) := Integrable.of_bound hg.aestronglyMeasurable M
    (Eventually.of_forall (fun x ↦ by rw [Real.norm_of_nonneg (hg₀ x)]; exact hgB x))
  have hgI2 : Integrable (fun x ↦ g x ^ 2) (volume : Measure (Torus b.side)) :=
    Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable (M ^ 2)
    (Eventually.of_forall (fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hg₀ x) (hgB x) 2))
  have hN₀ : 0 ≤ ∫ x, g x := integral_nonneg hg₀
  have hI (j : Fin m) := integrable_weighted_norm_sq (fun X : Configuration A ↦ g (X j))
    (hg.comp (measurable_pi_apply j)) (fun X ↦ hg₀ (X j)) (fun X ↦ hgB (X j)) ψ.val.val
  have hI₀ (j : Fin m) : 0 ≤ ∫ X : Configuration A, g (X j) * ‖ψ.val.val X‖ ^ 2 :=
    integral_nonneg (fun X ↦ mul_nonneg (hg₀ (X j)) (sq_nonneg _))
  rw [ENNReal.ofReal_add (mul_nonneg (integral_nonneg (fun _ ↦ sq_nonneg _)) (sq_nonneg _))
      (Finset.sum_nonneg (fun j _ ↦ mul_nonneg hN₀ (hI₀ j))),
    ENNReal.ofReal_mul (integral_nonneg (fun _ ↦ sq_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal hgI2 (Eventually.of_forall (fun _ ↦ sq_nonneg _)),
    ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg hN₀ (hI₀ j))]
  congr 1
  simp_rw [ENNReal.ofReal_mul hN₀, ← Finset.mul_sum,
    ofReal_integral_eq_lintegral_ofReal hgI (Eventually.of_forall hg₀)]
  refine congrArg ((∫⁻ x, ENNReal.ofReal (g x)) * ·) ?_
  have hRow (j : Fin m) : ENNReal.ofReal (∫ X : Configuration A, g (X j) * ‖ψ.val.val X‖ ^ 2) =
      ∫⁻ X : Configuration A, ENNReal.ofReal (g (X j)) * ENNReal.ofReal (‖ψ.val.val X‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hI j) (Eventually.of_forall (fun X ↦ mul_nonneg (hg₀ (X j)) (sq_nonneg _)))]
    exact lintegral_congr (fun X ↦ ENNReal.ofReal_mul (hg₀ (X j)))
  have hMeas (j : Fin m) : Measurable (fun X : Configuration A ↦
      ENNReal.ofReal (g (X j)) * ENNReal.ofReal (‖ψ.val.val X‖ ^ 2)) :=
    (hg.ennreal_ofReal.comp (measurable_pi_apply j)).mul
      (((Lp.stronglyMeasurable ψ.val.val).measurable.norm.pow_const 2).ennreal_ofReal)
  simp_rw [hRow]
  rw [← lintegral_finsetSum _ (fun j _ ↦ hMeas j)]
  apply lintegral_congr
  intro X
  rw [cutFieldSum, ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hg₀ (X j)), Finset.sum_mul]

end
end BoseEinstein
