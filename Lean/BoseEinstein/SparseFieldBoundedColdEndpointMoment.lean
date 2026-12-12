import BoseEinstein.SparseFieldBoundedColdPhysicalAffine
import BoseEinstein.ColdNativeBoundedTerminalDiameter

/-! One-particle endpoint estimates for the actual bounded attractive spectrum. -/
namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

open private unrestrictedSectorEmbedding from BoseEinstein.ColdNativeSoftSpectral
open private ofReal_norm_integral_weighted_sq_le from BoseEinstein.CanonicalColdNormalHeat

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem bosonic_singleton_coordinate_lintegral_eq_sum
    (b : Box) (m : ℕ) (u : BosonicL2 (b.withParticles (m + 1)))
    {g : Torus b.side → ℝ} (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x) :
    let B := b.withParticles (m + 1)
    ((m + 1 : ℕ) : ℝ≥0∞) * (∫⁻ X : Configuration B,
      ENNReal.ofReal (g (X (Fin.last m))) * ENNReal.ofReal (‖u.val X‖ ^ 2)) =
      ∫⁻ X : Configuration B, ENNReal.ofReal (cutFieldSum B g X) * ENNReal.ofReal (‖u.val X‖ ^ 2) := by
  intro B
  let W (X : Configuration B) := ENNReal.ofReal (‖u.val X‖ ^ 2)
  let P (i : Fin B.particles) (X : Configuration B) := ENNReal.ofReal (g (X i)) * W X
  have hW : Measurable W := ((Lp.stronglyMeasurable u.val).measurable.norm.pow_const 2).ennreal_ofReal
  have hP (i : Fin B.particles) : Measurable (P i) :=
    (hg.ennreal_ofReal.comp (measurable_pi_apply i)).mul hW
  have hExt (i : Fin B.particles) : (∫⁻ X, P i X) = ∫⁻ X, P (Fin.last m) X := by
    let σ : Equiv.Perm (Fin B.particles) := Equiv.swap (Fin.last m) i
    rw [← (measurePreserving_relabelConfiguration B σ).lintegral_comp (hP (Fin.last m))]
    apply lintegral_congr_ae
    filter_upwards [(mem_bosonicSubmodule B u.val).mp u.property σ] with X hX
    have hR : relabelConfiguration B σ X = fun i ↦ X (σ i) :=
      funext (relabelConfiguration_apply B σ X)
    have hU : u.val (relabelConfiguration B σ X) = u.val X := hR ▸ hX
    simp only [P, W, hU, relabelConfiguration_apply]
    rw [show σ (Fin.last m) = i from Equiv.swap_apply_left _ _]
  have hSum (X : Configuration B) : ENNReal.ofReal (cutFieldSum B g X) * W X = ∑ i, P i X := by
    unfold cutFieldSum
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hg₀ (X i)), Finset.sum_mul]
  change ((m + 1 : ℕ) : ℝ≥0∞) * (∫⁻ X, P (Fin.last m) X) =
    ∫⁻ X, ENNReal.ofReal (cutFieldSum B g X) * W X
  simp_rw [hSum]
  rw [lintegral_finsetSum _ (fun i _ ↦ hP i)]
  simp only [hExt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

set_option maxHeartbeats 1800000 in
/-- A normalized nonnegative packet bounds the annihilation norm by its
one-body occupation, independently of the pair potential. -/
theorem boundedColdSingletonNormalNorm_le_cutField
    (b : Box) (m : ℕ)
    (u : BosonicL2 (b.withParticles (m + 1)))
    (F : Configuration (b.withParticles (m + 1)) → ℂ) (hF : Measurable F)
    {N : ℝ} (hFB : ∀ X, ‖F X‖ ≤ N) (hFEq : u.val =ᵐ[volume] F)
    (g : Lp ℂ 2 (volume : Measure (Torus b.side)))
    {G : Torus b.side → ℝ} (hG : Measurable G) (hG₀ : ∀ y, 0 ≤ G y)
    {M : ℝ} (hM : 0 ≤ M) (hGB : ∀ y, G y ≤ M) (hGEq : g =ᵐ[volume] fun y ↦ (G y : ℂ))
    (hMass : (∫⁻ y, ENNReal.ofReal (G y)) ≤ 1) :
    let B := b.withParticles (m + 1)
    let D := boundedColdSmearedAnnihilationProduct b m 1 (fun _ ↦ g)
    ENNReal.ofReal (‖D u‖ ^ 2) ≤
      ∫⁻ X : Configuration B, ENNReal.ofReal (cutFieldSum B G X) * ENNReal.ofReal (‖u.val X‖ ^ 2) := by
  intro B D
  let A := b.withParticles m
  let P := b.withParticles 1
  let μ := (volume : Measure (Configuration A))
  let ν := (volume : Measure (Configuration P))
  let J := joinConfiguration m 1 b.side
  let H (x : Configuration P) := G (x 0)
  let Q (Y : Configuration A) (x : Configuration P) := F (J (Y, x))
  let n : ℝ≥0∞ := (m + 1 : ℕ)
  have hH : Measurable H := hG.comp (measurable_pi_apply 0)
  have hH₀ (x : Configuration P) : 0 ≤ H x := hG₀ _
  have hH₁ : (∫⁻ x : Configuration P, ENNReal.ofReal (H x) ∂ν) ≤ 1 := by
    rw [(measurePreserving_singletonConfiguration_apply P).lintegral_comp hG.ennreal_ofReal]
    exact hMass
  have hJ := joinConfiguration_preserving m 1 b.side
  have hQ (Y : Configuration A) : Measurable (Q Y) :=
    hF.comp (hJ.measurable.comp (measurable_const.prodMk measurable_id))
  have hN : 0 ≤ N := (norm_nonneg (F 0)).trans (hFB 0)
  have hG' (y : Torus b.side) : ‖(G y : ℂ)‖ ≤ M := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hG₀ y)]
    exact hGB y
  have hOut := hardSphereSmearedAnnihilationProduct_ae_of_bounded b (-1) m 1
    (fun _ ↦ g) (fun _ y ↦ (G y : ℂ)) M hM
    (fun _ ↦ Complex.continuous_ofReal.measurable.comp hG) (fun _ ↦ hG') (fun _ ↦ hGEq)
    (unrestrictedSectorEmbedding B u) F N hN hF hFB hFEq
  have hPt : ∀ᵐ Y ∂μ, ENNReal.ofReal (‖(D u).val Y‖ ^ 2) ≤
      n * ∫⁻ x : Configuration P, ENNReal.ofReal (H x) * ENNReal.ofReal (‖Q Y x‖ ^ 2) ∂ν := by
    filter_upwards [hOut] with Y hY
    change (D u).val Y = ((Real.sqrt ((m + 1).descFactorial 1 : ℝ)) : ℂ) *
      ∫ x : Configuration P, (∏ i : Fin 1, conj (G (x i) : ℂ)) * F (J (Y, x)) ∂ν at hY
    simp only [Nat.descFactorial_one, Fin.prod_univ_one, Complex.conj_ofReal] at hY
    change (D u).val Y = ((Real.sqrt ((m + 1 : ℕ) : ℝ)) : ℂ) *
      ∫ x : Configuration P, (H x : ℂ) * Q Y x ∂ν at hY
    rw [hY, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact mul_le_mul' le_rfl ((ofReal_norm_integral_weighted_sq_le ν hH hH₀ (hQ Y)).trans
      (mul_le_of_le_one_left' hH₁))
  rw [show ‖D u‖ = ‖(D u).val‖ from rfl, ← lintegral_ofReal_sq_norm_Lp (D u).val]
  refine (lintegral_mono_ae hPt).trans ?_
  let W (p : Configuration A × Configuration P) :=
    ENNReal.ofReal (H p.2) * ENNReal.ofReal (‖F (J p)‖ ^ 2)
  have hW : Measurable W := (hH.ennreal_ofReal.comp measurable_snd).mul
    ((((hF.comp hJ.measurable).norm).pow_const 2).ennreal_ofReal)
  change (∫⁻ Y : Configuration A, n * (∫⁻ x : Configuration P, W (Y, x) ∂ν) ∂μ) ≤ _
  rw [lintegral_const_mul _ hW.lintegral_prod_right', ← lintegral_prod W hW.aemeasurable]
  have hW' : Measurable (fun X : Configuration B ↦
      ENNReal.ofReal (G (X (Fin.last m))) * ENNReal.ofReal (‖F X‖ ^ 2)) :=
    (hG.ennreal_ofReal.comp (measurable_pi_apply (Fin.last m))).mul ((hF.norm.pow_const 2).ennreal_ofReal)
  have hMap : (∫⁻ p, W p ∂μ.prod ν) = ∫⁻ X : Configuration B,
      ENNReal.ofReal (G (X (Fin.last m))) * ENNReal.ofReal (‖F X‖ ^ 2) := by
    refine (lintegral_congr (fun p ↦ ?_)).trans (hJ.lintegral_comp hW')
    have hIndex : Fin.natAdd m (0 : Fin 1) = Fin.last m := Fin.ext rfl
    change ENNReal.ofReal (G (p.2 0)) * ENNReal.ofReal (‖F (J p)‖ ^ 2) = _
    rw [← hIndex]
    simp only [J, joinConfiguration, Fin.addCases_right]
  have hRep : (∫⁻ X : Configuration B,
      ENNReal.ofReal (G (X (Fin.last m))) * ENNReal.ofReal (‖u.val X‖ ^ 2)) =
      ∫⁻ X : Configuration B, ENNReal.ofReal (G (X (Fin.last m))) * ENNReal.ofReal (‖F X‖ ^ 2) := by
    apply lintegral_congr_ae
    filter_upwards [hFEq] with X hX
    rw [hX]
  rw [hMap, ← hRep]
  exact le_of_eq (bosonic_singleton_coordinate_lintegral_eq_sum b m u hG hG₀)

set_option maxHeartbeats 1500000 in
/-- The bounded representative of a bounded-repulsion Gibbs state can be chosen
pointwise invariant under every physical particle relabelling. -/
theorem exists_bounded_pointwiseSymmetric_rep (b : Box) (v : BosonicL2 b)
    (hRep : ∃ (C : ℝ) (G : Configuration b → ℂ), Measurable G ∧ (∀ X, ‖G X‖ ≤ C) ∧
      v.val =ᵐ[volume] G) :
    ∃ (C : ℝ) (F : Configuration b → ℂ), 0 ≤ C ∧ Measurable F ∧
      (∀ X, ‖F X‖ ≤ C) ∧ (v.val =ᵐ[volume] F) ∧
      (∀ τ X, F (relabelConfiguration b τ X) = F X) := by
  obtain ⟨C, G, hG, hGB, hGEq⟩ := hRep
  let u := v.val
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
  have hBos := (mem_bosonicSubmodule b u).mp v.property
  have hAgree (σ : Equiv.Perm (Fin b.particles)) :
      ∀ᵐ X ∂(volume : Measure (Configuration b)), G (relabelConfiguration b σ X) = u X := by
    filter_upwards [(measurePreserving_relabelConfiguration b σ).quasiMeasurePreserving.ae hGEq, hBos σ]
      with X hG' hU
    have hEq : (fun i ↦ X (σ i)) = relabelConfiguration b σ X :=
      (funext (relabelConfiguration_apply b σ X)).symm
    exact hG'.symm.trans (show u (relabelConfiguration b σ X) = u X from hEq ▸ hU)
  refine ⟨C, F, hC, hF, hNorm, ?_, ?_⟩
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

set_option maxHeartbeats 1900000 in
/-- The creation endpoint contributes the packet norm and the physical
one-particle moment of the bath. -/
theorem boundedColdSingletonAntiNormalNorm_le_cutField
    (b : Box) (m : ℕ) (a : BoundedRepulsion)
    (u : BosonicL2 (b.withParticles m)) (hUnit : ‖u‖ = 1)
    (hRep : ∃ (C : ℝ) (F : Configuration (b.withParticles m) → ℂ), Measurable F ∧
      (∀ X, ‖F X‖ ≤ C) ∧ u.val =ᵐ[volume] F)
    (g : Lp ℂ 2 (volume : Measure (Torus b.side)))
    {G : Torus b.side → ℝ} (hG : Measurable G) (hG₀ : ∀ y, 0 ≤ G y)
    {M : ℝ} (hM : 0 ≤ M) (hGB : ∀ y, G y ≤ M) (hGEq : g =ᵐ[volume] fun y ↦ (G y : ℂ))
    (hMass : (∫ y, G y) ≤ 1) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    letI : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
    letI : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
    let D := boundedColdSmearedAnnihilationProduct b m 1 (fun _ ↦ g)
    ENNReal.ofReal (‖D.adjoint u‖ ^ 2) ≤ ENNReal.ofReal (∫ y, G y ^ 2) +
      ∫⁻ X : Configuration A, ENNReal.ofReal (cutFieldSum A G X) * ENNReal.ofReal (‖u.val X‖ ^ 2) := by
  intro A B D
  let _ : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
  let _ : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
  obtain ⟨C, F, hC, hF, hFB, hFEq, hSym⟩ := exists_bounded_pointwiseSymmetric_rep A u hRep
  have hD := boundedSingletonCreation_adjoint_norm_sq_le_ring_add_strings b m a g
    hG hG₀ hM hGB hGEq u F hF hC hFB hFEq hSym
  dsimp only at hD
  have hFInt : (∫ Y, ‖F Y‖ ^ 2) = 1 := by
    rw [← integral_congr_ae (hFEq.mono fun X hX ↦
      congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hX), ← OAI.IndicatorStrong.norm_sq_integral]
    change ‖u‖ ^ 2 = 1
    rw [hUnit, one_pow]
  have hZ (i : Fin m) : Integrable (fun X : Configuration A ↦ G (X i) * ‖F X‖ ^ 2) :=
    Integrable.of_bound (((hG.comp (measurable_pi_apply i)).mul (hF.norm.pow_const 2)).aestronglyMeasurable)
      (M * C ^ 2) (Eventually.of_forall fun X ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hG₀ _) (sq_nonneg _))]
        exact mul_le_mul (hGB _) (pow_le_pow_left₀ (norm_nonneg _) (hFB X) 2) (sq_nonneg _) hM)
  have hSum : (∑ j : Fin m, (∫ X : Configuration A, G (X j) * ‖F X‖ ^ 2)) =
      ∫ X : Configuration A, cutFieldSum A G X * ‖F X‖ ^ 2 := by
    rw [← integral_finsetSum _ (fun i _ ↦ hZ i)]
    apply integral_congr_ae
    exact Eventually.of_forall fun X ↦ (Finset.sum_mul ..).symm
  have hDiagInt : Integrable (fun X : Configuration A ↦ cutFieldSum A G X * ‖F X‖ ^ 2) := by
    simp only [cutFieldSum, Finset.sum_mul]
    exact integrable_finsetSum _ (fun i _ ↦ hZ i)
  have hDiag₀ (X : Configuration A) : 0 ≤ cutFieldSum A G X * ‖F X‖ ^ 2 :=
    mul_nonneg (Finset.sum_nonneg fun i _ ↦ hG₀ (X i)) (sq_nonneg _)
  have hDiag : ENNReal.ofReal (∫ X : Configuration A, cutFieldSum A G X * ‖F X‖ ^ 2) =
      ∫⁻ X : Configuration A, ENNReal.ofReal (cutFieldSum A G X) * ENNReal.ofReal (‖u.val X‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hDiagInt (Eventually.of_forall hDiag₀)]
    apply lintegral_congr_ae
    filter_upwards [hFEq] with X hX
    rw [hX]
    exact ENNReal.ofReal_mul (show 0 ≤ cutFieldSum A G X from Finset.sum_nonneg fun i _ ↦ hG₀ (X i))
  rw [hFInt, mul_one] at hD
  have hD' : ‖D.adjoint u‖ ^ 2 ≤ (∫ y, G y ^ 2) +
      ∫ X : Configuration A, cutFieldSum A G X * ‖F X‖ ^ 2 := by
    refine hD.trans (add_le_add_right ?_ _)
    rw [← hSum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_of_le_one_left (integral_nonneg (fun X ↦ mul_nonneg (hG₀ (X i)) (sq_nonneg _))) hMass
  refine (ENNReal.ofReal_le_ofReal hD').trans_eq ?_
  rw [ENNReal.ofReal_add (integral_nonneg (fun _ ↦ sq_nonneg _)) (integral_nonneg hDiag₀), hDiag]

set_option maxHeartbeats 2200000 in
/-- Summing the single-particle observation in the physical attractive
spectrum reads its exact thermal cut density. -/
theorem boundedColdAttractiveSpectrum_cutField_trace
    (b : Box) (a : BoundedRepulsion) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    {G : Torus b.side → ℝ} (hG : Measurable G) (hG₀ : ∀ x, 0 ≤ G x)
    {M : ℝ} (hGM : ∀ x, G x ≤ M) :
    let S := boundedColdAttractiveSpectrum b a T hf hfc hf₀ hfC
    let W := boltzmannWeight (fun i ↦ S.energy i - C * b.particles) T
    let Y := canonicalStaticFieldLoopMeasure b (.bounded a) T f 1 univ
    (∑' i, ENNReal.ofReal (W i) * ∫⁻ X, ENNReal.ofReal (cutFieldSum b G X) *
        ENNReal.ofReal (‖(S.basis i).val X‖ ^ 2)) =
      Y * ∫⁻ y, ENNReal.ofReal (G y) * canonicalStaticFieldCutOneBodyDensity b (.bounded a) T f 1 y := by
  intro S W Y
  let q := cutFieldSum b G
  let Q (X : Configuration b) := Real.sqrt (q X)
  have hq : Measurable q := measurable_cutFieldSum b hG
  have hq₀ (X : Configuration b) : 0 ≤ q X := Finset.sum_nonneg fun i _ ↦ hG₀ _
  have hqM (X : Configuration b) : q X ≤ b.particles * M :=
    (Finset.sum_le_sum fun i _ ↦ hGM (X i)).trans_eq (by simp)
  have hQ : Measurable Q := Real.continuous_sqrt.measurable.comp hq
  have hQ₀ (X : Configuration b) : 0 ≤ Q X := Real.sqrt_nonneg _
  have hQM (X : Configuration b) : Q X ≤ Real.sqrt (b.particles * M) := Real.sqrt_le_sqrt (hqM X)
  have hQSq (X : Configuration b) : Q X ^ 2 = q X := Real.sq_sqrt (hq₀ X)
  have hQp : MemLp (fun X ↦ (Q X : ℂ)) ∞ volume := memLp_top_of_bound
    (Complex.continuous_ofReal.measurable.comp hQ).aestronglyMeasurable _
    (Eventually.of_forall fun X ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (hQ₀ X)]; exact hQM X)
  have hTrace := lintegral_staticProbeBoundedAttractiveCut_eq_weightedSpectralTrace b a T hf hfc hf₀ hfC
    hQ hQ₀ hQM hQp (fun σ X ↦ congrArg Real.sqrt (cutFieldSum_relabel b G σ X))
  change (∫⁻ p, ENNReal.ofReal (Q p.2.1.1 ^ 2) ∂canonicalStaticFieldLoopMeasure b (.bounded a) T f 1) =
    ∑' i, ENNReal.ofReal (W i * ∫ X, Q X ^ 2 * ‖(S.basis i).val X‖ ^ 2) at hTrace
  simp_rw [hQSq] at hTrace
  have hTest (i : S.Index) : ENNReal.ofReal (W i * ∫ X, q X * ‖(S.basis i).val X‖ ^ 2) =
      ENNReal.ofReal (W i) * ∫⁻ X, ENNReal.ofReal (q X) * ENNReal.ofReal (‖(S.basis i).val X‖ ^ 2) := by
    have hInt := integrable_weighted_norm_sq q hq hq₀ hqM (S.basis i).val
    rw [ENNReal.ofReal_mul (boltzmannWeight_pos _ _ _).le,
      ofReal_integral_eq_lintegral_ofReal hInt
        (Eventually.of_forall fun X ↦ mul_nonneg (hq₀ X) (sq_nonneg _))]
    apply congrArg (ENNReal.ofReal (W i) * ·)
    apply lintegral_congr
    intro X
    exact ENNReal.ofReal_mul (hq₀ X)
  simp_rw [hTest] at hTrace
  rw [← hTrace]
  let v := Interaction.bounded a
  let μ := canonicalStaticFieldTiltedLaw b v T f 1
  let d := canonicalStaticFieldCutOneBodyDensity b v T f 1
  have hZ := boundedPartitionFunction_pos b a T
  have hfAbs (x : Torus b.side) : |f x| ≤ C := by
    rw [abs_of_nonneg (hf₀ x)]
    exact hfC x
  have hLaw : μ = Y⁻¹ • canonicalStaticFieldLoopMeasure b v T f 1 :=
    canonicalStaticFieldTiltedLaw_eq_normalize b v T hf hfAbs hZ 1
  have hY := staticProbeAttractiveLoopMass_pos_lt_top b v T hZ hf hf₀ hfC
  have hd : Measurable d := Finset.measurable_fun_sum _ fun j _ ↦
    ((measurable_canonicalStaticFieldCutConfigurationDensity b v T hf 1).comp
      (splitRootConfiguration b j).symm.measurable).lintegral_prod_right'
  have hDen : (∫⁻ y, ENNReal.ofReal (G y) * d y) =
      ∫⁻ p, ENNReal.ofReal (q p.2.1.1) ∂μ := by
    have hMap := map_canonicalStaticFieldTiltedLaw_cut_oneBody_eq_withDensity b v T hf hfAbs hZ 1
    calc
      _ = ∫⁻ y, ENNReal.ofReal (G y) ∂(volume : Measure (Torus b.side)).withDensity d := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hd hG.ennreal_ofReal]
        exact lintegral_congr fun _ ↦ mul_comm _ _
      _ = ∑ i : Fin b.particles, ∫⁻ p, ENNReal.ofReal (G (p.2.1.1 i)) ∂μ := by
        rw [← hMap, lintegral_finsetSum_measure]
        exact Finset.sum_congr rfl fun i _ ↦ lintegral_map hG.ennreal_ofReal
          ((measurable_pi_apply i).comp measurable_snd.fst.fst)
      _ = _ := by
        have hm (i : Fin b.particles) :
            Measurable (fun p : CanonicalLoopSample b ↦ ENNReal.ofReal (G (p.2.1.1 i))) :=
          hG.ennreal_ofReal.comp ((measurable_pi_apply i).comp measurable_snd.fst.fst)
        rw [← lintegral_finsetSum _ (fun i _ ↦ hm i)]
        apply lintegral_congr
        exact fun p ↦ (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hG₀ (p.2.1.1 i)).symm
  change _ = Y * ∫⁻ y, ENNReal.ofReal (G y) * d y
  rw [hDen, hLaw, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel hY.1.ne' hY.2.ne, one_mul]

set_option maxHeartbeats 2200000 in
/-- The normal endpoint of the bounded attractive state is at most the
one-particle density averaged against the nonnegative packet. -/
theorem boundedColdAttractiveNormalMoment_le
    (b : Box) (m : ℕ) (a : BoundedRepulsion) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (g : Lp ℂ 2 (volume : Measure (Torus b.side)))
    {G : Torus b.side → ℝ} (hG : Measurable G) (hG₀ : ∀ y, 0 ≤ G y)
    {M : ℝ} (hM : 0 ≤ M) (hGB : ∀ y, G y ≤ M) (hGEq : g =ᵐ[volume] fun y ↦ (G y : ℂ))
    (hMass : (∫⁻ y, ENNReal.ofReal (G y)) ≤ 1) :
    let B := b.withParticles (m + 1)
    let V := boundedColdAttractiveSpectrum B a T hf hfc hf₀ hfC
    let F (j : V.Index) := V.energy j - C * B.particles
    let D := boundedColdSmearedAnnihilationProduct b m 1 (fun _ ↦ g)
    ENNReal.ofReal (∑' j, boltzmannWeight F T j * ‖D (V.basis j)‖ ^ 2) ≤
      (canonicalStaticFieldLoopMeasure B (.bounded a) T f 1 univ) *
        ∫⁻ y, ENNReal.ofReal (G y) * canonicalStaticFieldCutOneBodyDensity B (.bounded a) T f 1 y := by
  intro B V F D
  let W := boltzmannWeight F T
  let X (j : V.Index) := ‖D (V.basis j)‖ ^ 2
  have hN (j : V.Index) : ENNReal.ofReal (X j) ≤
      ∫⁻ X : Configuration B, ENNReal.ofReal (cutFieldSum B G X) * ENNReal.ofReal (‖(V.basis j).val X‖ ^ 2) := by
    let h := half_pos (inv_pos.mpr T.property)
    have hE := boundedColdAttractiveSpectrum_dyadic_apply B a T hf hfc hf₀ hfC 0 0 h (by norm_num)
    obtain ⟨_, φ, hφ, hφB, hRep⟩ := exists_bounded_staticProbeBoundedAttractiveEigenvector_representative
      B a hf hf₀ hfC h (V.basis j) (hE j)
    exact boundedColdSingletonNormalNorm_le_cutField b m (V.basis j) φ hφ hφB hRep
      g hG hG₀ hM hGB hGEq hMass
  have hW (j : V.Index) : 0 ≤ W j := (boltzmannWeight_pos _ _ _).le
  have hSum : Summable (fun j ↦ W j * X j) := by
    refine ((hasSum_boundedColdAttractiveSpectrum B a T hf hfc hf₀ hfC).summable.mul_right (‖D‖ ^ 2)).of_nonneg_of_le
      (fun j ↦ mul_nonneg (hW j) (sq_nonneg _)) (fun j ↦ mul_le_mul_of_nonneg_left ?_ (hW j))
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [V.basis.orthonormal.norm_eq_one j, mul_one] using D.le_opNorm (V.basis j)
  change ENNReal.ofReal (∑' j, W j * X j) ≤ _
  rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (hW j) (sq_nonneg _)) hSum]
  simp_rw [ENNReal.ofReal_mul (hW _)]
  exact (ENNReal.tsum_le_tsum fun j ↦ mul_le_mul' le_rfl (hN j)).trans_eq
    (boundedColdAttractiveSpectrum_cutField_trace B a T hf hfc hf₀ hfC hG hG₀ hGB)

set_option maxHeartbeats 2200000 in
/-- The anti-normal endpoint reads the same one-particle convolution in
the bath sector and adds the scalar heat-packet ring term. -/
theorem boundedColdAttractiveAntiNormalMoment_le
    (b : Box) (m : ℕ) (a : BoundedRepulsion) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (g : Lp ℂ 2 (volume : Measure (Torus b.side)))
    {G : Torus b.side → ℝ} (hG : Measurable G) (hG₀ : ∀ y, 0 ≤ G y)
    {M : ℝ} (hM : 0 ≤ M) (hGB : ∀ y, G y ≤ M) (hGEq : g =ᵐ[volume] fun y ↦ (G y : ℂ))
    (hMass : (∫ y, G y) ≤ 1) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    letI : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
    letI : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
    let U := boundedColdAttractiveSpectrum A a T hf hfc hf₀ hfC
    let E (i : U.Index) := U.energy i - C * A.particles
    let D := boundedColdSmearedAnnihilationProduct b m 1 (fun _ ↦ g)
    ENNReal.ofReal (∑' i, boltzmannWeight E T i * ‖D.adjoint (U.basis i)‖ ^ 2) ≤
      (canonicalStaticFieldLoopMeasure A (.bounded a) T f 1 univ) *
        (ENNReal.ofReal (∫ y, G y ^ 2) +
          ∫⁻ y, ENNReal.ofReal (G y) * canonicalStaticFieldCutOneBodyDensity A (.bounded a) T f 1 y) := by
  intro A B U E D
  let _ : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
  let _ : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
  let W := boltzmannWeight E T
  let X (i : U.Index) := ‖D.adjoint (U.basis i)‖ ^ 2
  let R := ENNReal.ofReal (∫ y, G y ^ 2)
  let Y := canonicalStaticFieldLoopMeasure A (.bounded a) T f 1 univ
  let P (i : U.Index) := ∫⁻ X : Configuration A,
    ENNReal.ofReal (cutFieldSum A G X) * ENNReal.ofReal (‖(U.basis i).val X‖ ^ 2)
  have hY := staticProbeAttractiveLoopMass_pos_lt_top A (.bounded a) T (boundedPartitionFunction_pos A a T) hf hf₀ hfC
  have hSpec : HasSum W Y.toReal := hasSum_boundedColdAttractiveSpectrum A a T hf hfc hf₀ hfC
  have hN (i : U.Index) : ENNReal.ofReal (X i) ≤ R + P i := by
    let h := half_pos (inv_pos.mpr T.property)
    have hE := boundedColdAttractiveSpectrum_dyadic_apply A a T hf hfc hf₀ hfC 0 0 h (by norm_num)
    have hRep := exists_bounded_staticProbeBoundedAttractiveEigenvector_representative
      A a hf hf₀ hfC h (U.basis i) (hE i)
    exact boundedColdSingletonAntiNormalNorm_le_cutField b m a (U.basis i) (U.basis.orthonormal.norm_eq_one i)
      hRep g hG hG₀ hM hGB hGEq hMass
  have hW (i : U.Index) : 0 ≤ W i := (boltzmannWeight_pos _ _ _).le
  have hSum : Summable (fun i ↦ W i * X i) := by
    refine (hSpec.summable.mul_right (‖D.adjoint‖ ^ 2)).of_nonneg_of_le
      (fun i ↦ mul_nonneg (hW i) (sq_nonneg _)) (fun i ↦ mul_le_mul_of_nonneg_left ?_ (hW i))
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [U.basis.orthonormal.norm_eq_one i, mul_one] using D.adjoint.le_opNorm (U.basis i)
  change ENNReal.ofReal (∑' i, W i * X i) ≤ _
  rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (hW i) (sq_nonneg _)) hSum]
  simp_rw [ENNReal.ofReal_mul (hW _)]
  refine (ENNReal.tsum_le_tsum (fun i ↦ mul_le_mul' le_rfl (hN i))).trans_eq ?_
  simp_rw [mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hW hSpec.summable,
    hSpec.tsum_eq, ENNReal.ofReal_toReal hY.2.ne]
  have hTrace : (∑' i, ENNReal.ofReal (W i) * P i) =
      Y * ∫⁻ y, ENNReal.ofReal (G y) * canonicalStaticFieldCutOneBodyDensity A (.bounded a) T f 1 y :=
    boundedColdAttractiveSpectrum_cutField_trace A a T hf hfc hf₀ hfC hG hG₀ hGB
  rw [hTrace, ← mul_add]

end
end BoseEinstein
