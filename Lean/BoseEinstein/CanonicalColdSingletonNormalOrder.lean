import BoseEinstein.CanonicalColdAdjointTensor

/-! # The one-ring and one-string contributions of the physical creator -/

namespace BoseEinstein

open MeasureTheory Filter Set OAI.HardSphere
open scoped ComplexConjugate InnerProductSpace ENNReal

open private smearedArcWave from BoseEinstein.CanonicalMarkedColdSmearedTrace

noncomputable section

set_option maxHeartbeats 1500000 in
/-- The bounded representative of a hard-sphere Gibbs state can be chosen
pointwise invariant under every physical particle relabelling. -/
theorem exists_bounded_pointwiseSymmetric_hardSphereEigenbasis (b : Box) (a : {a : ℝ // 0 < a})
    (j : HardSphereEigenIndex b a) :
    ∃ (C : ℝ) (F : Configuration b → ℂ), 0 ≤ C ∧ Measurable F ∧
      (∀ X, ‖F X‖ ≤ C) ∧ ((hardSphereEigenbasis b a j).val.val =ᵐ[volume] F) ∧
      (∀ τ X, F (relabelConfiguration b τ X) = F X) := by
  obtain ⟨C, G, hG, hGB, hGEq⟩ := exists_bounded_hardSphereEigenvector_representative b a j
  let u := (hardSphereEigenbasis b a j).val.val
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
  have hBos := (mem_bosonicSubmodule b u).mp (hardSphereEigenbasis b a j).val.property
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

private def singletonPermutationFiberEquiv {m : ℕ} (root i : Fin (m + 1)) :
    Equiv.Perm (Fin m) ≃ {σ : Equiv.Perm (Fin (m + 1)) // σ root = i} :=
  Equiv.ofBijective (fun τ ↦ ⟨Equiv.swap root i * adjoinSingletonPermutation root τ, by simp⟩) (by
    constructor
    · intro τ υ h
      exact adjoinSingletonPermutation_injective root (mul_left_cancel (congrArg Subtype.val h))
    · intro σ
      let π := Equiv.swap root i * σ.val
      have hπ : π root = root := by
        change Equiv.swap root i (σ.val root) = root
        rw [σ.property, Equiv.swap_apply_right]
      obtain ⟨τ, hτ⟩ := exists_adjoinSingletonPermutation root π hπ
      refine ⟨τ, Subtype.ext ?_⟩
      change Equiv.swap root i * adjoinSingletonPermutation root τ = σ.val
      rw [hτ, show π = _ from rfl, ← mul_assoc]
      simp)

private theorem sum_perm_eq_factorial_mul_sum_swap {m : ℕ} {R : Type*} [Semiring R]
    (root : Fin (m + 1)) (v : Equiv.Perm (Fin (m + 1)) → R)
    (h : ∀ σ, v σ = v (Equiv.swap root (σ root))) :
    (∑ σ, v σ) = (m.factorial : R) * ∑ i, v (Equiv.swap root i) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin (m + 1)) ↦ σ root)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _) v, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hCard : Fintype.card {σ : Equiv.Perm (Fin (m + 1)) // σ root = i} = m.factorial := by
    rw [← Fintype.card_congr (singletonPermutationFiberEquiv root i), Fintype.card_perm, Fintype.card_fin]
  calc
    _ = ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (m + 1)))).filter (fun σ ↦ σ root = i),
        v (Equiv.swap root i) := by
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [h σ, (Finset.mem_filter.mp hσ).2]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, hCard]

private theorem init_relabel_adjoin_last (b : Box) (m : ℕ) (τ : Equiv.Perm (Fin m))
    (X : Configuration (b.withParticles (m + 1))) :
    Fin.init (relabelConfiguration (b.withParticles (m + 1)) (adjoinSingletonPermutation (Fin.last m) τ) X) =
      relabelConfiguration (b.withParticles m) τ (Fin.init X) := by
  funext j
  have hLabel (i : Fin m) : singletonLabelSplit (Fin.last m) (.inl i) = i.castSucc := by
    simp [singletonLabelSplit]
    rfl
  simp only [Fin.init, relabelConfiguration_apply]
  rw [← hLabel j, adjoinSingletonPermutation_bath, hLabel]

theorem coldUnprojectedCreationWave_singleton (b : Box) (m : ℕ) (g : Fin 1 → Torus b.side → ℂ)
    (F : Configuration (b.withParticles m) → ℂ) (X : Configuration (b.withParticles (m + 1))) :
    coldUnprojectedCreationWave b m 1 g F X = F (Fin.init X) * g 0 (X (Fin.last m)) := by
  simp only [coldUnprojectedCreationWave, splitConfiguration, smearedArcWave, Fin.prod_univ_one]
  rfl

set_option maxHeartbeats 1800000 in
/-- For a single marked wave attached to a symmetric bath wave, all
permutations with the same image of the marked label have the same
physical overlap. Cancelling the bath factorial leaves one term for each
possible exchange partner, including the identity term. -/
theorem singletonCreation_permutation_sum_eq_swap_sum (b : Box) (m : ℕ)
    (g : Fin 1 → Torus b.side → ℂ) (F : Configuration (b.withParticles m) → ℂ)
    (hSym : ∀ τ Y, F (relabelConfiguration (b.withParticles m) τ Y) = F Y) :
    let B := b.withParticles (m + 1)
    let V := coldUnprojectedCreationWave b m 1 g F
    let root := Fin.last m
    ((m + 1 : ℕ) : ℝ) * (((B.particles.factorial : ℂ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin B.particles), ∫ X, conj (V X) * V (relabelConfiguration B σ X)).re) =
      (∑ i : Fin B.particles, ∫ X, conj (V X) *
        V (relabelConfiguration B (Equiv.swap root i) X)).re := by
  intro B V root
  let W (σ : Equiv.Perm (Fin B.particles)) := ∫ X, conj (V X) * V (relabelConfiguration B σ X)
  have hInv (τ : Equiv.Perm (Fin m)) (X : Configuration B) :
      V (relabelConfiguration B (adjoinSingletonPermutation root τ) X) = V X := by
    change coldUnprojectedCreationWave b m 1 g F
      (relabelConfiguration B (adjoinSingletonPermutation root τ) X) =
      coldUnprojectedCreationWave b m 1 g F X
    rw [coldUnprojectedCreationWave_singleton, coldUnprojectedCreationWave_singleton,
      init_relabel_adjoin_last, hSym, relabelConfiguration_apply, adjoinSingletonPermutation_fixed]
  have hProd (σ τ : Equiv.Perm (Fin B.particles)) (X : Configuration B) :
      relabelConfiguration B (σ * τ) X =
        relabelConfiguration B τ (relabelConfiguration B σ X) := by
    funext j
    simp only [relabelConfiguration_apply, Equiv.Perm.mul_apply]
  have hW (σ : Equiv.Perm (Fin B.particles)) : W σ = W (Equiv.swap root (σ root)) := by
    obtain ⟨τ, hτ⟩ := (singletonPermutationFiberEquiv root (σ root)).surjective ⟨σ, rfl⟩
    have hEq : Equiv.swap root (σ root) * adjoinSingletonPermutation root τ = σ :=
      congrArg Subtype.val hτ
    conv_lhs => rw [← hEq]
    apply integral_congr_ae
    exact Eventually.of_forall (fun X ↦ by
      change conj (V X) * V (relabelConfiguration B (Equiv.swap root (σ root) * adjoinSingletonPermutation root τ) X) =
        conj (V X) * V (relabelConfiguration B (Equiv.swap root (σ root)) X)
      rw [hProd, hInv])
  change ((m + 1 : ℕ) : ℝ) * (((B.particles.factorial : ℂ)⁻¹ * ∑ σ, W σ).re) =
    (∑ i, W (Equiv.swap root i)).re
  rw [sum_perm_eq_factorial_mul_sum_swap root W hW]
  change ((m + 1 : ℕ) : ℝ) * ((((m + 1).factorial : ℂ)⁻¹ *
    ((m.factorial : ℂ) * ∑ i, W (Equiv.swap root i))).re) = _
  have hFact : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hN : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hScale : ((m + 1 : ℕ) : ℂ) * ((m + 1).factorial : ℂ)⁻¹ * (m.factorial : ℂ) = 1 := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp
  have hScaled (z : ℂ) : ((m + 1 : ℕ) : ℂ) * (((m + 1).factorial : ℂ)⁻¹ * ((m.factorial : ℂ) * z)) = z := by
    rw [← mul_assoc, ← mul_assoc, hScale, one_mul]
  simpa only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] using
    congrArg Complex.re (hScaled (∑ i, W (Equiv.swap root i)))

private theorem overlap_of_invariant_weight_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ)
    {w : X → ℝ} (hw : Measurable w) (hw₀ : ∀ X, 0 ≤ w X)
    (hSym : ∀ X, w (S X) = w X) {M : ℝ} (hwB : ∀ X, w X ≤ M)
    {F : X → ℂ} (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C) (hFB : ∀ X, ‖F X‖ ≤ C) :
    (∫ X, (w X : ℂ) * (conj (F X) * F (S X)) ∂μ).re ≤
      ∫ X, w X * ‖F X‖ ^ 2 ∂μ := by
  let G (x : X) := (w x : ℂ) * (conj (F x) * F (S x))
  let Q (x : X) := w x * ‖F x‖ ^ 2
  let U (x : X) := (Q x + Q (S x)) / 2
  have hG : Integrable G μ := by
    refine (integrable_const (M * (C * C))).mono'
      ((Complex.continuous_ofReal.measurable.comp hw).mul
        ((Complex.continuous_conj.measurable.comp hF).mul (hF.comp S.measurable))).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    unfold G
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw₀ x), Complex.norm_conj]
    exact mul_le_mul (hwB x) (mul_le_mul (hFB x) (hFB (S x)) (norm_nonneg _) hC)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((hw₀ x).trans (hwB x))
  have hQ : Integrable Q μ := by
    refine (integrable_const (M * C ^ 2)).mono' (hw.mul (hF.norm.pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    unfold Q
    rw [Real.norm_of_nonneg (mul_nonneg (hw₀ x) (sq_nonneg _))]
    exact mul_le_mul (hwB x) (pow_le_pow_left₀ (norm_nonneg _) (hFB x) 2) (sq_nonneg _)
      ((hw₀ x).trans (hwB x))
  have hQ' : Integrable (fun x ↦ Q (S x)) μ := hS.integrable_comp_of_integrable hQ
  have hU : Integrable U μ := (hQ.add hQ').div_const 2
  have hPt (x : X) : (G x).re ≤ U x := by
    have hInner : (conj (F x) * F (S x)).re ≤ ‖F x‖ * ‖F (S x)‖ := by
      simpa only [norm_mul, Complex.norm_conj] using Complex.re_le_norm (conj (F x) * F (S x))
    have hYoung : ‖F x‖ * ‖F (S x)‖ ≤ (‖F x‖ ^ 2 + ‖F (S x)‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖F x‖ - ‖F (S x)‖)]
    simp only [G, U, Q, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hSym]
    rw [← mul_add, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hInner.trans hYoung) (hw₀ x)
  have hEq : (∫ x, Q (S x) ∂μ) = ∫ x, Q x ∂μ := hS.integral_comp S.measurableEmbedding Q
  change (∫ X, G X ∂μ).re ≤ ∫ X, Q X ∂μ
  calc
    _ = ∫ X, (G X).re ∂μ := (Complex.reCLM.integral_comp_comm hG).symm
    _ ≤ ∫ X, U X ∂μ := integral_mono hG.re hU hPt
    _ = _ := by
      change (∫ X, (Q X + Q (S X)) / 2 ∂μ) = _
      rw [integral_div, integral_add hQ hQ', hEq]
      ring

set_option maxHeartbeats 2200000 in
/-- Each single-particle exchange overlap is bounded by the diagonal
occupation weight of its partner. The identity exchange contributes the
square of the inserted wave. -/
theorem singletonCreation_swap_overlap_le (b : Box) (m : ℕ)
    {g : Torus b.side → ℝ} (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x)
    {M : ℝ} (hgB : ∀ x, g x ≤ M) (F : Configuration (b.withParticles m) → ℂ)
    (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C) (hFB : ∀ X, ‖F X‖ ≤ C)
    (i : Fin (m + 1)) :
    let B := b.withParticles (m + 1)
    let V := coldUnprojectedCreationWave b m 1 (fun _ x ↦ (g x : ℂ)) F
    let root := Fin.last m
    (∫ X, conj (V X) * V (relabelConfiguration B (Equiv.swap root i) X)).re ≤
      ∫ X : Configuration B, (g (X root) * g (X i)) * ‖F (Fin.init X)‖ ^ 2 := by
  intro B V root
  let S := relabelConfiguration B (Equiv.swap root i)
  let w (X : Configuration B) := g (X root) * g (X i)
  let H (X : Configuration B) := F (Fin.init X)
  have hS := measurePreserving_relabelConfiguration B (Equiv.swap root i)
  have hw : Measurable w := (hg.comp (measurable_pi_apply root)).mul (hg.comp (measurable_pi_apply i))
  have hw₀ (X) : 0 ≤ w X := mul_nonneg (hg₀ _) (hg₀ _)
  have hSym (X) : w (S X) = w X := by
    simp only [w, S, relabelConfiguration_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]
  have hwB (X) : w X ≤ M * M := mul_le_mul (hgB _) (hgB _) (hg₀ _) ((hg₀ (X root)).trans (hgB _))
  have hInit : Measurable (fun X : Configuration B ↦ (Fin.init X : Configuration (b.withParticles m))) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (Fin.castSucc j)
  have hH : Measurable H := hF.comp hInit
  have h := overlap_of_invariant_weight_le volume S hS hw hw₀ hSym hwB hH hC (fun X ↦ hFB (Fin.init X))
  refine le_of_eq_of_le ?_ h
  apply congrArg Complex.re
  apply integral_congr_ae
  refine Eventually.of_forall fun X ↦ ?_
  change conj (V X) * V (S X) = (w X : ℂ) * (conj (H X) * H (S X))
  have hi : Equiv.swap root i (Fin.last m) = i := Equiv.swap_apply_left root i
  simp only [V, coldUnprojectedCreationWave_singleton, S, relabelConfiguration_apply, hi,
    map_mul, Complex.conj_ofReal, w, H, Complex.ofReal_mul, root]
  ring

set_option maxHeartbeats 1800000 in
/-- The one-ring and one-string upper bound of the normalized
permutation overlap for the physical attached singleton wave. -/
theorem singletonCreation_swap_sum_le_ring_add_strings
    (b : Box) (m : ℕ) {g : Torus b.side → ℝ} (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x)
    {M : ℝ} (hgB : ∀ x, g x ≤ M) (F : Configuration (b.withParticles m) → ℂ)
    (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C) (hFB : ∀ X, ‖F X‖ ≤ C) :
    let B := b.withParticles (m + 1)
    let V := coldUnprojectedCreationWave b m 1 (fun _ x ↦ (g x : ℂ)) F
    let root := Fin.last m
    (∑ i : Fin B.particles, ∫ X, conj (V X) *
        V (relabelConfiguration B (Equiv.swap root i) X)).re ≤
      (∫ x, g x ^ 2) * (∫ Y, ‖F Y‖ ^ 2) +
        ∑ j : Fin m, (∫ x, g x) * (∫ Y, g (Y j) * ‖F Y‖ ^ 2) := by
  intro B V root
  let A := b.withParticles m
  let μ : Measure (Torus b.side) := volume
  let ν : Measure (Configuration A) := volume
  let C₀ (i : Fin (m + 1)) := ∫ X, conj (V X) * V (relabelConfiguration B (Equiv.swap root i) X)
  let W (i : Fin (m + 1)) := ∫ X : Configuration B, (g (X root) * g (X i)) * ‖F (Fin.init X)‖ ^ 2
  have hSplit := measurePreserving_markedLast_split b m
  have hChange (p : Torus b.side → ℝ) (q : Configuration A → ℝ) (hp : Measurable p) (hq : Measurable q) :
      (∫ X : Configuration B, p (X root) * q (Fin.init X)) = (∫ x, p x ∂μ) * ∫ Y, q Y ∂ν := by
    have hInt : Measurable (fun a : Torus b.side × Configuration A ↦ p a.1 * q a.2) :=
      (hp.comp measurable_fst).mul (hq.comp measurable_snd)
    calc
      _ = ∫ a : Torus b.side × Configuration A, p a.1 * q a.2 ∂μ.prod ν := by
        rw [← hSplit.map_eq, integral_map hSplit.measurable.aemeasurable hInt.aestronglyMeasurable]
      _ = _ := integral_prod_mul p q
  have hRing : W root = (∫ x, g x ^ 2 ∂μ) * ∫ Y, ‖F Y‖ ^ 2 ∂ν := by
    unfold W
    simp only [← pow_two]
    exact hChange _ _ (hg.pow_const 2) (hF.norm.pow_const 2)
  have hStrings (j : Fin m) : W j.castSucc =
      (∫ x, g x ∂μ) * ∫ Y, g (Y j) * ‖F Y‖ ^ 2 ∂ν := by
    unfold W
    simp only [mul_assoc]
    exact hChange _ _ hg ((hg.comp (measurable_pi_apply j)).mul (hF.norm.pow_const 2))
  change (∑ i : Fin (m + 1), C₀ i).re ≤ _
  rw [show (∑ i : Fin (m + 1), C₀ i).re = ∑ i, (C₀ i).re from map_sum Complex.reCLM _ _]
  calc
    _ ≤ ∑ i, W i := Finset.sum_le_sum fun i _ ↦ singletonCreation_swap_overlap_le b m hg hg₀ hgB F hF hC hFB i
    _ = _ := by
      rw [Fin.sum_univ_castSucc, hRing]
      simp only [hStrings, add_comm]
      rfl

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The first anti-normal degree has a ring contribution and a
position-diagonal string contribution for the actual compressed
hard-sphere creator. -/
theorem singletonCreation_adjoint_norm_sq_le_ring_add_strings
    (b : Box) (m : ℕ) (a : {a : ℝ // 0 < a})
    (u : Lp ℂ 2 (volume : Measure (Torus b.side)))
    {g : Torus b.side → ℝ} (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x) {M : ℝ} (hM : 0 ≤ M)
    (hgB : ∀ x, g x ≤ M) (hgEq : u =ᵐ[volume] fun x ↦ (g x : ℂ))
    (v : HardSphereL2 (b.withParticles m) a.val) (F : Configuration (b.withParticles m) → ℂ)
    (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C) (hFB : ∀ X, ‖F X‖ ≤ C)
    (hFEq : v.val.val =ᵐ[volume] F)
    (hSym : ∀ τ Y, F (relabelConfiguration (b.withParticles m) τ Y) = F Y) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    letI := completeSpace_hardSphereSector A a.val
    letI := completeSpace_hardSphereSector B a.val
    let D : HardSphereL2 B a.val →L[ℂ] HardSphereL2 A a.val :=
      hardSphereSmearedAnnihilationProduct b a.val m 1 (fun _ ↦ u)
    ‖(ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HardSphereL2 B a.val) (F := HardSphereL2 A a.val) D) v‖ ^ 2 ≤
      (∫ x, g x ^ 2) * (∫ Y, ‖F Y‖ ^ 2) +
        ∑ j : Fin m, (∫ x, g x) * (∫ Y, g (Y j) * ‖F Y‖ ^ 2) := by
  intro A B D
  have : CompleteSpace (HardSphereL2 A a.val) := completeSpace_hardSphereSector A a.val
  have : CompleteSpace (HardSphereL2 B a.val) := completeSpace_hardSphereSector B a.val
  let G : Fin 1 → Torus b.side → ℂ := fun _ x ↦ (g x : ℂ)
  have hG : ∀ i, Measurable (G i) := fun _ ↦ Complex.continuous_ofReal.measurable.comp hg
  have hGB : ∀ i x, ‖G i x‖ ≤ M := fun _ x ↦ by
    change ‖(g x : ℂ)‖ ≤ M
    rw [Complex.norm_real, Real.norm_of_nonneg (hg₀ x)]
    exact hgB x
  have hAdj := hardSphereSmearedAnnihilationProduct_adjoint_norm_sq_le_permutation_integral b m 1 a
    (fun _ ↦ u) G hM hG hGB (fun _ ↦ hgEq) v F hF hFB hFEq
  let V := coldUnprojectedCreationWave b m 1 G F
  let P : ℝ := (((B.particles.factorial : ℂ)⁻¹ *
    ∑ σ : Equiv.Perm (Fin B.particles), ∫ X, conj (V X) * V (relabelConfiguration B σ X)).re)
  let R := (∑ i : Fin B.particles, ∫ X, conj (V X) *
    V (relabelConfiguration B (Equiv.swap (Fin.last m) i) X)).re
  have hBound : ‖(ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HardSphereL2 B a.val)
      (F := HardSphereL2 A a.val) D) v‖ ^ 2 ≤ ((m + 1).descFactorial 1 : ℝ) * P := hAdj
  have hP : ((m + 1).descFactorial 1 : ℝ) * P = R := by
    rw [Nat.descFactorial_one]
    exact singletonCreation_permutation_sum_eq_swap_sum b m G F hSym
  exact (hBound.trans_eq hP).trans
    (singletonCreation_swap_sum_le_ring_add_strings b m hg hg₀ hgB F hF hC hFB)

end
end BoseEinstein
