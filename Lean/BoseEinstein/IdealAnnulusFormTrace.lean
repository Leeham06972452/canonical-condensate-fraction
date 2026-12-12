import BoseEinstein.TraceFromEigen
import BoseEinstein.BoundedForm
import BoseEinstein.IdealAnnulusBesselTrace

/-!
# Canonical partition lower bounds from form-domain trials

A finite orthonormal family of trial vectors contributes its diagonal
Boltzmann weights to a lower bound on the partition function. The
argument works with form-domain expectations, so trials can have
Dirichlet support.
-/

namespace BoseEinstein

open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section

private theorem spectralEnergy_le_of_form {ι V H : Type*}
    [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : HilbertBasis ι ℂ H) (E : ι → ℝ) (hE : ∀ i, 0 ≤ E i)
    (J : V →ₗ[ℂ] H) (Q : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (u : ι → V)
    (hQ : ∀ v, 0 ≤ (Q v v).re)
    (hQsymm : ∀ v w, conj (Q v w) = Q w v)
    (hJ : ∀ i, J (u i) = B i)
    (hWeak : ∀ i v, Q (u i) v = (E i : ℂ) * ⟪B i, J v⟫_ℂ)
    (v : V) :
    ∃ e, HasSum (fun i ↦ E i * ‖B.repr (J v) i‖ ^ 2) e ∧ e ≤ (Q v v).re := by
  classical
  let c (i : ι) := ⟪B i, J v⟫_ℂ
  have hc (i : ι) : c i = B.repr (J v) i := (B.repr_apply_apply _ _).symm
  have hfin (s : Finset ι) : ∑ i ∈ s, E i * ‖B.repr (J v) i‖ ^ 2 ≤ (Q v v).re := by
    let p := ∑ i ∈ s, c i • u i
    have hproj (i : ι) (hi : i ∈ s) : ⟪B i, J p⟫_ℂ = c i := by
      simp only [p, map_sum, map_smul, inner_sum, inner_smul_right, hJ,
        orthonormal_iff_ite.1 B.orthonormal, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq, ite_eq_left hi]
    have hpair (w : V) : Q p w = ∑ i ∈ s, conj (c i) * ((E i : ℂ) * ⟪B i, J w⟫_ℂ) := by
      simp only [p, LinearMap.map_sum₂, LinearMap.map_smulₛₗ₂, smul_eq_mul, hWeak]
    have hoff : Q p (v - p) = 0 := by
      rw [hpair]
      apply Finset.sum_eq_zero
      intro i hi
      rw [map_sub, inner_sub_right, hproj i hi, ← show c i = ⟪B i, J v⟫_ℂ from rfl,
        sub_self, mul_zero, mul_zero]
    have hoff' : Q (v - p) p = 0 := by
      rw [← hQsymm, hoff, map_zero]
    have hsq : (Q p p).re = ∑ i ∈ s, E i * ‖B.repr (J v) i‖ ^ 2 := by
      rw [hpair]
      change Complex.reCLM.toLinearMap (∑ i ∈ s, _) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      change (conj (c i) * ((E i : ℂ) * ⟪B i, J p⟫_ℂ)).re = _
      rw [hproj i hi, show conj (c i) * ((E i : ℂ) * c i) = (E i : ℂ) * (conj (c i) * c i) by ring,
        Complex.conj_mul', hc, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hsum : Q v v = Q p p + Q (v - p) (v - p) := by
      calc
        Q v v = Q (p + (v - p)) (p + (v - p)) := by rw [add_sub_cancel]
        _ = _ := by rw [LinearMap.map_add₂, map_add, map_add, hoff, hoff', add_zero, zero_add]
    rw [← hsq, hsum, Complex.add_re]
    exact le_add_of_nonneg_right (hQ _)
  have hs := summable_of_sum_le (fun i ↦ mul_nonneg (hE i) (sq_nonneg _)) hfin
  exact ⟨_, hs.hasSum, hs.tsum_le_of_sum_le hfin⟩

private def formPairing {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (J : V →ₗ[ℂ] H) (P : H →ₗ[ℂ] H) :
    V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ _ _ (fun u w ↦ ⟪u, w⟫_ℂ - ⟪J u, J w⟫_ℂ + ⟪P (J u), J w⟫_ℂ)
    (fun _ _ _ ↦ by simp only [map_add, inner_add_left]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, inner_smul_left]; ring)
    (fun _ _ _ ↦ by simp only [map_add, inner_add_right]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, RingHom.id_apply, inner_smul_right]; ring)

private theorem formPairing_symm {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (J : V →ₗ[ℂ] H) (P : H →ₗ[ℂ] H)
    (hP : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ) (v w : V) :
    conj (formPairing J P v w) = formPairing J P w v := by
  change conj (⟪v, w⟫_ℂ - ⟪J v, J w⟫_ℂ + ⟪P (J v), J w⟫_ℂ) =
    ⟪w, v⟫_ℂ - ⟪J w, J v⟫_ℂ + ⟪P (J w), J v⟫_ℂ
  rw [map_add, map_sub, inner_conj_symm, inner_conj_symm, inner_conj_symm, hP]

set_option maxHeartbeats 650000 in
private theorem hardSphere_spectralEnergy_le_form (b : Box) (a : {a : ℝ // 0 < a})
    (trial : hilbertFormDomain b (.hardSphere a)) :
    ∃ e, HasSum (fun i ↦ hardSphereEigenenergy b a i *
      ‖(hardSphereEigenbasis b a).repr (hardSphereFormEmbedding b a trial) i‖ ^ 2) e ∧
      e ≤ quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b trial.val) := by
  let J := (hardSphereFormEmbedding b a).toLinearMap
  let Q := formPairing J 0
  have hpair (x y : hilbertFormDomain b (.hardSphere a)) :
      Q x y = ∑ p : Direction b, ⟪(hilbertJetEquiv b x.val).2 p, (hilbertJetEquiv b y.val).2 p⟫_ℂ := by
    change ⟪x.val, y.val⟫_ℂ - ⟪(hilbertJetEquiv b x.val).1, (hilbertJetEquiv b y.val).1⟫_ℂ +
      ⟪(0 : HardSphereL2 b a.val), J y⟫_ℂ = _
    rw [hilbertJet_inner, add_sub_cancel_left, inner_zero_left, add_zero]
  have hdiag (x : hilbertFormDomain b (.hardSphere a)) :
      (Q x x).re = quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b x.val) := by
    rw [hpair]
    change Complex.reCLM.toLinearMap (∑ p : Direction b, _) = _
    rw [map_sum, quadraticEnergy]
    simp only [Interaction.pairEnergy, zero_mul, integral_zero, add_zero]
    apply Finset.sum_congr rfl
    intro p _
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) ((hilbertJetEquiv b x.val).2 p)).symm
  have hWeak (i : HardSphereEigenIndex b a) (x : hilbertFormDomain b (.hardSphere a)) :
      Q (hardSphereEigenform b a i) x =
        (hardSphereEigenenergy b a i : ℂ) * ⟪hardSphereEigenbasis b a i, J x⟫_ℂ := by
    rw [hpair, hardSphereEigenform_weakEq b a i x]
    congr 1
    change ⟪J (hardSphereEigenform b a i), J x⟫_ℂ = _
    rw [show J (hardSphereEigenform b a i) = hardSphereEigenbasis b a i from
      hardSphereFormEmbedding_hardSphereEigenform b a i]
  obtain ⟨e, he, hle⟩ := spectralEnergy_le_of_form (hardSphereEigenbasis b a) (hardSphereEigenenergy b a)
    (hardSphereEigenenergy_nonneg b a) J Q (hardSphereEigenform b a)
    (fun x ↦ (hdiag x).symm ▸ quadraticEnergy_nonneg b (.hardSphere a) _)
    (formPairing_symm J 0 (by simp)) (hardSphereFormEmbedding_hardSphereEigenform b a) hWeak trial
  exact ⟨e, he, hle.trans_eq (hdiag trial)⟩

/-- Hard-sphere form-domain trials provide a lower bound for the physical
canonical trace without requiring operator-domain regularity. -/
theorem hardSpherePartitionFunction_ge_of_formTrials {Ω : Type*}
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
    (trial : Ω → hilbertFormDomain b (.hardSphere a)) (energy : Ω → ℝ)
    (hTrial : Orthonormal ℂ (hardSphereFormEmbedding b a ∘ trial))
    (hEnergy : ∀ α, quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b (trial α).val) ≤ energy α) :
    partitionFunction energy T ≤ interactionPartitionFunction b (.hardSphere a) T := by
  refine (boltzmannTraceComparison (hardSphereEigenbasis b a) (hardSphereFormEmbedding b a ∘ trial)
    hTrial T (hardSphereEigenenergy b a) energy (hardSphereBoltzmannTrace b a T).1 fun α ↦ ?_).2
  obtain ⟨e, he, hle⟩ := hardSphere_spectralEnergy_le_form b a (trial α)
  exact ⟨e, he, hle.trans (hEnergy α)⟩

private theorem kineticCoordinate_inner (b : Box) (ψ : (freeHamiltonian b).domain)
    (u w : KineticFormCoordinates b) (hu : kineticFormEmbedding b u = ψ.val) :
    ⟪u, w⟫_ℂ = ⟪freeHamiltonian b ψ + ψ.val, kineticFormEmbedding b w⟫_ℂ := by
  let B := (occupationBasis b).repr
  rw [← B.inner_map_map (freeHamiltonian b ψ + ψ.val) (kineticFormEmbedding b w),
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  let a := Real.sqrt (occupationKineticEnergy b.side n + 1)
  have ha : 0 < a := Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (occupationKineticEnergy_nonneg b.side n) zero_lt_one)
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hs : (a : ℂ) ^ 2 = (occupationKineticEnergy b.side n : ℂ) + 1 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt
      (add_nonneg (occupationKineticEnergy_nonneg b.side n) zero_le_one), Complex.ofReal_add, Complex.ofReal_one]
  have hrepr (z : KineticFormCoordinates b) :
      B (kineticFormEmbedding b z) n = (a : ℂ)⁻¹ * z n := by
    rw [show B = (occupationBasis b).repr from rfl, repr_kineticFormEmbedding, kineticFormWeight,
      Complex.ofReal_inv]
  have hψ : B ψ.val n = (a : ℂ)⁻¹ * u n := by rw [← hu, hrepr]
  have hshift : B (freeHamiltonian b ψ + ψ.val) n = (a : ℂ) * u n := by
    simp only [map_add, lp.coeFn_add, Pi.add_apply]
    rw [show B = (occupationBasis b).repr from rfl, repr_freeHamiltonian_apply,
      show (occupationBasis b).repr ψ.val n = B ψ.val n from rfl, hψ]
    calc
      _ = ((occupationKineticEnergy b.side n : ℂ) + 1) * ((a : ℂ)⁻¹ * u n) := by ring
      _ = _ := by
        rw [← hs, sq, mul_assoc (a : ℂ) (a : ℂ), ← mul_assoc (a : ℂ) (a : ℂ)⁻¹,
          mul_inv_cancel₀ haC, one_mul]
  rw [hshift, hrepr]
  change ⟪u n, w n⟫_ℂ = ⟪(a : ℂ) • u n, (a : ℂ)⁻¹ • w n⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, mul_inv_cancel₀ haC, one_mul]

set_option maxHeartbeats 850000 in
private theorem bounded_spectralEnergy_le_form (b : Box) (v : BoundedRepulsion)
    (trial : hilbertFormDomain b (.bounded v)) :
    ∃ e, HasSum (fun i ↦ boundedEigenenergy b v i *
      ‖(boundedEigenbasis b v).repr (formEmbedding b (.bounded v) trial) i‖ ^ 2) e ∧
      e ≤ quadraticEnergy b (.bounded v) (hilbertJetEquiv b trial.val) := by
  let J := (kineticFormEmbedding b).toLinearMap
  let P := (bosonicPairOperator b (.bounded v)).toLinearMap
  let Q := formPairing J P
  have hP (x y : BosonicL2 b) : ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (isSelfAdjoint_bosonicPairOperator b (.bounded v))) x y
  have hdiag (x : KineticFormCoordinates b) :
      (Q x x).re = ‖x‖ ^ 2 - ‖J x‖ ^ 2 + (⟪J x, P (J x)⟫_ℂ).re := by
    change (⟪x, x⟫_ℂ - ⟪J x, J x⟫_ℂ + ⟪P (J x), J x⟫_ℂ).re = _
    rw [hP, Complex.add_re, Complex.sub_re,
      show (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 from (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm,
      show (⟪J x, J x⟫_ℂ).re = ‖J x‖ ^ 2 from (norm_sq_eq_re_inner (𝕜 := ℂ) (J x)).symm]
  have hQ (x : KineticFormCoordinates b) : 0 ≤ (Q x x).re := by
    rw [hdiag]
    exact add_nonneg ((kineticForm_hasSum b x).nonneg fun n ↦
      mul_nonneg (occupationKineticEnergy_nonneg b.side n) (sq_nonneg _))
      (bosonicPairOperator_inner_nonneg b (.bounded v) (J x))
  let B := boundedEigenbasis b v
  let ψ (i : BoundedEigenIndex b v) : (boundedHamiltonian b v).domain :=
    ⟨B i, boundedEigenbasis_mem_boundedHamiltonianDomain b v i⟩
  choose u hu using (fun i ↦ (mem_range_kineticFormEmbedding_iff b (B i)).2
    (freeHamiltonian_inner_re_hasSum b (ψ i)).summable)
  have hWeak (i : BoundedEigenIndex b v) (w : KineticFormCoordinates b) :
      Q (u i) w = (boundedEigenenergy b v i : ℂ) * ⟪B i, J w⟫_ℂ := by
    have hJ : J (u i) = (ψ i).val := hu i
    change ⟪u i, w⟫_ℂ - ⟪J (u i), J w⟫_ℂ + ⟪P (J (u i)), J w⟫_ℂ = _
    rw [kineticCoordinate_inner b (ψ i) (u i) w (hu i)]
    change ⟪freeHamiltonian b (ψ i) + (ψ i).val, J w⟫_ℂ - ⟪J (u i), J w⟫_ℂ +
      ⟪P (J (u i)), J w⟫_ℂ = _
    rw [hJ, inner_add_left, add_sub_cancel_right, ← inner_add_left]
    change ⟪boundedHamiltonian b v (ψ i), J w⟫_ℂ = _
    have hH : boundedHamiltonian b v (ψ i) = (boundedEigenenergy b v i : ℂ) • B i :=
      boundedHamiltonian_boundedEigenbasis b v i
    rw [hH]
    exact (inner_smul_left (𝕜 := ℂ) (B i) (J w) _).trans (by rw [Complex.conj_ofReal])
  have hE (i : BoundedEigenIndex b v) : 0 ≤ boundedEigenenergy b v i := by
    obtain ⟨e, he, hle⟩ := boundedEigenbasis_kineticExpectation_le b v i
    exact (he.nonneg fun n ↦ mul_nonneg (occupationKineticEnergy_nonneg b.side n) (sq_nonneg _)).trans hle
  obtain ⟨trial', htrial'⟩ := (mem_range_kineticFormEmbedding_iff b (formEmbedding b (.bounded v) trial)).2
    (formEmbedding_kinetic_hasSum b (.bounded v) trial).summable
  obtain ⟨e, he, hle⟩ := spectralEnergy_le_of_form B (boundedEigenenergy b v) hE J Q u hQ
    (formPairing_symm J P hP) hu hWeak trial'
  have ht : J trial' = formEmbedding b (.bounded v) trial := htrial'
  rw [ht] at he
  refine ⟨e, he, hle.trans_eq ?_⟩
  have hkin := ((kineticForm_hasSum b trial').congr_fun (fun n ↦ by rw [htrial'])).unique
    (formEmbedding_kinetic_hasSum b (.bounded v) trial)
  change ‖trial'‖ ^ 2 - ‖J trial'‖ ^ 2 =
    ∑ p : Direction b, ‖(hilbertJetEquiv b trial.val).2 p‖ ^ 2 at hkin
  rw [hdiag, hkin, ht]
  have h := quadraticEnergy_eq_fourier_pairing b (.bounded v) trial
  rw [(formEmbedding_kinetic_hasSum b (.bounded v) trial).tsum_eq] at h
  exact h.symm

/-- Bounded-potential form-domain trials provide a lower bound for the
physical canonical trace. -/
theorem boundedPartitionFunction_ge_of_formTrials {Ω : Type*}
    (b : Box) (v : BoundedRepulsion) (T : Temperature)
    (trial : Ω → hilbertFormDomain b (.bounded v)) (energy : Ω → ℝ)
    (hTrial : Orthonormal ℂ (formEmbedding b (.bounded v) ∘ trial))
    (hEnergy : ∀ α, quadraticEnergy b (.bounded v) (hilbertJetEquiv b (trial α).val) ≤ energy α) :
    partitionFunction energy T ≤ interactionPartitionFunction b (.bounded v) T := by
  refine (boltzmannTraceComparison (boundedEigenbasis b v) (formEmbedding b (.bounded v) ∘ trial)
    hTrial T (boundedEigenenergy b v) energy (boundedBoltzmannTrace b v T).1 fun α ↦ ?_).2
  obtain ⟨e, he, hle⟩ := bounded_spectralEnergy_le_form b v (trial α)
  exact ⟨e, he, hle.trans (hEnergy α)⟩

/-- Orthonormal bosonic form trials give the same trace inequality for both
interactions. In the hard-sphere case the form takes care of zero extension. -/
theorem interactionPartitionFunction_ge_of_formTrials {Ω : Type*}
    (b : Box) (v : Interaction) (T : Temperature) (trial : Ω → hilbertFormDomain b v)
    (energy : Ω → ℝ) (hTrial : Orthonormal ℂ (formEmbedding b v ∘ trial))
    (hEnergy : ∀ α, quadraticEnergy b v (hilbertJetEquiv b (trial α).val) ≤ energy α) :
    partitionFunction energy T ≤ interactionPartitionFunction b v T := by
  cases v with
  | bounded w => exact boundedPartitionFunction_ge_of_formTrials b w T trial energy hTrial hEnergy
  | hardSphere a =>
    have hTrial' : Orthonormal ℂ (hardSphereFormEmbedding b a ∘ trial) :=
      (hardSphereSubmodule b a.val).subtypeₗᵢ.orthonormal_comp_iff.1 (by
        change Orthonormal ℂ (fun α ↦ (hardSphereFormEmbedding b a (trial α)).val)
        change Orthonormal ℂ (fun α ↦ formEmbedding b (.hardSphere a) (trial α)) at hTrial
        simpa only [hardSphereFormEmbedding_val] using hTrial)
    exact hardSpherePartitionFunction_ge_of_formTrials b a T trial energy hTrial' hEnergy

set_option maxHeartbeats 550000 in
/-- A finite Bessel family of form-domain trials bounds the physical
partition function using the norm of each trial as its statistical weight. -/
theorem interactionPartitionFunction_ge_of_besselFormTrials {Ω : Type*} [Fintype Ω]
    (b : Box) (v : Interaction) (T : Temperature) (trial : Ω → hilbertFormDomain b v) (energy : Ω → ℝ)
    (hBessel : ∀ x : BosonicL2 b, (∑ α, ‖⟪formEmbedding b v (trial α), x⟫_ℂ‖ ^ 2) ≤ ‖x‖ ^ 2)
    (hEnergy : ∀ α, quadraticEnergy b v (hilbertJetEquiv b (trial α).val) ≤ energy α) :
    (∑ α, trialBoltzmannWeight T (‖formEmbedding b v (trial α)‖ ^ 2) (energy α)) ≤
      interactionPartitionFunction b v T := by
  cases v with
  | bounded w =>
    refine boltzmannTrace_lower_of_besselTrials T (boundedEigenbasis b w) (boundedEigenenergy b w)
      (boundedBoltzmannTrace b w T).1 (fun α ↦ formEmbedding b (.bounded w) (trial α)) energy
      (fun i ↦ ?_) (fun α ↦ ?_)
    · simp only [HilbertBasis.repr_apply_apply,
        norm_inner_symm (𝕜 := ℂ) (boundedEigenbasis b w i)]
      exact (hBessel (boundedEigenbasis b w i)).trans_eq
        (by rw [(boundedEigenbasis b w).orthonormal.norm_eq_one i, one_pow])
    · obtain ⟨m, hm, hle⟩ := bounded_spectralEnergy_le_form b w (trial α)
      exact ⟨m, hm, hle.trans (hEnergy α)⟩
  | hardSphere a =>
    let B := hardSphereEigenbasis b a
    let ψ (α : Ω) := hardSphereFormEmbedding b a (trial α)
    have hB (i : HardSphereEigenIndex b a) : (∑ α, ‖B.repr (ψ α) i‖ ^ 2) ≤ 1 := by
      simp only [HilbertBasis.repr_apply_apply, norm_inner_symm (𝕜 := ℂ) (B i)]
      change (∑ α, ‖⟪(ψ α).val, (B i).val⟫_ℂ‖ ^ 2) ≤ 1
      simp only [ψ, hardSphereFormEmbedding_val]
      exact (hBessel (B i).val).trans_eq (by
        change ‖B i‖ ^ 2 = 1
        rw [B.orthonormal.norm_eq_one i, one_pow])
    have hMean (α : Ω) : ∃ m, HasSum (fun i ↦ hardSphereEigenenergy b a i * ‖B.repr (ψ α) i‖ ^ 2) m ∧
        m ≤ energy α := by
      obtain ⟨m, hm, hle⟩ := hardSphere_spectralEnergy_le_form b a (trial α)
      exact ⟨m, hm, hle.trans (hEnergy α)⟩
    have h := boltzmannTrace_lower_of_besselTrials T B (hardSphereEigenenergy b a)
      (hardSphereBoltzmannTrace b a T).1 ψ energy hB hMean
    have hnorm (α : Ω) : ‖ψ α‖ = ‖formEmbedding b (.hardSphere a) (trial α)‖ := by
      change ‖(hardSphereFormEmbedding b a (trial α)).val‖ = _
      rw [hardSphereFormEmbedding_val]
    simpa only [hnorm, interactionPartitionFunction] using h

end
end BoseEinstein
