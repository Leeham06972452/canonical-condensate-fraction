import BoseEinstein.DirichletForm
import BoseEinstein.SmoothCutoff

/-!
# Density of the hard-sphere Dirichlet tests

Symmetric periodic cutoffs exhaust the collision-free region. Multiplying
the Fourier occupation waves by these cutoffs gives a total family in
the hard-sphere Hilbert space.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private theorem continuous_relabelConfiguration (b : Box) (σ : Equiv.Perm (Fin b.particles)) :
    Continuous (relabelConfiguration b σ : Configuration b → Configuration b) :=
  continuous_pi (fun i ↦ by simpa only [relabelConfiguration_apply] using
    (continuous_apply (σ i) : Continuous (fun X : Configuration b ↦ X (σ i))))

private def liftRelabel (b : Box) (σ : Equiv.Perm (Fin b.particles)) :
    LiftedConfiguration b →L[ℝ] LiftedConfiguration b :=
  ContinuousLinearMap.pi (fun i ↦ ContinuousLinearMap.proj (σ i))

private theorem relabel_projectConfiguration (b : Box) (σ : Equiv.Perm (Fin b.particles))
    (X : LiftedConfiguration b) :
    relabelConfiguration b σ (projectConfiguration b X) = projectConfiguration b (liftRelabel b σ X) := by
  funext i j
  simp only [relabelConfiguration_apply, projectConfiguration, liftRelabel,
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]

private theorem exists_symmetricHardSphereCutoffs (b : Box) (a : ℝ) :
    ∃ χ : ℕ → C(Configuration b, ℝ),
      (∀ n, ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦ χ n (projectConfiguration b X))) ∧
      (∀ n, tsupport (χ n : Configuration b → ℝ) ⊆ hardSphereDomain b a) ∧
      (∀ n σ X, χ n (relabelConfiguration b σ X) = χ n X) ∧
      ∀ X ∈ hardSphereDomain b a, ∀ᶠ n in atTop, χ n X = 1 := by
  obtain ⟨χ, hs, hsupport, he⟩ := exists_smooth_cutoffs b (isOpen_hardSphereDomain b a)
  let f (n : ℕ) : C(Configuration b, ℝ) :=
    ⟨fun X ↦ ∏ σ : Equiv.Perm (Fin b.particles), χ n (relabelConfiguration b σ X),
      continuous_finsetProd _ (fun σ _ ↦ (χ n).continuous.comp (continuous_relabelConfiguration b σ))⟩
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro n
    change ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦
      ∏ σ : Equiv.Perm (Fin b.particles), χ n (relabelConfiguration b σ (projectConfiguration b X)))
    have h (s : Finset (Equiv.Perm (Fin b.particles))) :
        ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦
          ∏ σ ∈ s, χ n (relabelConfiguration b σ (projectConfiguration b X))) := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using contDiff_const
      | insert σ s hσ ih =>
        simp only [Finset.prod_insert hσ]
        refine ContDiff.mul ?_ ih
        simp_rw [relabel_projectConfiguration]
        exact (hs n).comp (liftRelabel b σ).contDiff
    exact h Finset.univ
  · intro n
    have hsub : Function.support (f n : Configuration b → ℝ) ⊆
        Function.support (χ n : Configuration b → ℝ) := by
      intro X hX
      change f n X ≠ 0 at hX
      change χ n X ≠ 0
      intro hz
      apply hX
      change (∏ σ : Equiv.Perm (Fin b.particles), χ n (relabelConfiguration b σ X)) = 0
      apply Finset.prod_eq_zero (i := 1) (Finset.mem_univ _)
      have hId : relabelConfiguration b (1 : Equiv.Perm (Fin b.particles)) X = X := by
        funext i
        simp
      rwa [hId]
    exact (closure_mono hsub).trans (hsupport n)
  · intro n τ X
    have hcomp (σ : Equiv.Perm (Fin b.particles)) :
        relabelConfiguration b σ (relabelConfiguration b τ X) = relabelConfiguration b (τ * σ) X := by
      funext i
      simp only [relabelConfiguration_apply, Equiv.Perm.mul_apply]
    change (∏ σ : Equiv.Perm (Fin b.particles), χ n (relabelConfiguration b σ (relabelConfiguration b τ X))) =
      ∏ σ : Equiv.Perm (Fin b.particles), χ n (relabelConfiguration b σ X)
    simp_rw [hcomp]
    exact Equiv.prod_comp (Equiv.mulLeft τ) (fun σ ↦ χ n (relabelConfiguration b σ X))
  · intro X hX
    have h (σ : Equiv.Perm (Fin b.particles)) :
        ∀ᶠ n in atTop, χ n (relabelConfiguration b σ X) = 1 :=
      he _ ((relabelConfiguration_mem_hardSphereDomain b a σ X).2 hX)
    filter_upwards [Filter.eventually_all.2 h] with n hn
    change (∏ σ : Equiv.Perm (Fin b.particles), χ n (relabelConfiguration b σ X)) = 1
    simp only [hn, Finset.prod_const_one]

private theorem toLp_isBosonic_of_invariant_mul (b : Box)
    (χ : C(Configuration b, ℝ)) (hχ : ∀ σ X, χ (relabelConfiguration b σ X) = χ X)
    {ψ : Configuration b → ℂ}
    (hψ : ∀ σ : Equiv.Perm (Fin b.particles), (fun X : Configuration b ↦ ψ (fun i ↦ X (σ i))) =ᵐ[volume] ψ)
    (h : MemLp (fun X ↦ (χ X : ℂ) * ψ X) 2 (volume : Measure (Configuration b))) :
    IsBosonic b (h.toLp _) := by
  intro σ
  have hcomp := h.coeFn_toLp.comp_tendsto
    (measurePreserving_relabelConfiguration b σ).quasiMeasurePreserving.tendsto_ae
  filter_upwards [hcomp, h.coeFn_toLp, hψ σ] with X hCX hX hrel
  have heq : relabelConfiguration b σ X = fun i ↦ X (σ i) := funext (relabelConfiguration_apply b σ X)
  change (h.toLp _) (relabelConfiguration b σ X) = (χ (relabelConfiguration b σ X) : ℂ) *
    ψ (relabelConfiguration b σ X) at hCX
  rw [← heq, hCX, hχ, heq, hrel, hX]

private def unnormalizedOccupationWave (b : Box) (n : Occupation b.particles) : C(Configuration b, ℂ) :=
  ∑ k : AssignmentFiber n, configurationWave b k.val

private theorem unnormalizedOccupationWave_invariant (b : Box) (n : Occupation b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b) :
    unnormalizedOccupationWave b n (relabelConfiguration b σ X) = unnormalizedOccupationWave b n X := by
  let e : AssignmentFiber n ≃ AssignmentFiber n :=
    ⟨fun k ↦ ⟨k.val ∘ σ.symm, (assignmentOccupation_perm k.val σ.symm).trans k.property⟩,
      fun k ↦ ⟨k.val ∘ σ, (assignmentOccupation_perm k.val σ).trans k.property⟩,
      fun k ↦ Subtype.ext (funext fun i ↦ by simp),
      fun k ↦ Subtype.ext (funext fun i ↦ by simp)⟩
  simp only [unnormalizedOccupationWave, ContinuousMap.sum_apply, configurationWave_relabel]
  exact e.sum_comp (fun k ↦ configurationWave b k.val X)

private theorem unnormalizedOccupationWave_toLp (b : Box) (n : Occupation b.particles) :
    ContinuousMap.toLp 2 volume ℂ (unnormalizedOccupationWave b n) =
      ∑ k : AssignmentFiber n, configurationFourierBasis b k.val := by
  simp only [unnormalizedOccupationWave, map_sum, configurationFourierBasis_apply, configurationFourierVector]

private theorem orthogonal_cutoff_occupation (b : Box) (a : {a : ℝ // 0 < a})
    (χ : C(Configuration b, ℝ))
    (hχ : ∀ σ X, χ (relabelConfiguration b σ X) = χ X)
    (hχs : ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦ χ (projectConfiguration b X)))
    (hχsupport : tsupport (χ : Configuration b → ℝ) ⊆ hardSphereDomain b a.val)
    (ψ : HardSphereL2 b a.val) (hψ : ∀ v, ⟪hardSphereFormEmbedding b a v, ψ⟫_ℂ = 0)
    (h : MemLp (fun X ↦ (χ X : ℂ) * ψ.val.val X) 2 (volume : Measure (Configuration b)))
    (n : Occupation b.particles) :
    ⟪occupationBasis b n, (⟨h.toLp _, (mem_bosonicSubmodule b _).2
      (toLp_isBosonic_of_invariant_mul b χ hχ ((mem_bosonicSubmodule b _).1 ψ.val.property) h)⟩ :
        BosonicL2 b)⟫_ℂ = 0 := by
  let F := unnormalizedOccupationWave b n
  have hF : F ∈ Submodule.span ℂ (Set.range (configurationWave b)) :=
    Submodule.sum_mem _ (fun k _ ↦ Submodule.subset_span ⟨k.val, rfl⟩)
  let φ (X : Configuration b) := (χ X : ℂ) * F X
  have hφ : ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦ φ (projectConfiguration b X)) :=
    (Complex.ofRealCLM.contDiff.comp hχs).mul (contDiff_of_mem_configurationWave_span b hF)
  have hsupp : tsupport φ ⊆ (Interaction.hardSphere a).allowed b := by
    have hs : Function.support φ ⊆ Function.support (χ : Configuration b → ℝ) := by
      intro X hX
      change φ X ≠ 0 at hX
      change χ X ≠ 0
      intro hz
      exact hX (by simp [φ, hz])
    exact (closure_mono hs).trans hχsupport
  let test := SmoothTest.ofContDiff b (.hardSphere a) φ hφ hsupp
  have hsym : IsBosonic b test.jet.1 := by
    exact toLp_isBosonic_of_invariant_mul b χ hχ
      (fun σ ↦ Eventually.of_forall (fun X ↦ by
        have heq : (fun i ↦ X (σ i)) = relabelConfiguration b σ X :=
          (funext (relabelConfiguration_apply b σ X)).symm
        change F (fun i ↦ X (σ i)) = F X
        rw [heq]
        exact unnormalizedOccupationWave_invariant b n σ X)) test.memLp
  have htest : test.jet ∈ formDomain b (.hardSphere a) :=
    ⟨subset_closure ⟨test, rfl⟩, hsym⟩
  let u : hilbertFormDomain b (.hardSphere a) :=
    ⟨(hilbertJetEquiv b).symm test.jet, (mem_hilbertFormDomain b _ _).2 (by simpa using htest)⟩
  have hu : (hardSphereFormEmbedding b a u).val.val = test.jet.1 := by
    rw [hardSphereFormEmbedding_val, formEmbedding_val]
    exact congrArg Prod.fst ((hilbertJetEquiv b).apply_symm_apply test.jet)
  have hz := hψ u
  change ⟪(hardSphereFormEmbedding b a u).val.val, ψ.val.val⟫_ℂ = 0 at hz
  rw [hu] at hz
  have hinner : ⟪ContinuousMap.toLp 2 volume ℂ F, h.toLp _⟫_ℂ =
      ⟪test.jet.1, ψ.val.val⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) volume F, h.coeFn_toLp, test.memLp.coeFn_toLp]
      with X hFX hgX htX
    rw [RCLike.inner_apply, RCLike.inner_apply, hFX, hgX]
    change test.jet.1 X = φ X at htX
    rw [htX]
    change ((χ X : ℂ) * ψ.val.val X) * conj (F X) = ψ.val.val X * conj ((χ X : ℂ) * F X)
    rw [map_mul, Complex.conj_ofReal]
    ring
  rw [hz, unnormalizedOccupationWave_toLp] at hinner
  rw [occupationBasis_apply]
  change ⟪occupationWave b n, h.toLp _⟫_ℂ = 0
  rw [occupationWave, inner_smul_left, hinner, mul_zero]

/-- The form core is dense in the exactly supported bosonic Hilbert space. -/
theorem denseRange_hardSphereFormEmbedding (b : Box) (a : {a : ℝ // 0 < a}) :
    DenseRange (hardSphereFormEmbedding b a) := by
  let K := (hardSphereFormEmbedding b a).range
  change Dense (K : Set (HardSphereL2 b a.val))
  have horth : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro ψ hψ
    have hψ' (u : hilbertFormDomain b (.hardSphere a)) :
        ⟪hardSphereFormEmbedding b a u, ψ⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).1 hψ _ ⟨u, rfl⟩
    obtain ⟨χ, hχs, hχsupport, hχ, hχone⟩ := exists_symmetricHardSphereCutoffs b a.val
    have hzero (j : ℕ) : ∀ᵐ X ∂(volume : Measure (Configuration b)), (χ j X : ℂ) * ψ.val.val X = 0 := by
      have htop : MemLp (fun X ↦ (χ j X : ℂ)) ∞ (volume : Measure (Configuration b)) :=
        memLp_top_of_bound (Complex.continuous_ofReal.comp (χ j).continuous).aestronglyMeasurable
          ‖χ j‖ (Eventually.of_forall (fun X ↦ by
            rw [Complex.norm_real]
            exact (χ j).norm_coe_le_norm X))
      have h := (ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 2 htop (Lp.memLp ψ.val.val)
      let Q : BosonicL2 b := ⟨h.toLp _, (mem_bosonicSubmodule b _).2
        (toLp_isBosonic_of_invariant_mul b (χ j) (hχ j) ((mem_bosonicSubmodule b _).1 ψ.val.property) h)⟩
      have hQ : Q = 0 := by
        apply (occupationBasis b).repr.injective
        apply lp.ext
        funext n
        rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply]
        exact orthogonal_cutoff_occupation b a (χ j) (hχ j) (hχs j) (hχsupport j) ψ hψ' h n
      have hq : h.toLp _ = 0 := congrArg Subtype.val hQ
      filter_upwards [h.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure (Configuration b))] with X hX hz
      rw [hq, hz] at hX
      exact hX.symm
    apply Subtype.ext
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [ae_all_iff.2 hzero, (mem_hardSphereSubmodule b a.val ψ.val).1 ψ.property,
      Lp.coeFn_zero ℂ 2 (volume : Measure (Configuration b))] with X hX hout hz
    change ψ.val.val X = (0 : ConfigurationL2 b) X
    rw [hz, Pi.zero_apply]
    by_cases hallowed : X ∈ hardSphereDomain b a.val
    · obtain ⟨j, hj⟩ := (hχone X hallowed).exists
      simpa only [hj, Complex.ofReal_one, one_mul] using hX j
    · exact hout hallowed
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
    ← Submodule.orthogonal_orthogonal_eq_closure, horth, Submodule.bot_orthogonal_eq_top]
  rfl

end
end BoseEinstein
