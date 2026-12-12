import BoseEinstein.CanonicalTerminalOccupationProjection
import BoseEinstein.CanonicalTerminalCoherentProjection

/-! # Symmetry and normality of the physical Cartesian cut states -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology
open private cutInsideReindex cutInsideMeasure_eq_pi cutBranchColumn
  hasSum_cutBranchColumn_norm_sq summable_cartesianCutBranchExpectation
  from BoseEinstein.CanonicalTerminalOccupationProjection
open private cartesianCutVolume memLp_cartesianCoherentAmplitude
  from BoseEinstein.CanonicalTerminalCoherentProjection

noncomputable section

variable (Q : Set (Fin 3 → ℝ))

private def cartesianCutRelabel (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    CartesianCutSector Q k →ₗᵢ[ℂ] CartesianCutSector Q k :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_piCongrLeft
    (fun _ : Fin k ↦ (volume : Measure (Fin 3 → ℝ)).restrict Q) σ.symm)

private theorem cartesianCutRelabel_ae (k : ℕ) (σ : Equiv.Perm (Fin k))
    (u : CartesianCutSector Q k) :
    cartesianCutRelabel Q k σ u =ᵐ[Measure.pi fun _ : Fin k ↦ (volume : Measure (Fin 3 → ℝ)).restrict Q]
      fun x ↦ u (x ∘ σ) := by
  have h := Lp.coeFn_compMeasurePreserving u (measurePreserving_piCongrLeft
    (fun _ : Fin k ↦ (volume : Measure (Fin 3 → ℝ)).restrict Q) σ.symm)
  refine h.trans (Eventually.of_forall fun x ↦ congrArg u ?_)
  funext i
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, Function.comp_apply]

private def cartesianCutSymmetryDifference (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    CartesianCutFock Q →L[ℂ] CartesianCutSector Q k :=
  ((cartesianCutRelabel Q k σ).toContinuousLinearMap - ContinuousLinearMap.id ℂ _).comp
    (lp.evalCLM ℂ (CartesianCutSector Q) 2 k)

/-- The closed subspace with symmetric position waves in every local sector. -/
def cartesianSymmetricFock : Submodule ℂ (CartesianCutFock Q) :=
  ⨅ k : ℕ, ⨅ σ : Equiv.Perm (Fin k), (cartesianCutSymmetryDifference Q k σ).ker

theorem mem_cartesianSymmetricFock_iff (u : CartesianCutFock Q) :
    u ∈ cartesianSymmetricFock Q ↔ ∀ k (σ : Equiv.Perm (Fin k)),
      cartesianCutRelabel Q k σ (u k) = u k := by
  simp only [cartesianSymmetricFock, Submodule.mem_iInf, LinearMap.mem_ker]
  refine forall_congr' fun k ↦ forall_congr' fun σ ↦ ?_
  change cartesianCutRelabel Q k σ (u k) - u k = 0 ↔ _
  exact sub_eq_zero

theorem isClosed_cartesianSymmetricFock : IsClosed (cartesianSymmetricFock Q : Set (CartesianCutFock Q)) := by
  simp only [cartesianSymmetricFock, Submodule.coe_iInf]
  exact isClosed_iInter fun k ↦ isClosed_iInter fun σ ↦ (cartesianCutSymmetryDifference Q k σ).isClosed_ker

instance : CompleteSpace (cartesianSymmetricFock Q) :=
  (isClosed_cartesianSymmetricFock Q).isComplete.completeSpace_coe

/-- Norm limits of finite-rank expectations carried by symmetric sectors. -/
def cartesianSymmetricNormalExpectations : Submodule ℂ (LocalExpectation (CartesianCutFock Q)) :=
  (Submodule.span ℂ (range (fun u : cartesianSymmetricFock Q ↦
    vectorExpectation (u : CartesianCutFock Q)))).topologicalClosure

private theorem vectorExpectation_mem_cartesianSymmetricNormalExpectations (u : CartesianCutFock Q)
    (hu : u ∈ cartesianSymmetricFock Q) :
    vectorExpectation u ∈ cartesianSymmetricNormalExpectations Q :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩)

private theorem cartesianSymmetricNormalExpectations_tsum_mem {ι : Type*}
    {f : ι → LocalExpectation (CartesianCutFock Q)} (hf : Summable f)
    (h : ∀ i, f i ∈ cartesianSymmetricNormalExpectations Q) :
    (∑' i, f i) ∈ cartesianSymmetricNormalExpectations Q :=
  (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hf.hasSum
    (Eventually.of_forall fun _ ↦ Submodule.sum_mem _ (fun i _ ↦ h i))

/-- A symmetric normal expectation is in the trace-class subspace of the
ambient labelled direct sum. -/
theorem cartesianSymmetricNormalExpectations_le_traceClassSubspace :
    cartesianSymmetricNormalExpectations Q ≤ localTraceClassSubspace := by
  unfold cartesianSymmetricNormalExpectations localTraceClassSubspace
  apply Submodule.topologicalClosure_mono
  exact Submodule.span_mono fun _ ⟨u, hu⟩ ↦ ⟨u.val, hu⟩

/-- Restriction of an ambient expectation to observables on the symmetric
Cartesian Fock space. -/
def restrictCartesianSymmetricExpectation :
    LocalExpectation (CartesianCutFock Q) →L[ℂ] LocalExpectation (cartesianSymmetricFock Q) :=
  liftLocalExpectation (cartesianSymmetricFock Q).subtypeL

/-- Compression preserves normality in the symmetric Hilbert space itself. -/
theorem restrictCartesianSymmetricExpectation_mem_traceClassSubspace
    (η : LocalExpectation (CartesianCutFock Q)) (hη : η ∈ localTraceClassSubspace) :
    restrictCartesianSymmetricExpectation Q η ∈ localTraceClassSubspace := by
  let S : Submodule ℂ (LocalExpectation (CartesianCutFock Q)) :=
    localTraceClassSubspace.comap (restrictCartesianSymmetricExpectation Q).toLinearMap
  have hS : IsClosed (S : Set (LocalExpectation (CartesianCutFock Q))) :=
    (Submodule.isClosed_topologicalClosure _).preimage (restrictCartesianSymmetricExpectation Q).continuous
  have hIncl : (localTraceClassSubspace : Submodule ℂ (LocalExpectation (CartesianCutFock Q))) ≤ S := by
    change closure (Submodule.span ℂ (range (vectorExpectation (H := CartesianCutFock Q))) :
      Set (LocalExpectation (CartesianCutFock Q))) ⊆ S
    apply hS.closure_subset_iff.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    change liftLocalExpectation (cartesianSymmetricFock Q).subtypeL (vectorExpectation u) ∈
      localTraceClassSubspace
    rw [liftLocalExpectation_vector]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self _))
  exact hIncl hη

/-- The restriction to symmetric observables determines the whole physical
expectation on the ambient labelled space. -/
theorem lift_restrictCartesianSymmetricExpectation (η : LocalExpectation (CartesianCutFock Q))
    (hη : η ∈ cartesianSymmetricNormalExpectations Q) :
    liftLocalExpectation (cartesianSymmetricFock Q).orthogonalProjectionOnto
      (restrictCartesianSymmetricExpectation Q η) = η := by
  let L := (liftLocalExpectation (cartesianSymmetricFock Q).orthogonalProjectionOnto).comp
    (restrictCartesianSymmetricExpectation Q)
  let D := L - ContinuousLinearMap.id ℂ _
  have hIncl : cartesianSymmetricNormalExpectations Q ≤ D.ker := by
    unfold cartesianSymmetricNormalExpectations
    change closure (Submodule.span ℂ (range (fun u : cartesianSymmetricFock Q ↦
      vectorExpectation (u : CartesianCutFock Q))) : Set (LocalExpectation (CartesianCutFock Q))) ⊆ D.ker
    apply D.isClosed_ker.closure_subset_iff.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    change L (vectorExpectation (u : CartesianCutFock Q)) - vectorExpectation u.val = 0
    rw [sub_eq_zero]
    change liftLocalExpectation (cartesianSymmetricFock Q).orthogonalProjectionOnto
      (liftLocalExpectation (cartesianSymmetricFock Q).subtypeL (vectorExpectation u.val)) = _
    rw [liftLocalExpectation_vector, liftLocalExpectation_vector]
    congr 1
    rw [← (cartesianSymmetricFock Q).adjoint_orthogonalProjectionOnto, ContinuousLinearMap.adjoint_adjoint,
      (cartesianSymmetricFock Q).adjoint_orthogonalProjectionOnto]
    change (cartesianSymmetricFock Q).starProjection u.val = u.val
    exact (cartesianSymmetricFock Q).starProjection_eq_self_iff.2 u.property
  have h := hIncl hη
  change L η - η = 0 at h
  exact sub_eq_zero.mp h

/-- The particle-number observable on the symmetric Cartesian Fock space. -/
def cartesianSymmetricNumberProjection (k : ℕ) :
    cartesianSymmetricFock Q →L[ℂ] cartesianSymmetricFock Q :=
  compressLocalObservable (cartesianSymmetricFock Q).orthogonalProjectionOnto
    (cartesianCutNumberProjection Q k)

theorem restrictCartesianSymmetricExpectation_numberProjection
    (η : LocalExpectation (CartesianCutFock Q)) (hη : η ∈ cartesianSymmetricNormalExpectations Q)
    (k : ℕ) :
    restrictCartesianSymmetricExpectation Q η (cartesianSymmetricNumberProjection Q k) =
      η (cartesianCutNumberProjection Q k) :=
  congrArg (fun θ : LocalExpectation (CartesianCutFock Q) ↦ θ (cartesianCutNumberProjection Q k))
    (lift_restrictCartesianSymmetricExpectation Q η hη)

private theorem cartesianCutRelabel_single_mem (k : ℕ) (u : CartesianCutSector Q k)
    (hu : ∀ σ : Equiv.Perm (Fin k), cartesianCutRelabel Q k σ u = u) :
    lp.single 2 k u ∈ cartesianSymmetricFock Q := by
  rw [mem_cartesianSymmetricFock_iff]
  intro n σ
  by_cases hn : n = k
  · subst n
    rw [lp.single_apply_self, hu]
  · rw [lp.single_apply_ne _ _ _ hn]
    exact (cartesianCutRelabel Q n σ).map_zero

section Branches

variable (b : Box) {Q} (hQ : MeasurableSet Q)
  (hSub : Q ⊆ localHalfOpenCube 0 b.side.val)
  [IsFiniteMeasure ((volume : Measure (Fin 3 → ℝ)).restrict Q)]

private def permuteCutInside (S : Finset (Fin b.particles)) (σ : Equiv.Perm S) :
    LocalCubeInside b S ≃ᵐ LocalCubeInside b S :=
  MeasurableEquiv.piCongrLeft (fun _ ↦ Fin 3 → ℝ) σ.symm

private theorem permuteCutInside_apply (S : Finset (Fin b.particles)) (σ : Equiv.Perm S)
    (x : LocalCubeInside b S) (i : S) :
    permuteCutInside b S σ x i = x (σ i) := by
  simp [permuteCutInside, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

omit [IsFiniteMeasure (volume.restrict Q)] in
private theorem measurePreserving_permuteCutInside (S : Finset (Fin b.particles)) (σ : Equiv.Perm S) :
    MeasurePreserving (permuteCutInside b S σ) (cutInsideMeasure b S Q) (cutInsideMeasure b S Q) := by
  rw [cutInsideMeasure_eq_pi]
  exact measurePreserving_piCongrLeft (fun _ : S ↦ (volume : Measure (Fin 3 → ℝ)).restrict Q) σ.symm

private theorem localCubeCutJoin_permuteInside (S : Finset (Fin b.particles)) (σ : Equiv.Perm S)
    (p : LocalCubeInside b S × LocalCubeOutside b S) :
    localCubeCutJoin b S (permuteCutInside b S σ p.1, p.2) =
      relabelConfiguration b (Equiv.Perm.ofSubtype σ) (localCubeCutJoin b S p) := by
  classical
  funext i
  rw [relabelConfiguration_apply]
  by_cases hi : i ∈ S
  · rw [Equiv.Perm.ofSubtype_apply_of_mem σ hi, localCubeCutJoin_apply, localCubeCutJoin_apply]
    rw [dite_eq_left hi, dite_eq_left (σ ⟨i, hi⟩).property]
    change localTorusPositionProject b.side (permuteCutInside b S σ p.1 ⟨i, hi⟩) = _
    rw [permuteCutInside_apply]
  · rw [Equiv.Perm.ofSubtype_apply_of_not_mem σ hi, localCubeCutJoin_apply, localCubeCutJoin_apply]
    simp [hi]

include hQ hSub in
private theorem ae_cutWave_permuteInside (S : Finset (Fin b.particles)) (σ : Equiv.Perm S)
    (u : ConfigurationL2 b) (hu : IsBosonic b u) :
    ∀ᵐ p ∂localCubeCutMeasure b S Q,
      localCubeCutRestrict b S hQ hSub u (permuteCutInside b S σ p.1, p.2) =
        localCubeCutRestrict b S hQ hSub u p := by
  have hPerm : MeasurePreserving (fun p : LocalCubeInside b S × LocalCubeOutside b S ↦
      (permuteCutInside b S σ p.1, p.2)) (localCubeCutMeasure b S Q) (localCubeCutMeasure b S Q) :=
    (measurePreserving_permuteCutInside b (Q := Q) S σ).prod (MeasurePreserving.id _)
  have hRestr := ae_localCubeCutRestrict b S hQ hSub u
  have hBos := (measurePreserving_localCubeCutJoin b S hQ hSub).quasiMeasurePreserving.ae
    (ae_restrict_of_ae (hu (Equiv.Perm.ofSubtype σ)))
  filter_upwards [hRestr, hPerm.quasiMeasurePreserving.ae hRestr, hBos] with p hp hp' hU
  change _ = u (localCubeCutJoin b S p) at hp
  change _ = u (localCubeCutJoin b S (permuteCutInside b S σ p.1, p.2)) at hp'
  rw [hp, hp', localCubeCutJoin_permuteInside]
  rw [show relabelConfiguration b (Equiv.Perm.ofSubtype σ) (localCubeCutJoin b S p) =
    (fun i ↦ localCubeCutJoin b S p (Equiv.Perm.ofSubtype σ i)) by
      funext i
      exact relabelConfiguration_apply _ _ _ _]
  exact hU

include hQ hSub in
private theorem ae_cutColumn_permuteInside (S : Finset (Fin b.particles)) (σ : Equiv.Perm S)
    (u : ConfigurationL2 b) (hu : IsBosonic b u)
    (w : Lp ℂ 2 (cutOutsideMeasure b S Q)) :
    ∀ᵐ x ∂cutInsideMeasure b S Q,
      localExchangeOutputColumn (μ := cutInsideMeasure b S Q) (ν := cutOutsideMeasure b S Q)
        (localCubeCutRestrict b S hQ hSub u) w (permuteCutInside b S σ x) =
      localExchangeOutputColumn (μ := cutInsideMeasure b S Q) (ν := cutOutsideMeasure b S Q)
        (localCubeCutRestrict b S hQ hSub u) w x := by
  have hCol := localExchangeOutputColumn_ae (μ := cutInsideMeasure b S Q) (ν := cutOutsideMeasure b S Q)
    (localCubeCutRestrict b S hQ hSub u) w
  have hPerm := measurePreserving_permuteCutInside b (Q := Q) S σ
  have hU := Measure.ae_ae_of_ae_prod (ae_cutWave_permuteInside b hQ hSub S σ u hu)
  filter_upwards [hCol, hPerm.quasiMeasurePreserving.ae hCol, hU] with x hx hx' hU
  rw [hx, hx']
  exact integral_congr_ae (hU.mono fun y hy ↦ congrArg (_ * ·) hy)

omit [IsFiniteMeasure (volume.restrict Q)] in
private theorem ae_cutInsideReindex (S : Finset (Fin b.particles))
    (u : Lp ℂ 2 (cutInsideMeasure b S Q)) :
    let e : Fin S.card ≃ S := ((Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))).symm
    cutInsideReindex b S Q u =ᵐ[Measure.pi fun _ : Fin S.card ↦ (volume : Measure (Fin 3 → ℝ)).restrict Q]
      fun x ↦ u (x ∘ e.symm) := by
  intro e
  have h := measurePreserving_piCongrLeft
    (fun _ : S ↦ (volume : Measure (Fin 3 → ℝ)).restrict Q) e
  have h' := Lp.coeFn_compMeasurePreserving u ((cutInsideMeasure_eq_pi b S Q).symm ▸ h)
  refine h'.trans (Eventually.of_forall fun x ↦ congrArg u ?_)
  funext i
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, Function.comp_apply]

include hQ hSub in
private theorem reindexed_cutColumn_fixed (S : Finset (Fin b.particles))
    (u : ConfigurationL2 b) (hu : IsBosonic b u)
    (w : Lp ℂ 2 (cutOutsideMeasure b S Q)) (σ : Equiv.Perm (Fin S.card)) :
    let f := localExchangeOutputColumn (μ := cutInsideMeasure b S Q) (ν := cutOutsideMeasure b S Q)
      (localCubeCutRestrict b S hQ hSub u) w
    cartesianCutRelabel Q S.card σ (cutInsideReindex b S Q f) = cutInsideReindex b S Q f := by
  intro f
  let e : Fin S.card ≃ S := ((Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))).symm
  let τ : Equiv.Perm S := (e.symm.trans σ).trans e
  let μ := Measure.pi fun _ : Fin S.card ↦ (volume : Measure (Fin 3 → ℝ)).restrict Q
  have hφ : MeasurePreserving (fun x : Fin S.card → Fin 3 → ℝ ↦ x ∘ e.symm) μ (cutInsideMeasure b S Q) := by
    rw [cutInsideMeasure_eq_pi]
    have h := measurePreserving_piCongrLeft (fun _ : S ↦ (volume : Measure (Fin 3 → ℝ)).restrict Q) e
    convert h using 1
    funext x i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, Function.comp_apply]
  have hσ : MeasurePreserving (fun x : Fin S.card → Fin 3 → ℝ ↦ x ∘ σ) μ μ := by
    have h := measurePreserving_piCongrLeft (fun _ : Fin S.card ↦ (volume : Measure (Fin 3 → ℝ)).restrict Q) σ.symm
    convert h using 1
    funext x i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, Function.comp_apply]
  have hCol := hφ.quasiMeasurePreserving.ae (ae_cutColumn_permuteInside b hQ hSub S τ u hu w)
  have hRe := ae_cutInsideReindex b S f
  apply Lp.ext
  filter_upwards [cartesianCutRelabel_ae Q S.card σ (cutInsideReindex b S Q f),
    hRe, hσ.quasiMeasurePreserving.ae hRe, hCol] with x hx hx' hx'' hfx
  change cutInsideReindex b S Q f x = f (x ∘ e.symm) at hx'
  change cutInsideReindex b S Q f (x ∘ σ) = f ((x ∘ σ) ∘ e.symm) at hx''
  rw [hx, hx', hx'']
  change f (permuteCutInside b S τ (x ∘ e.symm)) = f (x ∘ e.symm) at hfx
  convert hfx using 2
  funext i
  simp [permuteCutInside_apply, τ, Function.comp_apply]

variable {I J : Finset (Fin b.particles) → Type*} [∀ S, Countable (I S)]
  (A : ∀ S, HilbertBasis (I S) ℂ (Lp ℂ 2 (cutInsideMeasure b S Q)))
  (B : ∀ S, HilbertBasis (J S) ℂ (Lp ℂ 2 (cutOutsideMeasure b S Q)))

include A in
/-- Taking the partial trace in the exterior cannot break the permutation
symmetry of the particles in the local cube. -/
theorem cartesianCutWaveExpectation_mem_symmetricNormal (u : ConfigurationL2 b)
    (hu : IsBosonic b u) :
    cartesianCutWaveExpectation b hQ hSub B u ∈ cartesianSymmetricNormalExpectations Q := by
  rw [cartesianCutWaveExpectation]
  apply Submodule.sum_mem
  intro S _
  apply cartesianSymmetricNormalExpectations_tsum_mem Q
    (summable_cartesianCutBranchExpectation b hQ hSub A B u S)
  intro j
  apply vectorExpectation_mem_cartesianSymmetricNormalExpectations Q
  apply cartesianCutRelabel_single_mem Q
  exact reindexed_cutColumn_fixed b hQ hSub S u hu (B S j)

include A in
private theorem cartesianCutWaveExpectation_id (u : ConfigurationL2 b) :
    cartesianCutWaveExpectation b hQ hSub B u (ContinuousLinearMap.id ℂ (CartesianCutFock Q)) =
      (‖u‖ ^ 2 : ℝ) := by
  let M := ContinuousLinearMap.id ℂ (CartesianCutFock Q)
  let eval : LocalExpectation (CartesianCutFock Q) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ M
  change eval (∑ S : Finset (Fin b.particles), ∑' j,
    vectorExpectation (lp.single 2 S.card (cutBranchColumn b hQ hSub B u S j))) = _
  rw [map_sum, ← sum_norm_localCubeCutRestrict_sq b hQ hSub u, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [eval.map_tsum (summable_cartesianCutBranchExpectation b hQ hSub A B u S)]
  have h := (hasSum_cutBranchColumn_norm_sq b hQ hSub A B u S).mapL Complex.ofRealCLM
  refine (tsum_congr (fun j ↦ ?_)).trans h.tsum_eq
  let f := lp.single 2 S.card (cutBranchColumn b hQ hSub B u S j)
  change ⟪f, f⟫_ℂ = (‖cutBranchColumn b hQ hSub B u S j‖ ^ 2 : ℝ)
  rw [inner_self_eq_norm_sq_to_K]
  have hF : ‖f‖ = ‖cutBranchColumn b hQ hSub B u S j‖ :=
    lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞)) S.card (cutBranchColumn b hQ hSub B u S j)
  rw [hF, Complex.ofReal_pow]
  rfl

include A in
private theorem cartesianCutSpectralExpectation_mem_symmetricNormal {K : Type*}
    (p : K → ℝ) (ψ : K → ConfigurationL2 b) (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (hψ : ∀ i, ‖ψ i‖ = 1) (hBos : ∀ i, IsBosonic b (ψ i)) :
    cartesianCutSpectralExpectation b hQ hSub B p ψ ∈ cartesianSymmetricNormalExpectations Q := by
  rw [cartesianCutSpectralExpectation]
  refine cartesianSymmetricNormalExpectations_tsum_mem Q
    (Summable.of_norm_bounded hs (fun i ↦ ?_))
    (fun i ↦ Submodule.smul_mem _ _ (cartesianCutWaveExpectation_mem_symmetricNormal b hQ hSub A B _ (hBos i)))
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hp i)]
  refine mul_le_of_le_one_right (hp i) ((norm_cartesianCutWaveExpectation_le b hQ hSub A B _).trans ?_)
  rw [hψ i, one_pow]

include A in
private theorem cartesianCutSpectralExpectation_id {K : Type*}
    (p : K → ℝ) (ψ : K → ConfigurationL2 b) (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1)
    (hψ : ∀ i, ‖ψ i‖ = 1) :
    cartesianCutSpectralExpectation b hQ hSub B p ψ (ContinuousLinearMap.id ℂ (CartesianCutFock Q)) = 1 := by
  let M := ContinuousLinearMap.id ℂ (CartesianCutFock Q)
  let eval : LocalExpectation (CartesianCutFock Q) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ M
  have hS : Summable (fun i ↦ (p i : ℂ) • cartesianCutWaveExpectation b hQ hSub B (ψ i)) := by
    refine Summable.of_norm_bounded hs.summable (fun i ↦ ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hp i)]
    refine mul_le_of_le_one_right (hp i) ((norm_cartesianCutWaveExpectation_le b hQ hSub A B _).trans ?_)
    rw [hψ i, one_pow]
  change eval (∑' i, (p i : ℂ) • cartesianCutWaveExpectation b hQ hSub B (ψ i)) = _
  rw [eval.map_tsum hS]
  have h := hs.mapL Complex.ofRealCLM
  refine (tsum_congr (fun i ↦ ?_)).trans (h.tsum_eq.trans Complex.ofReal_one)
  change (p i : ℂ) * cartesianCutWaveExpectation b hQ hSub B (ψ i) M = (p i : ℂ)
  rw [cartesianCutWaveExpectation_id b hQ hSub A B, hψ i, one_pow, Complex.ofReal_one, mul_one]

include A in
/-- For both interactions the physical local state is a symmetric
trace-class expectation on the common Cartesian space. -/
theorem canonicalCartesianCutExpectation_mem_symmetricNormal
    (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) :
    canonicalCartesianCutExpectation b hQ hSub B v T ∈ cartesianSymmetricNormalExpectations Q := by
  cases v with
  | bounded u =>
    let p (i : BoundedEigenIndex b u) :=
      boltzmannWeight (boundedEigenenergy b u) T i / interactionPartitionFunction b (.bounded u) T
    let ψ (i : BoundedEigenIndex b u) := (boundedEigenbasis b u i).val
    change cartesianCutSpectralExpectation b hQ hSub B p ψ ∈ _
    exact cartesianCutSpectralExpectation_mem_symmetricNormal b hQ hSub A B p ψ
      (fun i ↦ div_nonneg (boltzmannWeight_pos (boundedEigenenergy b u) T i).le hZ.le)
      ((boundedBoltzmannTrace b u T).1.div_const _) (boundedEigenbasis b u).orthonormal.norm_eq_one
      (fun i ↦ (mem_bosonicSubmodule b _).mp (boundedEigenbasis b u i).property)
  | hardSphere a =>
    let p (i : HardSphereEigenIndex b a) :=
      boltzmannWeight (hardSphereEigenenergy b a) T i / interactionPartitionFunction b (.hardSphere a) T
    let ψ (i : HardSphereEigenIndex b a) := (hardSphereEigenvector b a i).val
    change cartesianCutSpectralExpectation b hQ hSub B p ψ ∈ _
    exact cartesianCutSpectralExpectation_mem_symmetricNormal b hQ hSub A B p ψ
      (fun i ↦ div_nonneg (boltzmannWeight_pos (hardSphereEigenenergy b a) T i).le hZ.le)
      ((hardSphereBoltzmannTrace b a T).1.div_const _) (orthonormal_hardSphereEigenvector b a).norm_eq_one
      (fun i ↦ (mem_bosonicSubmodule b _).mp (hardSphereEigenvector b a i).property)

include A in
/-- The canonical local partial trace has mass one for both interactions. -/
theorem canonicalCartesianCutExpectation_id
    (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) :
    canonicalCartesianCutExpectation b hQ hSub B v T (ContinuousLinearMap.id ℂ (CartesianCutFock Q)) = 1 := by
  cases v with
  | bounded u =>
    let p (i : BoundedEigenIndex b u) :=
      boltzmannWeight (boundedEigenenergy b u) T i / interactionPartitionFunction b (.bounded u) T
    let ψ (i : BoundedEigenIndex b u) := (boundedEigenbasis b u i).val
    have hSum : HasSum p 1 := by
      have h := (boundedBoltzmannTrace b u T).1.hasSum.div_const
        (interactionPartitionFunction b (.bounded u) T)
      change HasSum p (interactionPartitionFunction b (.bounded u) T /
        interactionPartitionFunction b (.bounded u) T) at h
      rwa [div_self hZ.ne'] at h
    exact cartesianCutSpectralExpectation_id b hQ hSub A B p ψ
      (fun i ↦ div_nonneg (boltzmannWeight_pos (boundedEigenenergy b u) T i).le hZ.le)
      hSum (boundedEigenbasis b u).orthonormal.norm_eq_one
  | hardSphere a =>
    let p (i : HardSphereEigenIndex b a) :=
      boltzmannWeight (hardSphereEigenenergy b a) T i / interactionPartitionFunction b (.hardSphere a) T
    let ψ (i : HardSphereEigenIndex b a) := (hardSphereEigenvector b a i).val
    have hSum : HasSum p 1 := by
      have h := (hardSphereBoltzmannTrace b a T).1.hasSum.div_const
        (interactionPartitionFunction b (.hardSphere a) T)
      change HasSum p (interactionPartitionFunction b (.hardSphere a) T /
        interactionPartitionFunction b (.hardSphere a) T) at h
      rwa [div_self hZ.ne'] at h
    exact cartesianCutSpectralExpectation_id b hQ hSub A B p ψ
      (fun i ↦ div_nonneg (boltzmannWeight_pos (hardSphereEigenenergy b a) T i).le hZ.le)
      hSum (orthonormal_hardSphereEigenvector b a).norm_eq_one

include A in
/-- The local Gibbs expectation is exactly the lift of its restriction to
the bosonic position sectors, so those sectors suffice for local state tests. -/
theorem canonicalCartesianCutExpectation_eq_symmetricLift
    (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) :
    liftLocalExpectation (cartesianSymmetricFock Q).orthogonalProjectionOnto
      (restrictCartesianSymmetricExpectation Q (canonicalCartesianCutExpectation b hQ hSub B v T)) =
      canonicalCartesianCutExpectation b hQ hSub B v T :=
  lift_restrictCartesianSymmetricExpectation Q _
    (canonicalCartesianCutExpectation_mem_symmetricNormal b hQ hSub A B v T hZ)

include A in
/-- The physical loop atom is measured on the actual bosonic local space. -/
theorem canonicalCartesianCutExpectation_symmetricNumberProjection
    (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) (k : ℕ) :
    (restrictCartesianSymmetricExpectation Q (canonicalCartesianCutExpectation b hQ hSub B v T)
      (cartesianSymmetricNumberProjection Q k)).re =
      (canonicalTerminalNumberLaw b v T (localTorusPositionLift b.side ⁻¹' Q)).real {k} := by
  rw [restrictCartesianSymmetricExpectation_numberProjection Q _
    (canonicalCartesianCutExpectation_mem_symmetricNormal b hQ hSub A B v T hZ),
    canonicalCartesianCutExpectation_numberProjection b hQ hSub A B v T hZ]

end Branches

/-- The coherent position vector lies in the same symmetric subspace as the
physical canonical reduction. -/
theorem cartesianCoherentFockVector_mem_symmetric
    {φ : (Fin 3 → ℝ) → ℂ} (hφ : Measurable φ)
    (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2) (cartesianCutVolume Q)) :
    cartesianCoherentFockVector hφ hφ₂ ∈ cartesianSymmetricFock Q := by
  rw [mem_cartesianSymmetricFock_iff]
  intro k σ
  let u := cartesianCoherentSector hφ hφ₂ k
  let μ := Measure.pi fun _ : Fin k ↦ cartesianCutVolume Q
  change cartesianCutRelabel Q k σ u = u
  have hRel : MeasurePreserving (fun x : Fin k → Fin 3 → ℝ ↦ x ∘ σ) μ μ := by
    have h := measurePreserving_piCongrLeft (fun _ : Fin k ↦ cartesianCutVolume Q) σ.symm
    convert h using 1
    funext x i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, Function.comp_apply]
  have hU : u =ᵐ[μ] coherentSectorAmplitude (cartesianCutVolume Q) φ k :=
    (memLp_cartesianCoherentAmplitude hφ hφ₂ k).coeFn_toLp
  apply Lp.ext
  filter_upwards [cartesianCutRelabel_ae Q k σ u, hU, hRel.quasiMeasurePreserving.ae hU]
    with x hx hU₁ hU₂
  rw [hx, hU₁, hU₂, coherentSectorAmplitude_relabel]

/-- The coherent vector regarded as a vector on the bosonic local space. -/
def cartesianSymmetricCoherentVector
    {φ : (Fin 3 → ℝ) → ℂ} (hφ : Measurable φ)
    (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2) (cartesianCutVolume Q)) :
    cartesianSymmetricFock Q :=
  ⟨cartesianCoherentFockVector hφ hφ₂, cartesianCoherentFockVector_mem_symmetric Q hφ hφ₂⟩

theorem cartesianSymmetricCoherentVector_numberProjection
    {φ : (Fin 3 → ℝ) → ℂ} (hφ : Measurable φ)
    (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2) (cartesianCutVolume Q)) (k : ℕ) :
    let ν := coherentIntensity (cartesianCutVolume Q) φ
    (vectorExpectation (cartesianSymmetricCoherentVector Q hφ hφ₂) (cartesianSymmetricNumberProjection Q k)).re =
      (coherentConfigurationWeight ν k * ν univ ^ k).toReal := by
  intro ν
  let u := cartesianSymmetricCoherentVector Q hφ hφ₂
  change (liftLocalExpectation (cartesianSymmetricFock Q).orthogonalProjectionOnto
    (vectorExpectation u) (cartesianCutNumberProjection Q k)).re = _
  rw [liftLocalExpectation_vector, (cartesianSymmetricFock Q).adjoint_orthogonalProjectionOnto]
  exact cartesianCoherentFockVector_numberProjection hφ hφ₂ k

end
end BoseEinstein
