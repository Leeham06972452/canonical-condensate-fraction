import BoseEinstein.CanonicalTerminalSymmetricCut
import BoseEinstein.FockModeMeasurement

/-! # Occupation coordinates for the actual symmetric Cartesian cut -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology
open private terminalMeshCoordinate measurePreserving_terminalMeshCoordinate
  from BoseEinstein.CanonicalDeletionTerminalCube
open private terminalMeshCoordinate_project from BoseEinstein.CanonicalTerminalOccupationRounding
open private cartesianCutRelabel cartesianCutRelabel_ae cartesianCutRelabel_single_mem
  from BoseEinstein.CanonicalTerminalSymmetricCut
open private cartesianCutVolume from BoseEinstein.CanonicalTerminalCoherentProjection

noncomputable section

private def terminalCartesianLift (L : SideLength) (x : Torus L) : Fin 3 → ℝ :=
  fun j ↦ terminalMeshCoordinate L (x j)

private theorem measurePreserving_terminalCartesianLift (L : SideLength) :
    MeasurePreserving (terminalCartesianLift L) (volume : Measure (Torus L))
      (volume.restrict (cartesianTerminalCube L.val)) := by
  change MeasurePreserving _ (Measure.pi (fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val))))
    ((Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ))).restrict (cartesianTerminalCube L.val))
  rw [cartesianTerminalCube, Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ (fun _ ↦ measurePreserving_terminalMeshCoordinate L)

private def terminalConfigurationLift (L : SideLength) (n : ℕ)
    (x : Configuration ⟨n, L⟩) : Fin n → Fin 3 → ℝ :=
  fun i ↦ terminalCartesianLift L (x i)

private def terminalConfigurationProject (L : SideLength) (n : ℕ)
    (x : Fin n → Fin 3 → ℝ) : Configuration ⟨n, L⟩ :=
  fun i ↦ localTorusPositionProject L (x i)

private theorem terminalConfigurationProject_lift (L : SideLength) (n : ℕ) (x : Configuration ⟨n, L⟩) :
    terminalConfigurationProject L n (terminalConfigurationLift L n x) = x := by
  funext i j
  exact terminalMeshCoordinate_project L (x i j)

private theorem measurePreserving_terminalConfigurationLift (L : SideLength) (n : ℕ) :
    MeasurePreserving (terminalConfigurationLift L n) (volume : Measure (Configuration ⟨n, L⟩))
      (Measure.pi fun _ : Fin n ↦ (volume : Measure (Fin 3 → ℝ)).restrict (cartesianTerminalCube L.val)) := by
  exact measurePreserving_pi _ _ (fun _ ↦ measurePreserving_terminalCartesianLift L)

private theorem measurePreserving_terminalConfigurationProject (L : SideLength) (n : ℕ) :
    MeasurePreserving (terminalConfigurationProject L n)
      (Measure.pi fun _ : Fin n ↦ (volume : Measure (Fin 3 → ℝ)).restrict (cartesianTerminalCube L.val))
      (volume : Measure (Configuration ⟨n, L⟩)) := by
  have hm : Measurable (terminalConfigurationProject L n) :=
    Measurable.of_eval fun i ↦ (continuous_localTorusPositionProject L).measurable.comp (measurable_pi_apply i)
  let h := measurePreserving_terminalConfigurationLift L n
  refine ⟨hm, ?_⟩
  rw [← h.map_eq, Measure.map_map hm h.measurable]
  rw [show terminalConfigurationProject L n ∘ terminalConfigurationLift L n = id from
    funext (terminalConfigurationProject_lift L n), Measure.map_id]

private def cartesianTorusSectorPull (L : SideLength) (n : ℕ) :
    CartesianCutSector (cartesianTerminalCube L.val) n →ₗᵢ[ℂ] ConfigurationL2 ⟨n, L⟩ :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_terminalConfigurationLift L n)

private theorem cartesianTorusSectorPull_surjective (L : SideLength) (n : ℕ) :
    Function.Surjective (cartesianTorusSectorPull L n) := by
  intro u
  let h := measurePreserving_terminalConfigurationLift L n
  let h' := measurePreserving_terminalConfigurationProject L n
  let v := Lp.compMeasurePreservingₗᵢ ℂ _ h' u
  refine ⟨v, Lp.ext ?_⟩
  filter_upwards [Lp.coeFn_compMeasurePreserving v h,
    h.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving u h')] with x hx hx'
  exact hx.trans (hx'.trans (congrArg u (terminalConfigurationProject_lift L n x)))

/-- The volume-preserving position chart identifies each local Cartesian
sector with the corresponding labelled periodic sector. -/
def cartesianTorusSectorEquiv (L : SideLength) (n : ℕ) :
    CartesianCutSector (cartesianTerminalCube L.val) n ≃ₗᵢ[ℂ] ConfigurationL2 ⟨n, L⟩ :=
  LinearIsometryEquiv.ofSurjective (cartesianTorusSectorPull L n) (cartesianTorusSectorPull_surjective L n)

private theorem cartesianTorusSectorEquiv_relabel (L : SideLength) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (u : CartesianCutSector (cartesianTerminalCube L.val) n) :
    cartesianTorusSectorEquiv L n (cartesianCutRelabel (cartesianTerminalCube L.val) n σ u) =
      relabelL2 ⟨n, L⟩ σ (cartesianTorusSectorEquiv L n u) := by
  let h := measurePreserving_terminalConfigurationLift L n
  let hσ := measurePreserving_relabelConfiguration ⟨n, L⟩ σ
  have hu := Lp.coeFn_compMeasurePreserving u h
  have hRel := cartesianCutRelabel_ae (cartesianTerminalCube L.val) n σ u
  have hPu := Lp.coeFn_compMeasurePreserving (cartesianCutRelabel (cartesianTerminalCube L.val) n σ u) h
  apply Lp.ext
  filter_upwards [hPu, h.quasiMeasurePreserving.ae hRel,
    Lp.coeFn_compMeasurePreserving (cartesianTorusSectorEquiv L n u) hσ,
    hσ.quasiMeasurePreserving.ae hu] with x hp hR hB hU
  exact hp.trans (hR.trans (by
    refine (congrArg u ?_).trans (hU.symm.trans hB.symm)
    funext i
    change terminalCartesianLift L (x (σ i)) =
      terminalCartesianLift L (relabelConfiguration ⟨n, L⟩ σ x i)
    rw [relabelConfiguration_apply]))

private theorem cartesianTorusSectorEquiv_bosonic_iff (L : SideLength) (n : ℕ)
    (u : CartesianCutSector (cartesianTerminalCube L.val) n) :
    cartesianTorusSectorEquiv L n u ∈ bosonicSubmodule ⟨n, L⟩ ↔
      ∀ σ : Equiv.Perm (Fin n), cartesianCutRelabel (cartesianTerminalCube L.val) n σ u = u := by
  rw [mem_bosonicSubmodule, isBosonic_iff_fixed]
  refine forall_congr' fun σ ↦ ?_
  rw [← cartesianTorusSectorEquiv_relabel]
  exact (cartesianTorusSectorEquiv L n).injective.eq_iff

private def modalCartesianSector (L : SideLength) (n : ℕ)
    (u : cartesianSymmetricFock (cartesianTerminalCube L.val)) : BosonicL2 ⟨n, L⟩ :=
  ⟨cartesianTorusSectorEquiv L n (u.val n),
    (cartesianTorusSectorEquiv_bosonic_iff L n _).mpr ((mem_cartesianSymmetricFock_iff _ _).mp u.property n)⟩

private def embedBosonicModalSector (L : SideLength) (n : ℕ) (u : BosonicL2 ⟨n, L⟩) :
    cartesianSymmetricFock (cartesianTerminalCube L.val) :=
  ⟨lp.single 2 n ((cartesianTorusSectorEquiv L n).symm u.val),
    cartesianCutRelabel_single_mem _ n _ ((cartesianTorusSectorEquiv_bosonic_iff L n _).mp
      (by simpa only [LinearIsometryEquiv.apply_symm_apply] using u.property))⟩

private def cartesianModalBasisVector (L : SideLength) (p : GrandOccupation) :
    cartesianSymmetricFock (cartesianTerminalCube L.val) :=
  embedBosonicModalSector L p.1 (occupationBasis ⟨p.1, L⟩ p.2)

private theorem inner_cartesianModalBasisVector (L : SideLength) (p : GrandOccupation)
    (u : cartesianSymmetricFock (cartesianTerminalCube L.val)) :
    ⟪cartesianModalBasisVector L p, u⟫_ℂ =
      ⟪occupationBasis ⟨p.1, L⟩ p.2, modalCartesianSector L p.1 u⟫_ℂ := by
  let B := occupationBasis ⟨p.1, L⟩
  let U := cartesianTorusSectorEquiv L p.1
  change ⟪lp.single 2 p.1 (U.symm (B p.2).val), u.val⟫_ℂ = ⟪(B p.2).val, U (u.val p.1)⟫_ℂ
  rw [lp.inner_single_left, ← U.inner_map_map, U.apply_symm_apply]

private theorem orthonormal_cartesianModalBasisVector (L : SideLength) :
    Orthonormal ℂ (cartesianModalBasisVector L) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨n, p⟩ ⟨m, q⟩
  change ⟪cartesianModalBasisVector L ⟨n, p⟩, cartesianModalBasisVector L ⟨m, q⟩⟫_ℂ = _
  rw [inner_cartesianModalBasisVector]
  by_cases h : n = m
  · subst m
    have hMode : modalCartesianSector L n (cartesianModalBasisVector L ⟨n, q⟩) =
        occupationBasis ⟨n, L⟩ q := by
      apply Subtype.ext
      change cartesianTorusSectorEquiv L n ((lp.single 2 n
        ((cartesianTorusSectorEquiv L n).symm (occupationBasis ⟨n, L⟩ q).val)) n) = _
      rw [lp.single_apply_self, LinearIsometryEquiv.apply_symm_apply]
    rw [hMode, orthonormal_iff_ite.mp (occupationBasis ⟨n, L⟩).orthonormal]
    simp
  · have hMode : modalCartesianSector L n (cartesianModalBasisVector L ⟨m, q⟩) = 0 := by
      apply Subtype.ext
      change cartesianTorusSectorEquiv L n ((lp.single 2 m
        ((cartesianTorusSectorEquiv L m).symm (occupationBasis ⟨m, L⟩ q).val)) n) = 0
      rw [lp.single_apply_ne _ _ _ h, map_zero]
    rw [hMode, inner_zero_right, ite_eq_right (fun he ↦ h (congrArg Sigma.fst he))]

private theorem cartesianModalBasisVector_orthogonal_eq_bot (L : SideLength) :
    (Submodule.span ℂ (range (cartesianModalBasisVector L)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  apply Subtype.ext
  apply lp.ext
  funext n
  have hSector : modalCartesianSector L n u = 0 := by
    let B := occupationBasis ⟨n, L⟩
    apply B.repr.injective
    apply lp.ext
    funext p
    have h := (Submodule.mem_orthogonal _ _).mp hu (cartesianModalBasisVector L ⟨n, p⟩)
      (Submodule.subset_span (mem_range_self (⟨n, p⟩ : GrandOccupation)))
    rw [inner_cartesianModalBasisVector] at h
    simpa only [HilbertBasis.repr_apply_apply, inner_zero_right] using h
  apply (cartesianTorusSectorEquiv L n).injective
  change cartesianTorusSectorEquiv L n (u.val n) = cartesianTorusSectorEquiv L n 0
  rw [map_zero]
  exact congrArg Subtype.val hSector

/-- A grand occupation basis on the actual symmetric local cut, obtained
sectorwise from the checked periodic occupation basis. -/
def cartesianModalBasis (L : SideLength) :
    HilbertBasis GrandOccupation ℂ (cartesianSymmetricFock (cartesianTerminalCube L.val)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_cartesianModalBasisVector L)
    (cartesianModalBasisVector_orthogonal_eq_bot L)

/-- The unitary map from symmetric sharp-cut position waves to the repository's
modal Fock amplitudes. -/
def cartesianModalFockEquiv (L : SideLength) :
    cartesianSymmetricFock (cartesianTerminalCube L.val) ≃ₗᵢ[ℂ] OccupationAmplitudes GrandOccupation :=
  (cartesianModalBasis L).repr

theorem cartesianModalFockEquiv_apply (L : SideLength)
    (u : cartesianSymmetricFock (cartesianTerminalCube L.val)) (p : GrandOccupation) :
    cartesianModalFockEquiv L u p = (occupationBasis ⟨p.1, L⟩).repr (modalCartesianSector L p.1 u) p.2 := by
  change (cartesianModalBasis L).repr u p = _
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, cartesianModalBasis,
    HilbertBasis.coe_mkOfOrthogonalEqBot, inner_cartesianModalBasisVector]

/-- Grand occupation coordinates are the finitely supported mode counts. -/
def grandOccupationCountsEquiv : GrandOccupation ≃ (Mode →₀ ℕ) where
  toFun p := p.2.counts
  invFun m := ⟨m.sum (fun _ n ↦ n), ⟨m, rfl⟩⟩
  left_inv p := grandOccupation_counts_injective (show _ = p.2.counts from rfl)
  right_inv _ := rfl

/-- The same physical local occupation basis with the index expected by the
Fock energy compactness theorem. -/
def cartesianModalCountsBasis (L : SideLength) :
    HilbertBasis (Mode →₀ ℕ) ℂ (cartesianSymmetricFock (cartesianTerminalCube L.val)) := by
  let f := cartesianModalBasisVector L ∘ grandOccupationCountsEquiv.symm
  have hF : range f = range (cartesianModalBasisVector L) := by
    ext u
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨grandOccupationCountsEquiv.symm j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨grandOccupationCountsEquiv j,
        congrArg (cartesianModalBasisVector L) (grandOccupationCountsEquiv.symm_apply_apply j)⟩
  refine HilbertBasis.mkOfOrthogonalEqBot ((orthonormal_cartesianModalBasisVector L).comp
    grandOccupationCountsEquiv.symm grandOccupationCountsEquiv.symm.injective) ?_
  change (Submodule.span ℂ (range f))ᗮ = ⊥
  rw [hF, cartesianModalBasisVector_orthogonal_eq_bot]

/-- The diagonal number projection in grand occupation amplitudes. -/
def grandOccupationNumberProjection (k : ℕ) :
    OccupationAmplitudes GrandOccupation →L[ℂ] OccupationAmplitudes GrandOccupation :=
  diagonalLp (fun p ↦ if p.1 = k then 1 else 0) zero_le_one (fun p ↦ by split <;> simp)

private theorem coe_cartesianSymmetricNumberProjection (Q : Set (Fin 3 → ℝ)) (k : ℕ)
    (u : cartesianSymmetricFock Q) :
    (cartesianSymmetricNumberProjection Q k u : CartesianCutFock Q) =
      lp.single 2 k (u.val k) := by
  let S := cartesianSymmetricFock Q
  let v : S := ⟨lp.single 2 k (u.val k),
    cartesianCutRelabel_single_mem Q k (u.val k) ((mem_cartesianSymmetricFock_iff Q _).mp u.property k)⟩
  rw [cartesianSymmetricNumberProjection, compressLocalObservable_apply,
    S.adjoint_orthogonalProjectionOnto]
  change (S.orthogonalProjectionOnto v.val : CartesianCutFock Q) = v.val
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- The physical cut number observable becomes exactly the diagonal
occupation-sector projector under the modal unitary. -/
theorem cartesianModalFockEquiv_numberProjection (L : SideLength) (k : ℕ)
    (u : cartesianSymmetricFock (cartesianTerminalCube L.val)) :
    cartesianModalFockEquiv L (cartesianSymmetricNumberProjection (cartesianTerminalCube L.val) k u) =
      grandOccupationNumberProjection k (cartesianModalFockEquiv L u) := by
  apply lp.ext
  funext p
  rcases p with ⟨n, p⟩
  change cartesianModalFockEquiv L _ ⟨n, p⟩ = grandOccupationNumberProjection k _ ⟨n, p⟩
  rw [cartesianModalFockEquiv_apply, grandOccupationNumberProjection, diagonalLp_apply_apply,
    cartesianModalFockEquiv_apply]
  by_cases h : n = k
  · subst n
    have hSector : modalCartesianSector L k (cartesianSymmetricNumberProjection (cartesianTerminalCube L.val) k u) =
        modalCartesianSector L k u := by
      apply Subtype.ext
      change cartesianTorusSectorEquiv L k
        ((cartesianSymmetricNumberProjection (cartesianTerminalCube L.val) k u).val k) = _
      rw [coe_cartesianSymmetricNumberProjection, lp.single_apply_self]
      rfl
    simp [hSector]
  · have hSector : modalCartesianSector L n (cartesianSymmetricNumberProjection (cartesianTerminalCube L.val) k u) = 0 := by
      apply Subtype.ext
      change cartesianTorusSectorEquiv L n
        ((cartesianSymmetricNumberProjection (cartesianTerminalCube L.val) k u).val n) = 0
      rw [coe_cartesianSymmetricNumberProjection, lp.single_apply_ne _ _ _ h, map_zero]
    simp [h, hSector]

/-- Transport a local position-space expectation to the modal Fock space. -/
def cartesianModalExpectation (L : SideLength) :
    LocalExpectation (cartesianSymmetricFock (cartesianTerminalCube L.val)) →L[ℂ]
      LocalExpectation (OccupationAmplitudes GrandOccupation) :=
  liftLocalExpectation (cartesianModalFockEquiv L).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem cartesianModalExpectation_mem_traceClassSubspace (L : SideLength)
    (η : LocalExpectation (cartesianSymmetricFock (cartesianTerminalCube L.val)))
    (hη : η ∈ localTraceClassSubspace) :
    cartesianModalExpectation L η ∈ localTraceClassSubspace := by
  let S : Submodule ℂ (LocalExpectation (cartesianSymmetricFock (cartesianTerminalCube L.val))) :=
    localTraceClassSubspace.comap (cartesianModalExpectation L).toLinearMap
  have hS : IsClosed (S : Set (LocalExpectation (cartesianSymmetricFock (cartesianTerminalCube L.val)))) :=
    (Submodule.isClosed_topologicalClosure _).preimage (cartesianModalExpectation L).continuous
  have hIncl : localTraceClassSubspace ≤ S := by
    change closure (Submodule.span ℂ (range (vectorExpectation
      (H := cartesianSymmetricFock (cartesianTerminalCube L.val)))) :
        Set (LocalExpectation (cartesianSymmetricFock (cartesianTerminalCube L.val)))) ⊆ S
    apply hS.closure_subset_iff.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    change cartesianModalExpectation L (vectorExpectation u) ∈ localTraceClassSubspace
    rw [cartesianModalExpectation, liftLocalExpectation_vector]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self _))
  exact hIncl hη

theorem cartesianModalExpectation_numberProjection (L : SideLength)
    (η : LocalExpectation (cartesianSymmetricFock (cartesianTerminalCube L.val))) (k : ℕ) :
    cartesianModalExpectation L η (grandOccupationNumberProjection k) =
      η (cartesianSymmetricNumberProjection (cartesianTerminalCube L.val) k) := by
  let U := cartesianModalFockEquiv L
  change η (compressLocalObservable U.symm.toContinuousLinearEquiv.toContinuousLinearMap
      (grandOccupationNumberProjection k)) = _
  congr 1
  rw [compressLocalObservable_apply, U.symm.adjoint_eq_symm]
  apply ContinuousLinearMap.ext
  intro u
  change U.symm (grandOccupationNumberProjection k (U u)) = _
  rw [← cartesianModalFockEquiv_numberProjection, LinearIsometryEquiv.symm_apply_apply]

section Physical

variable (L : SideLength) (b : Box)
  (hSub : cartesianTerminalCube L.val ⊆ localHalfOpenCube 0 b.side.val)
  {I J : Finset (Fin b.particles) → Type*} [∀ S, Countable (I S)]
  (A : ∀ S, HilbertBasis (I S) ℂ (Lp ℂ 2 (cutInsideMeasure b S (cartesianTerminalCube L.val))))
  (B : ∀ S, HilbertBasis (J S) ℂ (Lp ℂ 2 (cutOutsideMeasure b S (cartesianTerminalCube L.val))))

/-- The physical sharp-cut Gibbs state in the common grand occupation representation. -/
def canonicalCartesianModalExpectation (v : Interaction) (T : Temperature) :
    LocalExpectation (OccupationAmplitudes GrandOccupation) :=
  cartesianModalExpectation L (restrictCartesianSymmetricExpectation (cartesianTerminalCube L.val)
    (canonicalCartesianCutExpectation b (measurableSet_cartesianTerminalCube L.val) hSub B v T))

include A in
/-- Its modal number probability is precisely the physical phase-zero local
occupation atom. -/
theorem canonicalCartesianModalExpectation_numberProjection
    (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) (k : ℕ) :
    (canonicalCartesianModalExpectation L b hSub B v T (grandOccupationNumberProjection k)).re =
      (canonicalTerminalNumberLaw b v T (localTorusPositionLift b.side ⁻¹' cartesianTerminalCube L.val)).real {k} := by
  rw [canonicalCartesianModalExpectation, cartesianModalExpectation_numberProjection]
  exact canonicalCartesianCutExpectation_symmetricNumberProjection b
    (measurableSet_cartesianTerminalCube L.val) hSub A B v T hZ k

include A in
theorem canonicalCartesianModalExpectation_mem_traceClassSubspace (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) :
    canonicalCartesianModalExpectation L b hSub B v T ∈ localTraceClassSubspace := by
  apply cartesianModalExpectation_mem_traceClassSubspace
  apply restrictCartesianSymmetricExpectation_mem_traceClassSubspace
  apply cartesianSymmetricNormalExpectations_le_traceClassSubspace
  exact canonicalCartesianCutExpectation_mem_symmetricNormal b
    (measurableSet_cartesianTerminalCube L.val) hSub A B v T hZ

end Physical

/-- The coherent occupation mass is unchanged by the physical modal representation. -/
theorem cartesianModalCoherentVector_numberProjection (L : SideLength)
    {φ : (Fin 3 → ℝ) → ℂ} (hφ : Measurable φ)
    (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2) (cartesianCutVolume (cartesianTerminalCube L.val))) (k : ℕ) :
    let ν := coherentIntensity (cartesianCutVolume (cartesianTerminalCube L.val)) φ
    (vectorExpectation (cartesianModalFockEquiv L
      (cartesianSymmetricCoherentVector (cartesianTerminalCube L.val) hφ hφ₂))
        (grandOccupationNumberProjection k)).re = (coherentConfigurationWeight ν k * ν univ ^ k).toReal := by
  intro ν
  let u := cartesianSymmetricCoherentVector (cartesianTerminalCube L.val) hφ hφ₂
  let U := cartesianModalFockEquiv L
  have hV : cartesianModalExpectation L (vectorExpectation u) = vectorExpectation (U u) := by
    unfold cartesianModalExpectation
    rw [liftLocalExpectation_vector, LinearIsometryEquiv.adjoint_eq_symm]
    rfl
  change (vectorExpectation (U u) (grandOccupationNumberProjection k)).re = _
  rw [← hV, cartesianModalExpectation_numberProjection]
  exact cartesianSymmetricCoherentVector_numberProjection (cartesianTerminalCube L.val) hφ hφ₂ k

section MatrixLimits

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Uniformly bounded matrix-coefficient convergence is tested by every
normal expectation. The proof uses the norm closure of vector expectations,
so it applies to mixed normal states as well as vectors. -/
theorem tendsto_normalLocalExpectation_of_matrix {ι : Type*} {l : Filter ι}
    {M : ι → H →L[ℂ] H} {B : H →L[ℂ] H} {C : ℝ}
    (hNorm : ∀ᶠ i in l, ‖M i‖ ≤ C)
    (hMatrix : ∀ x y, Tendsto (fun i ↦ ⟪x, M i y⟫_ℂ) l (𝓝 ⟪x, B y⟫_ℂ))
    (η : LocalExpectation H) (hη : η ∈ localTraceClassSubspace) :
    Tendsto (fun i ↦ η (M i)) l (𝓝 (η B)) := by
  let V := Submodule.span ℂ (range (vectorExpectation (H := H)))
  have hOn (v : LocalExpectation H) (hv : v ∈ V) :
      Tendsto (fun i ↦ v (M i)) l (𝓝 (v B)) := by
    change v ∈ Submodule.span ℂ (range (vectorExpectation (H := H))) at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, rfl⟩ := hx
      exact hMatrix u u
    | zero => exact tendsto_const_nhds
    | add x y hx hy hX hY => exact hX.add hY
    | smul a x hx hX => exact hX.const_smul a
  change η ∈ closure (V : Set (LocalExpectation H)) at hη
  rw [Metric.tendsto_nhds]
  intro ε hε
  let D := max C ‖B‖ + 1
  have hD : 0 < D := add_pos_of_nonneg_of_pos ((norm_nonneg B).trans (le_max_right _ _)) zero_lt_one
  have hCD : C ≤ D := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hBD : ‖B‖ ≤ D := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨ξ, hξ, hDist⟩ := (Metric.mem_closure_iff (α := LocalExpectation H)
    (s := (V : Set (LocalExpectation H))) (a := η)).mp hη (ε / (3 * D))
    (div_pos hε (mul_pos (by norm_num) hD))
  have hSub : ‖η - ξ‖ < ε / (3 * D) := by
    rw [dist_eq_norm (E := LocalExpectation H)] at hDist
    exact hDist
  filter_upwards [hNorm, Metric.tendsto_nhds.mp (hOn ξ hξ) (ε / 3) (by positivity)] with i hi hξi
  have h₁ : dist (η (M i)) (ξ (M i)) < ε / 3 := by
    rw [dist_eq_norm, ← sub_apply]
    calc
      _ ≤ ‖η - ξ‖ * ‖M i‖ := (η - ξ).le_opNorm _
      _ ≤ ‖η - ξ‖ * D := mul_le_mul_of_nonneg_left (hi.trans hCD) (η - ξ).opNorm_nonneg
      _ < (ε / (3 * D)) * D := mul_lt_mul_of_pos_right hSub hD
      _ = ε / 3 := by field_simp
  have h₂ : dist (ξ B) (η B) < ε / 3 := by
    rw [dist_comm, dist_eq_norm, ← sub_apply]
    calc
      _ ≤ ‖η - ξ‖ * ‖B‖ := (η - ξ).le_opNorm _
      _ ≤ ‖η - ξ‖ * D := mul_le_mul_of_nonneg_left hBD (η - ξ).opNorm_nonneg
      _ < (ε / (3 * D)) * D := mul_lt_mul_of_pos_right hSub hD
      _ = ε / 3 := by field_simp
  have hThree := (dist_triangle (η (M i)) (ξ (M i)) (η B)).trans
    (add_le_add_right (dist_triangle (ξ (M i)) (ξ B) (η B)) _)
  linarith only [hThree, h₁, h₂, hξi]

variable [CompleteSpace H]

private def finiteModalProjection {K : Type*} (D : HilbertBasis K ℂ H) (s : Finset K) :
    H →L[ℂ] H := by
  classical
  exact diagonalInBasis D (fun j ↦ if j ∈ s then 1 else 0) zero_le_one (fun j ↦ by split <;> simp)

omit [CompleteSpace H] in
private theorem finiteModalProjection_apply {K : Type*} (D : HilbertBasis K ℂ H)
    (s : Finset K) (u : H) :
    finiteModalProjection D s u = ∑ j ∈ s, D.repr u j • D j := by
  classical
  apply D.repr.injective
  apply lp.ext
  funext j
  rw [finiteModalProjection, repr_diagonalInBasis_apply]
  simp only [map_sum, map_smul, D.repr_self, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
    Pi.smul_apply, lp.single_apply]
  by_cases h : j ∈ s
  · rw [ite_eq_left h, one_mul, Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hn
      exact (hn h).elim
  · rw [ite_eq_right h, zero_mul]
    symm
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [Pi.single_eq_of_ne (fun he : j = i ↦ h (he ▸ hi)), smul_zero]

private theorem normalLocalExpectation_eq_zero_of_rankOne {K : Type*} (D : HilbertBasis K ℂ H)
    (η : LocalExpectation H) (hη : η ∈ localTraceClassSubspace)
    (hRank : ∀ x y : H, η (InnerProductSpace.rankOne ℂ x y) = 0) : η = 0 := by
  apply ContinuousLinearMap.ext
  intro B
  let M (s : Finset K) := (finiteModalProjection D s).comp B
  have hNorm : ∀ᶠ s in atTop, ‖M s‖ ≤ ‖B‖ := Eventually.of_forall fun s ↦ by
    have hP : ‖finiteModalProjection D s‖ ≤ 1 := by
      unfold finiteModalProjection
      exact norm_diagonalInBasis_le _ _ _ _
    apply ((finiteModalProjection D s).opNorm_comp_le B).trans
    exact mul_le_of_le_one_left (norm_nonneg B) hP
  have hMatrix (x y : H) : Tendsto (fun s : Finset K ↦ ⟪x, M s y⟫_ℂ) atTop (𝓝 ⟪x, B y⟫_ℂ) := by
    have h : Tendsto (fun s : Finset K ↦ M s y) atTop (𝓝 (B y)) := by
      change Tendsto (fun s : Finset K ↦ finiteModalProjection D s (B y)) atTop (𝓝 (B y))
      simp_rw [finiteModalProjection_apply]
      exact D.hasSum_repr (B y)
    exact ((innerSL ℂ x).continuous.tendsto (B y)).comp h
  have hM (s : Finset K) : M s = ∑ j ∈ s, InnerProductSpace.rankOne ℂ (D j) (B.adjoint (D j)) := by
    apply ContinuousLinearMap.ext
    intro v
    change finiteModalProjection D s (B v) = _
    rw [finiteModalProjection_apply]
    simp only [sum_apply, InnerProductSpace.rankOne_apply, HilbertBasis.repr_apply_apply,
      ContinuousLinearMap.adjoint_inner_left]
  have hZero (s : Finset K) : η (M s) = 0 := by
    simp [hM, hRank]
  have h := tendsto_normalLocalExpectation_of_matrix hNorm hMatrix η hη
  simp_rw [hZero] at h
  exact (tendsto_nhds_unique h tendsto_const_nhds)

/-- Modal Weyl tests determine a normal expectation once their span
approximates rank-one matrix tests with uniformly bounded operator norms.
The conclusion is equality on every bounded observable in the physical
grand occupation modal space. -/
theorem cartesianModal_normalExpectation_ext_of_weyl_matrix_approx
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : SideLength) (e : E → OccupationAmplitudes GrandOccupation)
    (gram : ∀ x y, ⟪e x, e y⟫_ℂ = Complex.exp ⟪x, y⟫_ℂ)
    (dense : Dense (Submodule.span ℂ (range e) : Set (OccupationAmplitudes GrandOccupation)))
    (η ξ : LocalExpectation (OccupationAmplitudes GrandOccupation))
    (hη : η ∈ localTraceClassSubspace) (hξ : ξ ∈ localTraceClassSubspace)
    (hWeyl : ∀ z, η (weylDisplacement e gram dense z).toLinearIsometry.toContinuousLinearMap =
      ξ (weylDisplacement e gram dense z).toLinearIsometry.toContinuousLinearMap)
    (hApprox : ∀ x y : OccupationAmplitudes GrandOccupation,
      ∃ (M : ℕ → OccupationAmplitudes GrandOccupation →L[ℂ] OccupationAmplitudes GrandOccupation) (C : ℝ),
        (∀ n, M n ∈ Submodule.span ℂ (range fun z ↦
          (weylDisplacement e gram dense z).toLinearIsometry.toContinuousLinearMap)) ∧
        (∀ n, ‖M n‖ ≤ C) ∧
        ∀ u v, Tendsto (fun n ↦ ⟪u, M n v⟫_ℂ) atTop (𝓝 ⟪u, InnerProductSpace.rankOne ℂ x y v⟫_ℂ)) :
    η = ξ := by
  let θ := η - ξ
  have hθ : θ ∈ localTraceClassSubspace := Submodule.sub_mem _ hη hξ
  let D := HilbertBasis.ofRepr ((cartesianModalFockEquiv L).symm.trans (cartesianModalBasis L).repr)
  have hRank (x y : OccupationAmplitudes GrandOccupation) :
      θ (InnerProductSpace.rankOne ℂ x y) = 0 := by
    obtain ⟨M, C, hSpan, hNorm, hMatrix⟩ := hApprox x y
    have hVan : Submodule.span ℂ (range fun z ↦
        (weylDisplacement e gram dense z).toLinearIsometry.toContinuousLinearMap) ≤ θ.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨z, rfl⟩
      change η _ - ξ _ = 0
      exact sub_eq_zero.mpr (hWeyl z)
    have hZero (n : ℕ) : θ (M n) = 0 := hVan (hSpan n)
    have h := tendsto_normalLocalExpectation_of_matrix (Eventually.of_forall hNorm) hMatrix θ hθ
    simp_rw [hZero] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  exact sub_eq_zero.mp (normalLocalExpectation_eq_zero_of_rankOne D θ hθ hRank)

end MatrixLimits

end
end BoseEinstein
