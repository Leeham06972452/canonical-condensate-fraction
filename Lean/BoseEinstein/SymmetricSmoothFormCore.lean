import BoseEinstein.CuttingRetainedDerivative

/-!
# Symmetric smooth tests are a core of the periodic form
-/

namespace BoseEinstein

open Filter MeasureTheory Set Topology

noncomputable section

private theorem continuous_labelRelabelling (b : Box) (σ : Equiv.Perm (Fin b.particles)) :
    Continuous (relabelConfiguration b σ : Configuration b → Configuration b) :=
  continuous_pi (fun i ↦ by simpa only [relabelConfiguration_apply] using
    (continuous_apply (σ i) : Continuous (fun X : Configuration b ↦ X (σ i))))

private def liftedLabelRelabelling (b : Box) (σ : Equiv.Perm (Fin b.particles)) :
    LiftedConfiguration b →L[ℝ] LiftedConfiguration b :=
  ContinuousLinearMap.pi (fun i ↦ ContinuousLinearMap.proj (σ i))

private theorem project_liftedLabelRelabelling (b : Box) (σ : Equiv.Perm (Fin b.particles))
    (X : LiftedConfiguration b) :
    projectConfiguration b (liftedLabelRelabelling b σ X) =
      relabelConfiguration b σ (projectConfiguration b X) := by
  funext i j
  simp only [projectConfiguration, liftedLabelRelabelling, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply, relabelConfiguration_apply]

private theorem lift_relabelConfiguration (b : Box) (σ : Equiv.Perm (Fin b.particles))
    (X : Configuration b) :
    liftConfiguration b (relabelConfiguration b σ X) =
      liftedLabelRelabelling b σ (liftConfiguration b X) := by
  funext i j
  simp only [liftConfiguration, liftedLabelRelabelling, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply, relabelConfiguration_apply]

private theorem liftedLabelRelabelling_direction (b : Box) (σ : Equiv.Perm (Fin b.particles))
    (p : Direction b) :
    liftedLabelRelabelling b σ (cellDirection p) = cellDirection (σ.symm p.1, p.2) := by
  funext i
  change (Pi.single p.1 (Pi.single p.2 (1 : ℝ)) : LiftedConfiguration b) (σ i) =
    (Pi.single (σ.symm p.1) (Pi.single p.2 (1 : ℝ)) : LiftedConfiguration b) i
  by_cases h : i = σ.symm p.1
  · simp only [h, Equiv.apply_symm_apply, Pi.single_eq_same]
  · have h' : σ i ≠ p.1 := fun he ↦ h (σ.eq_symm_apply.2 he)
    rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

private theorem coordinateDerivative_comp_relabelling {b : Box} {v : Interaction}
    (f : SmoothTest b v) (σ : Equiv.Perm (Fin b.particles)) (p : Direction b) (X : Configuration b) :
    coordinateDerivative b (f.toFun ∘ relabelConfiguration b σ) p X =
      coordinateDerivative b f.toFun (σ.symm p.1, p.2) (relabelConfiguration b σ X) := by
  let R := liftedLabelRelabelling b σ
  have hF : (fun Y : LiftedConfiguration b ↦ (f.toFun ∘ relabelConfiguration b σ) (projectConfiguration b Y)) =
      (fun Y : LiftedConfiguration b ↦ f.toFun (projectConfiguration b Y)) ∘ R := by
    funext Y
    change f.toFun (relabelConfiguration b σ (projectConfiguration b Y)) =
      f.toFun (projectConfiguration b (R Y))
    rw [project_liftedLabelRelabelling]
  unfold coordinateDerivative
  rw [hF, fderiv_comp _ (f.smooth.differentiable (by simp)).differentiableAt R.differentiableAt, R.fderiv]
  change fderiv ℝ (fun Y : LiftedConfiguration b ↦ f.toFun (projectConfiguration b Y))
      (R (liftConfiguration b X)) (R (cellDirection p)) =
    fderiv ℝ (fun Y : LiftedConfiguration b ↦ f.toFun (projectConfiguration b Y))
      (liftConfiguration b (relabelConfiguration b σ X)) (cellDirection (σ.symm p.1, p.2))
  rw [lift_relabelConfiguration, liftedLabelRelabelling_direction]

private def relabelSmoothFormTest {b : Box} {v : Interaction} (f : SmoothTest b v)
    (σ : Equiv.Perm (Fin b.particles)) : SmoothTest b v :=
  SmoothTest.ofContDiff b v (f.toFun ∘ relabelConfiguration b σ)
    (by
      simp_rw [Function.comp_apply, ← project_liftedLabelRelabelling]
      exact f.smooth.comp (liftedLabelRelabelling b σ).contDiff)
    (by
      intro X hX
      have h := f.support_allowed (tsupport_comp_subset_preimage f.toFun (continuous_labelRelabelling b σ) hX)
      cases v with
      | bounded _ => exact mem_univ _
      | hardSphere a => exact (relabelConfiguration_mem_hardSphereDomain b a.val σ X).1 h)

private def relabelJet (b : Box) (σ : Equiv.Perm (Fin b.particles)) : Jet b →L[ℂ] Jet b :=
  let L := (relabelL2 b σ).toContinuousLinearMap
  (L.comp (ContinuousLinearMap.fst ℂ _ _)).prod
    (ContinuousLinearMap.pi (fun p : Direction b ↦
      L.comp ((ContinuousLinearMap.proj (σ.symm p.1, p.2)).comp (ContinuousLinearMap.snd ℂ _ _))))

private theorem relabelL2_toLp_of_comp {b : Box} (σ : Equiv.Perm (Fin b.particles))
    {f g : Configuration b → ℂ} (hf : MemLp f 2 (volume : Measure (Configuration b)))
    (hg : MemLp g 2 (volume : Measure (Configuration b)))
    (h : ∀ X, g X = f (relabelConfiguration b σ X)) :
    relabelL2 b σ (hf.toLp f) = hg.toLp g := by
  apply Lp.ext
  let Q := relabelConfiguration b σ
  let hQ := measurePreserving_relabelConfiguration b σ
  have hF := hf.coeFn_toLp.comp_tendsto hQ.quasiMeasurePreserving.tendsto_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving (hf.toLp f) hQ, hF, hg.coeFn_toLp] with X h₁ h₂ h₃
  change relabelL2 b σ (hf.toLp f) X = (hf.toLp f) (Q X) at h₁
  change (hf.toLp f) (Q X) = f (Q X) at h₂
  rw [h₁, h₂, h₃, h X]

private theorem relabelJet_smooth {b : Box} {v : Interaction} (f : SmoothTest b v)
    (σ : Equiv.Perm (Fin b.particles)) : relabelJet b σ f.jet = (relabelSmoothFormTest f σ).jet := by
  let g := relabelSmoothFormTest f σ
  refine Prod.ext ?_ (funext fun p ↦ ?_)
  · exact relabelL2_toLp_of_comp σ f.memLp g.memLp (fun _ ↦ rfl)
  · exact relabelL2_toLp_of_comp σ (f.partial_memLp (σ.symm p.1, p.2)) (g.partial_memLp p)
      (coordinateDerivative_comp_relabelling f σ p)

private def symmetrizeJet (b : Box) : Jet b →L[ℂ] Jet b :=
  (b.particles.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin b.particles), relabelJet b σ

private theorem symmetrizeJet_fst (b : Box) (u : Jet b) :
    (symmetrizeJet b u).1 = bosonicSymmetrization b u.1 := by
  rw [bosonicSymmetrization_apply]
  simp only [symmetrizeJet, smul_apply, sum_apply, Prod.smul_fst]
  change (b.particles.factorial : ℂ)⁻¹ •
    (∑ σ : Equiv.Perm (Fin b.particles), relabelJet b σ u).1 = _
  rw [show (∑ σ : Equiv.Perm (Fin b.particles), relabelJet b σ u).1 =
      ∑ σ : Equiv.Perm (Fin b.particles), (relabelJet b σ u).1 from
    map_sum (LinearMap.fst ℂ (ConfigurationL2 b) (Direction b → ConfigurationL2 b)) _ _]
  rfl

private theorem symmetrizeJet_mapsTo_smooth (b : Box) (v : Interaction) :
    MapsTo (symmetrizeJet b) (smoothJetSubmodule b v) (smoothJetSubmodule b v) := by
  rintro _ ⟨f, rfl⟩
  unfold symmetrizeJet
  rw [smul_apply, sum_apply]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun σ _ ↦
    ⟨relabelSmoothFormTest f σ, (relabelJet_smooth f σ).symm⟩))

private theorem smoothTest_continuous {b : Box} {v : Interaction} (f : SmoothTest b v) :
    Continuous f.toFun := by
  have hA : IsOpenQuotientMap (fun x : ℝ ↦ (x : AddCircle b.side.val)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  have hT : IsOpenQuotientMap (Pi.map (fun _ : Fin 3 ↦ fun x : ℝ ↦ (x : AddCircle b.side.val))) :=
    IsOpenQuotientMap.piMap (fun _ ↦ hA)
  have hP : IsOpenQuotientMap (projectConfiguration b) :=
    IsOpenQuotientMap.piMap (fun _ ↦ hT)
  exact hP.continuous_comp_iff.mp f.smooth.continuous

private theorem smoothTest_invariant_of_bosonic {b : Box} {v : Interaction} (f : SmoothTest b v)
    (hf : IsBosonic b f.jet.1) (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b) :
    f.toFun (relabelConfiguration b σ X) = f.toFun X := by
  have hF := f.memLp.coeFn_toLp
  have hR := hF.comp_tendsto
    (measurePreserving_relabelConfiguration b σ).quasiMeasurePreserving.tendsto_ae
  have h : (f.toFun ∘ relabelConfiguration b σ) =ᵐ[volume] f.toFun := by
    filter_upwards [hF, hR, hf σ] with Y hY hRY hσ
    change f.jet.1 Y = f.toFun Y at hY
    change f.jet.1 (relabelConfiguration b σ Y) = f.toFun (relabelConfiguration b σ Y) at hRY
    rw [Function.comp_apply, ← hRY, ← hY, show relabelConfiguration b σ Y = _ from
      funext (relabelConfiguration_apply b σ Y)]
    exact hσ
  exact congrFun (((smoothTest_continuous f).comp (continuous_labelRelabelling b σ)).ae_eq_iff_eq
    (volume : Measure (Configuration b)) (smoothTest_continuous f) |>.mp h) X

/-- Every bosonic form vector is a graph-norm limit of pointwise symmetric smooth tests. -/
theorem mem_closure_symmetricSmoothJets (b : Box) (v : Interaction) {u : Jet b}
    (hu : u ∈ formDomain b v) :
    u ∈ closure {x | ∃ f : SmoothTest b v,
      (∀ (σ : Equiv.Perm (Fin b.particles)) X, f.toFun (relabelConfiguration b σ X) = f.toFun X) ∧
        f.jet = x} := by
  let P := symmetrizeJet b
  have hF (x : Jet b) : IsBosonic b (P x).1 := by
    rw [show (P x).1 = bosonicSymmetrization b x.1 from symmetrizeJet_fst b x,
      bosonicSymmetrization_eq_starProjection]
    exact (mem_bosonicSubmodule b _).1 ((bosonicSubmodule b).starProjection_apply_mem x.1)
  have hM : MapsTo P (smoothJetSubmodule b v) {x | ∃ f : SmoothTest b v,
      (∀ (σ : Equiv.Perm (Fin b.particles)) X, f.toFun (relabelConfiguration b σ X) = f.toFun X) ∧
        f.jet = x} := by
    intro x hx
    obtain ⟨f, hEq⟩ := symmetrizeJet_mapsTo_smooth b v hx
    exact ⟨f, smoothTest_invariant_of_bosonic f (hEq.symm ▸ hF x), hEq⟩
  have hC : P u ∈ closure (smoothJetSubmodule b v : Set (Jet b)) :=
    (symmetrizeJet_mapsTo_smooth b v).closure P.continuous hu.1
  have hEq : P u = u := by
    apply formDomain_eq_of_fst_eq b v ⟨hC, hF u⟩ hu
    rw [symmetrizeJet_fst, bosonicSymmetrization_eq_starProjection]
    exact (bosonicSubmodule b).starProjection_eq_self_iff.2 ((mem_bosonicSubmodule b _).2 hu.2)
  exact hEq ▸ hM.closure P.continuous hu.1

end
end BoseEinstein
