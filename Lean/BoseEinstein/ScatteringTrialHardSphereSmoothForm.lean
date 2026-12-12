import BoseEinstein.ScatteringTrialHardSphereSmoothProduct
import BoseEinstein.ScatteringTrialSmoothJetLimit
import BoseEinstein.ScatteringTrialPhysicalForms

/-!
# Occupation waves in the exact cutoff form domain

For every fixed occupation wave, the admissible smooth filtered waves
converge in the physical hard-sphere form norm. The position component
of the limit has the exact cutoff multiplier.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private def hardSphereTrialOccupationRepresentative (b : Box) (a : Occupation b.particles)
    (X : Configuration b) : ℂ :=
  occupationNormalization a * ∑ k : AssignmentFiber a, configurationWave b k.val X

private theorem hardSphereTrialOccupationRepresentative_smooth (b : Box) (a : Occupation b.particles) :
    ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦
      hardSphereTrialOccupationRepresentative b a (projectConfiguration b X)) := by
  apply contDiff_const.mul
  exact ContDiff.sum fun k _ ↦ contDiff_configurationWave_lift b (Subtype.val k)

private theorem hardSphereTrialOccupationRepresentative_ae (b : Box) (a : Occupation b.particles) :
    occupationWave b a =ᵐ[volume] hardSphereTrialOccupationRepresentative b a := by
  classical
  let w (k : AssignmentFiber a) := configurationFourierBasis b k.val
  let W (k : AssignmentFiber a) (X : Configuration b) := configurationWave b k.val X
  have hAE : ∀ᵐ X ∂(volume : Measure (Configuration b)), ∀ k, w k X = W k X :=
    ae_all_iff.mpr (fun k ↦ configurationFourierBasis_ae_eq b k.val)
  have hSum : (∑ k, w k : ConfigurationL2 b) =ᵐ[volume] fun X ↦ ∑ k, W k X := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ w, hAE] with X hX hWX
    rw [hX]
    exact Finset.sum_congr rfl (fun k _ ↦ hWX k)
  unfold occupationWave hardSphereTrialOccupationRepresentative
  filter_upwards [Lp.coeFn_smul (occupationNormalization a) (∑ k, w k), hSum]
    with X hMul hSumX
  rw [hMul, Pi.smul_apply, smul_eq_mul, hSumX]

private theorem exists_liftedOccupation_bounds (b : Box) (a : Occupation b.particles) :
    ∃ C₁ C₂ : ℝ, ∀ X : Configuration b,
      ‖hardSphereTrialOccupationRepresentative b a X‖ ≤ C₁ ∧
      ‖fderiv ℝ (fun Y : LiftedConfiguration b ↦
        hardSphereTrialOccupationRepresentative b a (projectConfiguration b Y)) (liftConfiguration b X)‖ ≤ C₂ := by
  let K : Set (LiftedConfiguration b) := Icc 0 (fun _ _ ↦ b.side.val)
  have hK : IsCompact K := isCompact_Icc
  let ψLift (Y : LiftedConfiguration b) := hardSphereTrialOccupationRepresentative b a (projectConfiguration b Y)
  have hSmooth : ContDiff ℝ smoothOrder ψLift := hardSphereTrialOccupationRepresentative_smooth b a
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (hSmooth.continuous.continuousOn : ContinuousOn ψLift K)
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn
    ((hSmooth.continuous_fderiv (by simp)).continuousOn : ContinuousOn (fderiv ℝ ψLift) K)
  refine ⟨C₁, C₂, fun X ↦ ?_⟩
  have hLift : liftConfiguration b X ∈ K :=
    ⟨fun i j ↦ (liftedCoordinate_mem_Ico b.side (X i j)).1,
      fun i j ↦ (liftedCoordinate_mem_Ico b.side (X i j)).2.le⟩
  exact ⟨by simpa only [ψLift, project_liftConfiguration] using hC₁ _ hLift, hC₂ _ hLift⟩

/-- Lifted product bounds give a form limit after multiplication by an
occupation wave in the original physical sector. -/
theorem exists_scatteringTrial_occupationForm_limit (L : SideLength) (v : Interaction)
    (P : ℕ → ScatteringTrialProfile L) (hAdmiss : ∀ k, (P k).admissible v) (n : ℕ) (α : Occupation n)
    (fLimit gLimit : ℝ → ℝ)
    (hTrialVal : ∀ Y : LiftedConfiguration ⟨n, L⟩, Tendsto
      (fun k ↦ (P k).factor n (projectConfiguration ⟨n, L⟩ Y)) atTop
      (𝓝 (scatteringTrialFactor (scatteringTrialPeriodicPair L fLimit) (projectConfiguration ⟨n, L⟩ Y))))
    (hTrialDeriv : ∀ Y : LiftedConfiguration ⟨n, L⟩, Tendsto
      (fun k ↦ fderiv ℝ (fun Z ↦ (P k).factor n (projectConfiguration ⟨n, L⟩ Z)) Y) atTop
      (𝓝 (scatteringTrialLiftProductDifferential ⟨n, L⟩ fLimit gLimit Y)))
    (hTrialBound : ∃ C : ℝ, ∀ᶠ k in atTop, ∀ Y : LiftedConfiguration ⟨n, L⟩,
      ‖fderiv ℝ (fun Z ↦ (P k).factor n (projectConfiguration ⟨n, L⟩ Z)) Y‖ ≤ C) :
    ∃ u : hilbertFormDomain ⟨n, L⟩ v,
      Tendsto (fun k ↦ (P k).occupationForm v (hAdmiss k) n α) atTop (𝓝 u) ∧
      ((formEmbedding ⟨n, L⟩ v u).val : Configuration ⟨n, L⟩ → ℂ) =ᵐ[volume]
        fun X ↦ scatteringTrialFactor (scatteringTrialPeriodicPair L fLimit) X • occupationWave ⟨n, L⟩ α X := by
  let b : Box := ⟨n, L⟩
  let u k := (P k).occupationForm v (hAdmiss k) n α
  let f k := (P k).factor n
  let g : Configuration b → ℝ := scatteringTrialFactor (scatteringTrialPeriodicPair L fLimit)
  let ψ := hardSphereTrialOccupationRepresentative b α
  let ψLift (Y : LiftedConfiguration b) := ψ (projectConfiguration b Y)
  let D k (Y : LiftedConfiguration b) := fderiv ℝ (fun Z : LiftedConfiguration b ↦ f k (projectConfiguration b Z)) Y
  let E (p : Direction b) : LiftedConfiguration b := Pi.single p.1 (Pi.single p.2 1)
  let F (k : ℕ) (j : Option (Direction b)) (X : Configuration b) : ℂ :=
    match j with
    | none => f k X • ψ X
    | some p => coordinateDerivative b (fun Y ↦ f k Y • ψ Y) p X
  let G (j : Option (Direction b)) (X : Configuration b) : ℂ :=
    match j with
    | none => g X • ψ X
    | some p => g X • fderiv ℝ ψLift (liftConfiguration b X) (E p) +
      scatteringTrialLiftProductDifferential b fLimit gLimit (liftConfiguration b X) (E p) • ψ X
  let T (k : ℕ) : SmoothTest b v := SmoothTest.ofContDiff b v (fun X ↦ (f k X : ℂ) * ψ X)
    (((P k).factor_contDiff n).mul (hardSphereTrialOccupationRepresentative_smooth b α)) (by
      refine (closure_mono ?_).trans ((P k).factor_support_allowed n v (hAdmiss k))
      intro X hX hZero
      exact hX (by change (f k X : ℂ) * ψ X = 0; rw [show (f k X : ℂ) = 0 from hZero, zero_mul]))
  have hRep (k : ℕ) (j : Option (Direction b)) :
      (WithLp.ofLp (u k).val j : Configuration b → ℂ) =ᵐ[volume] F k j := by
    cases j with
    | none =>
      change ((T k).jet.1 : Configuration b → ℂ) =ᵐ[volume] fun X ↦ f k X • ψ X
      simpa only [Complex.real_smul, SmoothTest.jet, T, SmoothTest.ofContDiff] using (T k).memLp.coeFn_toLp
    | some p =>
      change ((T k).jet.2 p : Configuration b → ℂ) =ᵐ[volume] coordinateDerivative b (fun X ↦ f k X • ψ X) p
      simpa only [Complex.real_smul, SmoothTest.jet, T, SmoothTest.ofContDiff] using ((T k).partial_memLp p).coeFn_toLp
  have hFDeriv (k : ℕ) (p : Direction b) (X : Configuration b) :
      F k (some p) X = f k X • fderiv ℝ ψLift (liftConfiguration b X) (E p) +
        D k (liftConfiguration b X) (E p) • ψ X := by
    let Y := liftConfiguration b X
    let fLift (Z : LiftedConfiguration b) := f k (projectConfiguration b Z)
    have hf : DifferentiableAt ℝ fLift Y := by
      have hReal := Complex.reCLM.contDiff.comp ((P k).factor_contDiff n)
      have hEq : (Complex.reCLM ∘ fun Z : LiftedConfiguration b ↦ (fLift Z : ℂ)) = fLift := by
        funext Z
        simp only [Function.comp_apply, Complex.reCLM_apply, Complex.ofReal_re]
      change ContDiff ℝ smoothOrder (Complex.reCLM ∘ fun Z : LiftedConfiguration b ↦ (fLift Z : ℂ)) at hReal
      rw [hEq] at hReal
      exact hReal.differentiable (by simp) Y
    have hψ : DifferentiableAt ℝ ψLift Y :=
      (hardSphereTrialOccupationRepresentative_smooth b α).differentiable (by simp) Y
    have h := (hf.hasFDerivAt.smul hψ.hasFDerivAt).fderiv
    change fderiv ℝ (fLift • ψLift) Y (E p) = _
    rw [h]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    change fLift Y • fderiv ℝ ψLift Y (E p) + D k Y (E p) • ψLift Y = _
    simp only [fLift, ψLift, Y, project_liftConfiguration]
  have hVal (X : Configuration b) : Tendsto (fun k ↦ f k X) atTop (𝓝 (g X)) := by
    have h := hTrialVal (liftConfiguration b X)
    change Tendsto (fun k ↦ f k (projectConfiguration b (liftConfiguration b X))) atTop
      (𝓝 (g (projectConfiguration b (liftConfiguration b X)))) at h
    simpa only [project_liftConfiguration] using h
  have hLim (j : Option (Direction b)) : ∀ᵐ X ∂volume, Tendsto (fun k ↦ F k j X) atTop (𝓝 (G j X)) := by
    apply Eventually.of_forall
    intro X
    cases j with
    | none => exact (hVal X).smul tendsto_const_nhds
    | some p =>
      simp_rw [hFDeriv]
      have hD : Tendsto (fun k ↦ D k (liftConfiguration b X) (E p)) atTop
          (𝓝 (scatteringTrialLiftProductDifferential b fLimit gLimit (liftConfiguration b X) (E p))) :=
        (ContinuousLinearMap.apply ℝ ℝ (E p)).continuous.continuousAt.tendsto.comp
          (hTrialDeriv (liftConfiguration b X))
      exact ((hVal X).smul tendsto_const_nhds).add (hD.smul tendsto_const_nhds)
  obtain ⟨C₁, C₂, hC⟩ := exists_liftedOccupation_bounds b α
  obtain ⟨A, hA⟩ := hTrialBound
  have hfBound (k : ℕ) (X : Configuration b) : ‖f k X‖ ≤ 1 := by
    have h := (P k).factor_mem_Icc n X
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  have hBound (j : Option (Direction b)) : ∃ C : ℝ, ∀ᶠ k in atTop, ∀ᵐ X ∂volume, ‖F k j X‖ ≤ C := by
    cases j with
    | none =>
      refine ⟨C₁, Eventually.of_forall fun k ↦ Eventually.of_forall fun X ↦ ?_⟩
      change ‖f k X • ψ X‖ ≤ C₁
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hfBound k X)).trans (hC X).1
    | some p =>
      refine ⟨C₂ * ‖E p‖ + (A * ‖E p‖) * C₁, ?_⟩
      filter_upwards [hA] with k hk
      apply Eventually.of_forall
      intro X
      rw [hFDeriv]
      calc
        _ ≤ ‖f k X‖ * ‖fderiv ℝ ψLift (liftConfiguration b X) (E p)‖ +
            ‖D k (liftConfiguration b X) (E p)‖ * ‖ψ X‖ := by rw [← norm_smul, ← norm_smul]; exact norm_add_le _ _
        _ ≤ C₂ * ‖E p‖ + (A * ‖E p‖) * C₁ := by
          apply add_le_add
          · exact (mul_le_of_le_one_left (norm_nonneg _) (hfBound k X)).trans
              ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC X).2 (norm_nonneg _)))
          · have hd : ‖D k (liftConfiguration b X) (E p)‖ ≤ A * ‖E p‖ :=
              (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hk _) (norm_nonneg _))
            exact mul_le_mul hd (hC X).1 (norm_nonneg _) ((norm_nonneg _).trans hd)
  obtain ⟨w, hw, hW⟩ := exists_hilbertFormDomain_limit_of_coordinate_convergence b v u F G hRep hLim hBound
  refine ⟨w, hw, ?_⟩
  have hFirst := hW none
  change ((formEmbedding b v w).val : Configuration b → ℂ) =ᵐ[volume] fun X ↦ g X • occupationWave b α X
  rw [formEmbedding_val]
  exact hFirst.trans ((hardSphereTrialOccupationRepresentative_ae b α).mono fun X hX ↦
    congrArg (fun z : ℂ ↦ g X • z) hX.symm)

/-- Smooth filtered occupation waves converge to an admissible form
vector whose wave is the exact hard-sphere Jastrow product times the
original occupation wave. -/
theorem exists_hardSphereScatteringTrialApprox_occupationForm_limit (L : SideLength)
    {a R : ℝ} (ha : 0 < a) (haR : a < R) (hR : R < L.val / 2)
    (aPhys : {t : ℝ // 0 < t}) (hPhys : aPhys.val < a) (n : ℕ) (α : Occupation n) :
    ∃ u : hilbertFormDomain ⟨n, L⟩ (.hardSphere aPhys),
      Tendsto (fun k ↦ (hardSphereScatteringTrialApproxProfile L ha haR hR k).occupationForm
        (.hardSphere aPhys) (hardSphereScatteringTrialApproxProfile_admissible L ha haR hR k aPhys hPhys) n α)
        atTop (𝓝 u) ∧
      ((formEmbedding ⟨n, L⟩ (.hardSphere aPhys) u).val : Configuration ⟨n, L⟩ → ℂ) =ᵐ[volume]
        fun X ↦ scatteringTrialFactor (scatteringTrialPeriodicPair L (hardSphereScatteringProfile a R)) X •
          occupationWave ⟨n, L⟩ α X := by
  obtain ⟨hDeriv, hBound⟩ := hardSphereTrialLiftProduct_limits ⟨n, L⟩ ha haR hR
  exact exists_scatteringTrial_occupationForm_limit L (.hardSphere aPhys)
    (hardSphereScatteringTrialApproxProfile L ha haR hR)
    (fun k ↦ hardSphereScatteringTrialApproxProfile_admissible L ha haR hR k aPhys hPhys)
    n α (hardSphereScatteringProfile a R) (scatteringTrialRadialGradient a R (hardSphereRadialExterior a R))
    (tendsto_hardSphereTrialLiftProduct ⟨n, L⟩ ha haR) hDeriv hBound

end
end BoseEinstein
