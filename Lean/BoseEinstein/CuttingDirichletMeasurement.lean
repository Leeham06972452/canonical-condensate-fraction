import BoseEinstein.CuttingDirichletSpectrum
import BoseEinstein.CuttingProductMeasurement
import BoseEinstein.CuttingRetainedDerivative

/-!
# Energy of the retained marginal after cutting

The branch wave can be measured in the retained Dirichlet basis and
any complete basis of the other coordinates. Its mean retained energy
is the integral of the Dirichlet energy of the left slices.
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open scoped ComplexConjugate InnerProductSpace ENNReal

noncomputable section

private theorem countable_cuttingDirichletIndex (b : Box) (v : Interaction) (w : ℝ) :
    Countable (CuttingDirichletIndex b v w) := by
  let T : Temperature := ⟨1, zero_lt_one⟩
  let B := boltzmannWeight (cuttingDirichletEnergy b v w) T
  have h : Summable B := (cuttingDirichletPartitionFunction_le b v w T).1
  apply Set.countable_univ_iff.mp
  have hu : Function.support B = univ := Set.eq_univ_of_forall fun i ↦
    (boltzmannWeight_pos (cuttingDirichletEnergy b v w) T i).ne'
  rw [← hu]
  exact h.countable_support

set_option maxHeartbeats 720000 in
theorem integrable_cuttingRetainedEnergy (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w) (f : SmoothTest b v) :
    Integrable (fun Y : Configuration ⟨m, b.side⟩ ↦
      quadraticEnergy ⟨n, b.side⟩ v
        (cuttingRetainedSmoothTest b v e hw f (liftConfiguration ⟨m, b.side⟩ Y)).jet) volume := by
  let A : Box := ⟨n, b.side⟩
  let D : Box := ⟨m, b.side⟩
  let μ := (volume : Measure (Configuration A))
  let ν := (volume : Measure (Configuration D))
  let F := cuttingProductWave b v e hw f
  let g (Y : Configuration D) := cuttingRetainedSmoothTest b v e hw f (liftConfiguration D Y)
  let c := cuttingSmoothTest b v hw f (cuttingAssignment e)
  let σ : Configuration A × Configuration D ≃ᵐ Configuration b := (splitPi e.symm).symm
  let K (p : Direction A) (Z : Configuration b) :=
    ‖coordinateDerivative b c.toFun (e.symm (Sum.inl p.1), p.2) Z‖ ^ 2
  let P (XY : Configuration A × Configuration D) := v.pairEnergy A XY.1 * ‖F XY‖ ^ 2
  have hF : Measurable F := measurable_cuttingProductWave b v e hw f
  obtain ⟨M, hM⟩ := exists_bound_cuttingProductWave b v e hw f
  have hm : MemLp F 2 (μ.prod ν) := MemLp.of_bound hF.aestronglyMeasurable M (Eventually.of_forall hM)
  obtain ⟨C, _, hC⟩ := v.pairEnergy_bounded A
  have hρ : Integrable (fun XY ↦ ‖F XY‖ ^ 2) (μ.prod ν) := hm.integrable_norm_pow (by norm_num)
  have hPair : Measurable (fun XY : Configuration A × Configuration D ↦ v.pairEnergy A XY.1) :=
    (v.measurable_pairEnergy A).comp measurable_fst
  have hP : Integrable P (μ.prod ν) := by
    refine (hρ.const_mul C).mono' (hPair.aestronglyMeasurable.mul hρ.aestronglyMeasurable) ?_
    apply Eventually.of_forall
    intro XY
    rw [Real.norm_of_nonneg (mul_nonneg (v.pairEnergy_nonneg A XY.1) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hC XY.1) (sq_nonneg _)
  have hσ := (measurePreserving_splitPi (volume : Measure (Torus b.side)) e.symm).symm
  have hK (p : Direction A) : Integrable (K p ∘ σ) (μ.prod ν) :=
    (hσ.integrable_comp_emb σ.measurableEmbedding).2
      ((c.partial_memLp (e.symm (Sum.inl p.1), p.2)).integrable_norm_pow (by norm_num))
  have hInt : Integrable (fun Y ↦
      (∑ p : Direction A, ∫ X, K p (σ (X, Y)) ∂μ) + ∫ X, P (X, Y) ∂μ) ν :=
    (integrable_finsetSum _ (fun p _ ↦ (hK p).integral_prod_right)).add hP.integral_prod_right
  refine hInt.congr (Eventually.of_forall (fun Y ↦ ?_))
  have hEqK (p : Direction A) : (∫ X, K p (σ (X, Y)) ∂μ) = ‖(g Y).jet.2 p‖ ^ 2 := by
    rw [SmoothTest.jet, norm_toLp_complex_sq]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro X
    unfold K
    change _ = ‖coordinateDerivative A
      (cuttingRetainedSmoothTest b v e hw f (liftConfiguration D Y)).toFun p X‖ ^ 2
    rw [coordinateDerivative_cuttingRetainedSmoothTest b v e hw f X Y p]
  have hEqP : (∫ X, P (X, Y) ∂μ) = ∫ X, v.pairEnergy A X * ‖(g Y).jet.1 X‖ ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [(g Y).memLp.coeFn_toLp] with X hX
    change (g Y).jet.1 X = (g Y).toFun X at hX
    change v.pairEnergy A X * ‖cuttingProductWave b v e hw f (X, Y)‖ ^ 2 = _
    rw [hX, cuttingProductWave_left_slice b v e hw f X Y]
  simp only [hEqK, hEqP, quadraticEnergy, g, A, D]
  rfl

private def cuttingRetainedFormVector (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w) (f : SmoothTest b v)
    (hf : ∀ (σ : Equiv.Perm (Fin b.particles)) X, f.toFun (relabelConfiguration b σ X) = f.toFun X)
    (Y : Configuration ⟨m, b.side⟩) : cuttingDirichletDomain ⟨n, b.side⟩ v w := by
  let A : Box := ⟨n, b.side⟩
  let Y' := liftConfiguration ⟨m, b.side⟩ Y
  let g := cuttingRetainedSmoothTest b v e hw f Y'
  let z := g.toBosonicFormTrial (cuttingRetainedSmoothTest_permute b v e hw f hf Y')
  have hz : z ∈ cuttingDirichletCore A v w :=
    cuttingRetainedSmoothTest_mem_dirichletCore b v e hw f hf Y'
  exact ⟨z.val, Submodule.le_topologicalClosure _ ⟨z, Submodule.subset_span hz, rfl⟩⟩

private theorem cuttingRetainedFormVector_jet (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w) (f : SmoothTest b v)
    (hf : ∀ (σ : Equiv.Perm (Fin b.particles)) X, f.toFun (relabelConfiguration b σ X) = f.toFun X)
    (Y : Configuration ⟨m, b.side⟩) :
    hilbertJetEquiv ⟨n, b.side⟩ (cuttingRetainedFormVector b v e hw f hf Y).val =
      (cuttingRetainedSmoothTest b v e hw f (liftConfiguration ⟨m, b.side⟩ Y)).jet :=
  (hilbertJetEquiv ⟨n, b.side⟩).apply_symm_apply _

/-- Every retained slice has a representative in the Dirichlet wave space. -/
theorem exists_cuttingProductWave_left_dirichletWave_ae (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w) (f : SmoothTest b v)
    (hf : ∀ (σ : Equiv.Perm (Fin b.particles)) X, f.toFun (relabelConfiguration b σ X) = f.toFun X)
    (Y : Configuration ⟨m, b.side⟩) :
    ∃ z : CuttingDirichletWaveSpace ⟨n, b.side⟩ v w,
      z.val =ᵐ[volume] fun X ↦ cuttingProductWave b v e hw f (X, Y) := by
  let g := cuttingRetainedSmoothTest b v e hw f (liftConfiguration ⟨m, b.side⟩ Y)
  let u := cuttingRetainedFormVector b v e hw f hf Y
  let z := cuttingDirichletWave ⟨n, b.side⟩ v w u
  have h : z.val = g.jet.1 := congrArg Prod.fst (cuttingRetainedFormVector_jet b v e hw f hf Y)
  refine ⟨z, ?_⟩
  rw [h]
  exact g.memLp.coeFn_toLp.trans (Eventually.of_forall fun X ↦ (cuttingProductWave_left_slice b v e hw f X Y).symm)

set_option maxHeartbeats 850000 in
/-- The energy of the retained subsystem from a product basis measurement
is exactly the mean Dirichlet form energy of its slices. -/
theorem cuttingProductCoefficient_left_dirichletEnergy_hasSum (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w) (f : SmoothTest b v)
    (hf : ∀ (σ : Equiv.Perm (Fin b.particles)) X, f.toFun (relabelConfiguration b σ X) = f.toFun X)
    {J : Type*} (B : HilbertBasis J ℂ (ConfigurationL2 ⟨m, b.side⟩)) :
    HasSum (fun i : CuttingDirichletIndex ⟨n, b.side⟩ v w × J ↦
      cuttingDirichletEnergy ⟨n, b.side⟩ v w i.1 *
        ‖cutProductCoefficient volume volume (cuttingProductWave b v e hw f)
          (cuttingDirichletBasis ⟨n, b.side⟩ v w i.1).val (B i.2)‖ ^ 2)
      (∫ Y : Configuration ⟨m, b.side⟩, quadraticEnergy ⟨n, b.side⟩ v
        (cuttingRetainedSmoothTest b v e hw f (liftConfiguration ⟨m, b.side⟩ Y)).jet) := by
  let A : Box := ⟨n, b.side⟩
  let D : Box := ⟨m, b.side⟩
  let F := cuttingProductWave b v e hw f
  let E := cuttingDirichletEnergy A v w
  let C := cuttingDirichletBasis A v w
  let U (i : CuttingDirichletIndex A v w) : ConfigurationL2 A := (C i).val
  have : Countable (CuttingDirichletIndex A v w) := countable_cuttingDirichletIndex A v w
  obtain ⟨M, hM⟩ := exists_bound_cuttingProductWave b v e hw f
  apply cutProductCoefficient_left_weight_hasSum volume volume U B
    (measurable_cuttingProductWave b v e hw f) hM E (cuttingDirichletEnergy_nonneg A v w)
    (integrable_cuttingRetainedEnergy b v e hw f)
  intro Y
  let Y' := liftConfiguration D Y
  let g := cuttingRetainedSmoothTest b v e hw f Y'
  let u := cuttingRetainedFormVector b v e hw f hf Y
  have hu : hilbertJetEquiv A u.val = g.jet := cuttingRetainedFormVector_jet b v e hw f hf Y
  have hWave : (cuttingDirichletWave A v w u).val = g.jet.1 := congrArg Prod.fst hu
  have hCoeff (i : CuttingDirichletIndex A v w) :
      C.repr (cuttingDirichletWave A v w u) i = cutSliceCoefficient volume F (U i) Y := by
    rw [HilbertBasis.repr_apply_apply, Submodule.coe_inner, hWave, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [g.memLp.coeFn_toLp] with X hX
    change g.jet.1 X = g.toFun X at hX
    change ⟪U i X, g.jet.1 X⟫_ℂ = conj (U i X) * cuttingProductWave b v e hw f (X, Y)
    rw [hX, cuttingProductWave_left_slice b v e hw f X Y]
    simp only [RCLike.inner_apply]
    ring
  have h := cuttingDirichletBasis_energy_hasSum A v w u
  simpa only [C, E, hCoeff, hu] using h

set_option maxHeartbeats 850000 in
/-- The total mass of the product measurement is the squared norm of
the cut branch. -/
theorem cuttingProductCoefficient_norm_hasSum (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w) (f : SmoothTest b v)
    (hf : ∀ (σ : Equiv.Perm (Fin b.particles)) X, f.toFun (relabelConfiguration b σ X) = f.toFun X)
    {J : Type*} (B : HilbertBasis J ℂ (ConfigurationL2 ⟨m, b.side⟩)) :
    HasSum (fun i : CuttingDirichletIndex ⟨n, b.side⟩ v w × J ↦
      ‖cutProductCoefficient volume volume (cuttingProductWave b v e hw f)
        (cuttingDirichletBasis ⟨n, b.side⟩ v w i.1).val (B i.2)‖ ^ 2)
      (‖(cuttingSmoothTest b v hw f (cuttingAssignment e)).jet.1‖ ^ 2) := by
  let A : Box := ⟨n, b.side⟩
  let D : Box := ⟨m, b.side⟩
  let μ := (volume : Measure (Configuration A))
  let ν := (volume : Measure (Configuration D))
  let F := cuttingProductWave b v e hw f
  let C := cuttingDirichletBasis A v w
  let U (i : CuttingDirichletIndex A v w) : ConfigurationL2 A := (C i).val
  have : Countable (CuttingDirichletIndex A v w) := countable_cuttingDirichletIndex A v w
  have hF : Measurable F := measurable_cuttingProductWave b v e hw f
  obtain ⟨M, hM⟩ := exists_bound_cuttingProductWave b v e hw f
  have hPsi : MemLp F 2 (μ.prod ν) := MemLp.of_bound hF.aestronglyMeasurable M (Eventually.of_forall hM)
  have hInt : Integrable (fun XY ↦ ‖F XY‖ ^ 2) (μ.prod ν) := hPsi.integrable_norm_pow (by norm_num)
  have hSlice (Y : Configuration D) : HasSum (fun i ↦ (1 : ℝ) * ‖cutSliceCoefficient μ F (U i) Y‖ ^ 2)
      (∫ X, ‖F (X, Y)‖ ^ 2 ∂μ) := by
    obtain ⟨z, hz⟩ := exists_cuttingProductWave_left_dirichletWave_ae b v e hw f hf Y
    have h : HasSum (fun i ↦ ‖C.repr z i‖ ^ 2) (‖z‖ ^ 2) := by
      have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (C.repr z)
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using h
    have hCoeff (i : CuttingDirichletIndex A v w) : C.repr z i = cutSliceCoefficient μ F (U i) Y := by
      rw [HilbertBasis.repr_apply_apply, Submodule.coe_inner, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hz] with X hX
      change ⟪U i X, z.val X⟫_ℂ = conj (U i X) * F (X, Y)
      rw [hX]
      rw [RCLike.inner_apply]
      exact mul_comm _ _
    have hN : ‖z‖ ^ 2 = ∫ X, ‖F (X, Y)‖ ^ 2 ∂μ := by
      change ‖z.val‖ ^ 2 = _
      have h₀ := norm_toLp_complex_sq (Lp.memLp z.val)
      rw [Lp.toLp_coeFn] at h₀
      rw [h₀]
      apply integral_congr_ae
      filter_upwards [hz] with X hX
      rw [hX]
    simp_rw [hCoeff] at h
    rw [hN] at h
    simpa only [one_mul] using h
  have hOut := cutProductCoefficient_left_weight_hasSum μ ν U B hF hM (fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_le_one) hInt.integral_prod_right hSlice
  have hNorm : (∫ Y, ∫ X, ‖F (X, Y)‖ ^ 2 ∂μ ∂ν) = ‖(cuttingSmoothTest b v hw f (cuttingAssignment e)).jet.1‖ ^ 2 :=
    (integral_prod_symm _ hInt).symm.trans (integral_cuttingProductWave_norm_sq b v e hw f)
  rw [← hNorm]
  simpa only [one_mul] using hOut

end
end BoseEinstein
