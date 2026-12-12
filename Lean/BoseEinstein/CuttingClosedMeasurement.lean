import BoseEinstein.CuttingOutcomeTest
import BoseEinstein.CuttingOutcomeEnergy
import BoseEinstein.CuttingOutcomeDiscardedCount
import BoseEinstein.SymmetricSmoothFormCore

/-!
# The cut measurement on the closed quadratic form domain
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The Born weight at a given cut outcome for a general wave. -/
def cuttingBornWeight (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w)
    (ψ : ConfigurationL2 b) (a : CuttingOutcome b v w) : ℝ :=
  ‖⟪cuttingOutcomeTest b v hw a, ψ⟫_ℂ‖ ^ 2

theorem cuttingBornWeight_nonneg (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w)
    (ψ : ConfigurationL2 b) (a : CuttingOutcome b v w) : 0 ≤ cuttingBornWeight b v hw ψ a :=
  sq_nonneg _

private def cuttingAnalysis (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w) :
    ConfigurationL2 b →L[ℂ] lp (fun _ : CuttingOutcome b v w ↦ ℂ) 2 := by
  have hMem (ψ : ConfigurationL2 b) :
      Memℓp (fun a : CuttingOutcome b v w ↦ ⟪cuttingOutcomeTest b v hw a, ψ⟫_ℂ) 2 := by
    apply memℓp_gen
    rw [ENNReal.toReal_ofNat]
    simp only [Real.rpow_two]
    exact summable_cuttingOutcomeTest b v hw ψ
  let L : ConfigurationL2 b →ₗ[ℂ] lp (fun _ : CuttingOutcome b v w ↦ ℂ) 2 := {
    toFun := fun ψ ↦ ⟨fun a ↦ ⟪cuttingOutcomeTest b v hw a, ψ⟫_ℂ, hMem ψ⟩
    map_add' := fun x y ↦ lp.ext (funext fun a ↦ inner_add_right _ x y)
    map_smul' := fun c x ↦ lp.ext (funext fun a ↦ inner_smul_right _ _ _) }
  refine L.mkContinuous 1 (fun ψ ↦ ?_)
  have hNorm : HasSum (cuttingBornWeight b v hw ψ) (‖L ψ‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (L ψ)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    exact h.congr_fun (fun _ ↦ rfl)
  have h := tsum_cuttingOutcomeTest_le b v hw ψ
  change (∑' a, cuttingBornWeight b v hw ψ a) ≤ _ at h
  rw [hNorm.tsum_eq, sq_le_sq₀ (norm_nonneg (L ψ)) (norm_nonneg ψ)] at h
  simpa only [one_mul] using h

private theorem cuttingAnalysis_hasSum (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w)
    (ψ : ConfigurationL2 b) :
    HasSum (cuttingBornWeight b v hw ψ) (‖cuttingAnalysis b v hw ψ‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (cuttingAnalysis b v hw ψ)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h.congr_fun (fun _ ↦ rfl)

/-- The measurement has full mass for every vector in the periodic form domain. -/
theorem cuttingBornWeight_hasSum (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w)
    {u : Jet b} (hu : u ∈ formDomain b v) :
    HasSum (cuttingBornWeight b v hw u.1) (‖u.1‖ ^ 2) := by
  let K : Set (Jet b) := {x | ‖cuttingAnalysis b v hw x.1‖ ^ 2 = ‖x.1‖ ^ 2}
  have hK : IsClosed K := isClosed_eq
    (((cuttingAnalysis b v hw).continuous.comp continuous_fst).norm.pow 2)
    (continuous_fst.norm.pow 2)
  have hSub : {x | ∃ f : SmoothTest b v,
      (∀ (σ : Equiv.Perm (Fin b.particles)) X, f.toFun (relabelConfiguration b σ X) = f.toFun X) ∧
        f.jet = x} ⊆ K := by
    rintro x ⟨f, hf, rfl⟩
    have hMass := cuttingOutcomeWeight_hasSum b v hw f hf
    rw [show cuttingOutcomeWeight b v hw f = cuttingBornWeight b v hw f.jet.1 from
      funext (cuttingOutcomeWeight_eq_inner b v hw f)] at hMass
    exact (cuttingAnalysis_hasSum b v hw f.jet.1).unique hMass
  have h : u ∈ K := closure_minimal hSub hK (mem_closure_symmetricSmoothJets b v hu)
  change ‖cuttingAnalysis b v hw u.1‖ ^ 2 = ‖u.1‖ ^ 2 at h
  exact h ▸ cuttingAnalysis_hasSum b v hw u.1

theorem continuous_quadraticEnergy_cut (b : Box) (v : Interaction) :
    Continuous (quadraticEnergy b v) := by
  unfold quadraticEnergy
  simp_rw [← pairInteractionOperator_inner_re]
  exact (continuous_finsetSum _ (fun p _ ↦ ((continuous_apply p).comp continuous_snd).norm.pow 2)).add
    (Complex.continuous_re.comp
      (continuous_fst.inner ((pairInteractionOperator b v).continuous.comp continuous_fst)))

/-- The complete measured energy of a periodic form vector is bounded by its
form energy plus the seam cost. -/
theorem exists_cuttingBornEnergy_hasSum_le :
    ∃ C > (0 : ℝ), ∀ (b : Box) (v : Interaction) (w : ℝ) (hw : 0 < w) {u : Jet b},
      u ∈ formDomain b v →
      ∃ E : ℝ, HasSum (fun a ↦ cuttingOutcomeEnergy b v w a * cuttingBornWeight b v hw u.1 a) E ∧
        E ≤ quadraticEnergy b v u + C * b.particles / w ^ 2 * ‖u.1‖ ^ 2 := by
  obtain ⟨C, hC, hSmooth⟩ := exists_cuttingOutcomeEnergy_hasSum_le
  refine ⟨C, hC, fun b v w hw u hu ↦ ?_⟩
  let F (x : Jet b) := quadraticEnergy b v x + C * b.particles / w ^ 2 * ‖x.1‖ ^ 2
  let W (x : Jet b) (a : CuttingOutcome b v w) :=
    cuttingOutcomeEnergy b v w a * cuttingBornWeight b v hw x.1 a
  have hW (x : Jet b) (a : CuttingOutcome b v w) : 0 ≤ W x a :=
    mul_nonneg (cuttingOutcomeEnergy_nonneg b v w a) (cuttingBornWeight_nonneg b v hw x.1 a)
  have hFin (s : Finset (CuttingOutcome b v w)) : (∑ a ∈ s, W u a) ≤ F u := by
    let K : Set (Jet b) := {x | (∑ a ∈ s, W x a) ≤ F x}
    have hContW (a : CuttingOutcome b v w) : Continuous (fun x ↦ W x a) :=
      continuous_const.mul (((continuous_const.inner continuous_fst).norm).pow 2)
    have hClosed : IsClosed K := isClosed_le
      (continuous_finsetSum _ (fun a _ ↦ hContW a))
      ((continuous_quadraticEnergy_cut b v).add (continuous_const.mul (continuous_fst.norm.pow 2)))
    apply closure_minimal (t := K) ?_ hClosed (mem_closure_symmetricSmoothJets b v hu)
    rintro x ⟨f, hf, rfl⟩
    obtain ⟨E, hE, hBound⟩ := hSmooth b v w hw f hf
    simp_rw [cuttingOutcomeWeight_eq_inner b v hw f] at hE
    change HasSum (W f.jet) E at hE
    exact ((hE.summable.sum_le_tsum s (fun a _ ↦ hW f.jet a)).trans_eq hE.tsum_eq).trans hBound
  have hS := summable_of_sum_le (hW u) hFin
  exact ⟨∑' a, W u a, hS.hasSum, hS.tsum_le_of_sum_le hFin⟩

private theorem cuttingBornWeight_fiber_hasSum (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w)
    {u : Jet b} (hu : u ∈ formDomain b v) (s : Fin b.particles → Bool) :
    HasSum (fun p : CuttingPairIndex b v w s ↦ cuttingBornWeight b v hw u.1 ⟨s, p⟩)
      (‖cuttingAssignedOperator b hw s u.1‖ ^ 2) := by
  classical
  let F (t : Fin b.particles → Bool) :=
    ∑' p : CuttingPairIndex b v w t, cuttingBornWeight b v hw u.1 ⟨t, p⟩
  let G (t : Fin b.particles → Bool) := ‖cuttingAssignedOperator b hw t u.1‖ ^ 2
  have hComp (t : Fin b.particles → Bool) : F t ≤ G t :=
    cuttingOutcome_tsum_fiber_le b v hw u.1 t
  have hSum : (∑ t, F t) = ∑ t, G t := by
    have h := cuttingBornWeight_hasSum b v hw hu
    have he := h.tsum_eq
    rw [h.summable.tsum_sigma' (cuttingOutcome_summable_fiber b v hw u.1), tsum_fintype] at he
    rw [show (∑ t, G t) = ‖u.1‖ ^ 2 from sum_norm_sq_cuttingAssignedOperator b hw u.1]
    exact he
  have hEq : F s = G s := by
    by_contra hn
    exact (ne_of_lt (Finset.sum_lt_sum (fun t _ ↦ hComp t)
      ⟨s, Finset.mem_univ _, lt_of_le_of_ne (hComp s) hn⟩)) hSum
  change HasSum (fun p : CuttingPairIndex b v w s ↦ cuttingBornWeight b v hw u.1 ⟨s, p⟩) (G s)
  rw [← hEq]
  exact (cuttingOutcome_summable_fiber b v hw u.1 s).hasSum

/-- For a periodic form vector the discarded count is the sum of the branch
masses weighted by their respective discarded particle numbers. -/
theorem cuttingBornDiscardedCount_hasSum (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w)
    {u : Jet b} (hu : u ∈ formDomain b v) :
    HasSum (fun a ↦ (cuttingDiscardedCount a.1 : ℝ) * cuttingBornWeight b v hw u.1 a)
      (∑ s, (cuttingDiscardedCount s : ℝ) * ‖cuttingAssignedOperator b hw s u.1‖ ^ 2) := by
  let U (a : CuttingOutcome b v w) := (cuttingDiscardedCount a.1 : ℝ) * cuttingBornWeight b v hw u.1 a
  let F (s : Fin b.particles → Bool) :=
    (cuttingDiscardedCount s : ℝ) * ‖cuttingAssignedOperator b hw s u.1‖ ^ 2
  have hRow (s : Fin b.particles → Bool) : HasSum (fun p ↦ U ⟨s, p⟩) (F s) :=
    (cuttingBornWeight_fiber_hasSum b v hw hu s).mul_left _
  have h := hasSum_fintype F
  have hU : Summable U := (summable_sigma_of_nonneg (fun a ↦
    mul_nonneg (Nat.cast_nonneg _) (cuttingBornWeight_nonneg b v hw u.1 a))).2
      ⟨fun s ↦ (hRow s).summable, by
        change Summable (fun s ↦ ∑' p, U ⟨s, p⟩)
        rw [show (fun s ↦ ∑' p, U ⟨s, p⟩) = F from funext (fun s ↦ (hRow s).tsum_eq)]
        exact h.summable⟩
  exact h.sigma_of_hasSum hRow hU

end
end BoseEinstein
