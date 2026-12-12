import BoseEinstein.ArmMatching
import Mathlib.Probability.Independence.Integration

/-!
# Moments of interaction deficits on independent arms

A matching selects deficits depending on disjoint arm coordinates.
The corresponding moments factor. Dropping the other deficits,
which lie in the unit interval, bounds the full edge moment.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory

noncomputable section

variable {V E Ω : Type*} [DecidableEq V] [DecidableEq E] [MeasurableSpace Ω]
  {A : V → Type*} [∀ i, MeasurableSpace (A i)] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The deficit of one interaction as a random variable on the arm law. -/
def armDeficit (ends : E → Finset V) (d : (e : E) → ((i : ends e) → A i.val) → ℝ)
    (X : (i : V) → Ω → A i) (e : E) (ω : Ω) : ℝ :=
  d e (fun i ↦ X i.val ω)

omit [DecidableEq V] [DecidableEq E] in
private theorem measurable_armDeficit (ends : E → Finset V)
    (d : (e : E) → ((i : ends e) → A i.val) → ℝ) (hd : ∀ e, Measurable (d e))
    (X : (i : V) → Ω → A i) (hX : ∀ i, Measurable (X i)) (e : E) :
    Measurable (armDeficit ends d X e) :=
  (hd e).comp (measurable_pi_iff.mpr (fun i ↦ hX i.val))

set_option maxHeartbeats 650000 in
/-- The moment of every disjoint edge family is the product of its
individual deficit expectations. -/
theorem integral_armDeficit_prod_eq_of_matching (ends : E → Finset V)
    (d : (e : E) → ((i : ends e) → A i.val) → ℝ) (hd : ∀ e, Measurable (d e))
    (X : (i : V) → Ω → A i) (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    (M : Finset E) (hM : (M : Set E).Pairwise (fun e f ↦ Disjoint (ends e) (ends f))) :
    (∫ ω, ∏ e ∈ M, armDeficit ends d X e ω ∂μ) =
      ∏ e ∈ M, ∫ ω, armDeficit ends d X e ω ∂μ := by
  classical
  let D := armDeficit ends d X
  have hD (e : E) : Measurable (D e) := measurable_armDeficit ends d hd X hX e
  change (∫ ω, ∏ e ∈ M, D e ω ∂μ) = ∏ e ∈ M, ∫ ω, D e ω ∂μ
  induction M using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, integral_const, probReal_univ, smul_eq_mul, mul_one]
  | @insert e M he ih =>
    let B := M.biUnion ends
    have hSep : Disjoint (ends e) B := by
      apply Finset.disjoint_left.mpr
      intro i hi hB
      obtain ⟨f, hf, hFi⟩ := Finset.mem_biUnion.mp hB
      have hef : e ≠ f := fun h ↦ he (h.symm ▸ hf)
      have h := hM (show e ∈ (insert e M : Finset E) from Finset.mem_insert_self _ _)
        (show f ∈ (insert e M : Finset E) from Finset.mem_insert_of_mem hf) hef
      exact (Finset.disjoint_left.mp h hi) hFi
    let Y (w : (i : B) → A i.val) :=
      ∏ f : M, d f.val (fun i : ends f.val ↦ w ⟨i.val, Finset.mem_biUnion.mpr ⟨f.val, f.property, i.property⟩⟩)
    have hY : Measurable Y := by
      exact Finset.measurable_fun_prod _ (fun f _ ↦ (hd f.val).comp
        (measurable_pi_iff.mpr (fun _ ↦ measurable_pi_apply _)))
    have hYeq (ω : Ω) : Y (fun i : B ↦ X i.val ω) = ∏ f ∈ M, D f ω :=
      Finset.prod_attach M (fun f ↦ D f ω)
    let x (ω : Ω) := D e ω
    let y (ω : Ω) := ∏ f ∈ M, D f ω
    have hXY : IndepFun x y μ := by
      have h := (hIndep.indepFun_finset (ends e) B hSep hX).comp (hd e) hY
      have hx : d e ∘ (fun ω (i : ends e) ↦ X i.val ω) = x := rfl
      have hy : Y ∘ (fun ω (i : B) ↦ X i.val ω) = y := funext hYeq
      rw [hx, hy] at h
      exact h
    have hMeasureY : Measurable y := Finset.measurable_fun_prod _ (fun f _ ↦ hD f)
    have hRest : (M : Set E).Pairwise (fun e f ↦ Disjoint (ends e) (ends f)) :=
      hM.mono (fun _ hf ↦ Finset.mem_insert_of_mem hf)
    simp_rw [Finset.prod_insert he]
    exact (hXY.integral_fun_mul_eq_mul_integral (hD e).aestronglyMeasurable hMeasureY.aestronglyMeasurable).trans
      (congrArg ((∫ ω, D e ω ∂μ) * ·) (ih hRest))

set_option maxHeartbeats 650000 in
/-- A uniform one-edge deficit bound yields a power bound depending
on the number of vertices incident to the full edge family. -/
theorem integral_armDeficit_prod_le_of_degree_bound (ends : E → Finset V)
    (d : (e : E) → ((i : ends e) → A i.val) → ℝ) (hd : ∀ e, Measurable (d e))
    (X : (i : V) → Ω → A i) (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    (F : Finset E) (hEnds : ∀ e ∈ F, (ends e).card = 2) (Δ : ℕ)
    (hDegree : ∀ v, (F.filter fun e ↦ v ∈ ends e).card ≤ Δ)
    (h₀ : ∀ e ω, 0 ≤ armDeficit ends d X e ω)
    (h₁ : ∀ e ω, armDeficit ends d X e ω ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hMean : ∀ e ∈ F, (∫ ω, armDeficit ends d X e ω ∂μ) ≤ ε) :
    (∫ ω, ∏ e ∈ F, armDeficit ends d X e ω ∂μ) ≤
      ε ^ ((F.biUnion ends).card / (2 * ((Δ : ℝ) + 1))) := by
  obtain ⟨M, hMF, hPair, hCard⟩ := exists_armMatching_card_bound ends F hEnds Δ hDegree
  let D := armDeficit ends d X
  have hInt (S : Finset E) : Integrable (fun ω ↦ ∏ e ∈ S, D e ω) μ := by
    apply (integrable_const (1 : ℝ)).mono'
      (Finset.measurable_fun_prod _ (fun e _ ↦ measurable_armDeficit ends d hd X hX e)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun e _ ↦ h₀ e ω)]
      exact Finset.prod_le_one₀ (fun e _ ↦ h₀ e ω) (fun e _ ↦ h₁ e ω)
  have hPoint (ω : Ω) : (∏ e ∈ F, D e ω) ≤ ∏ e ∈ M, D e ω := by
    rw [← Finset.prod_sdiff hMF]
    exact mul_le_of_le_one_left (Finset.prod_nonneg (fun e _ ↦ h₀ e ω))
      (Finset.prod_le_one₀ (fun e _ ↦ h₀ e ω) (fun e _ ↦ h₁ e ω))
  have hExp : ((F.biUnion ends).card : ℝ) / (2 * ((Δ : ℝ) + 1)) ≤ (M.card : ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    rw [mul_comm (M.card : ℝ)]
    exact_mod_cast hCard
  calc
    _ ≤ ∫ ω, ∏ e ∈ M, D e ω ∂μ := integral_mono (hInt F) (hInt M) hPoint
    _ = ∏ e ∈ M, ∫ ω, D e ω ∂μ := integral_armDeficit_prod_eq_of_matching ends d hd X hX hIndep M hPair
    _ ≤ ∏ _e ∈ M, ε :=
      Finset.prod_le_prod₀ (fun e _ ↦ integral_nonneg (h₀ e)) (fun e he ↦ hMean e (hMF he))
    _ = ε ^ (M.card : ℝ) := by rw [Finset.prod_const, Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hε hε₁ hExp

end
end BoseEinstein
