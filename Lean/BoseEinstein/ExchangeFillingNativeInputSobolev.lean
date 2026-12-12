import BoseEinstein.ExchangeFillingNativeJointKinetic

/-! Square-integrable wave and derivative representatives on the two input tori. -/

namespace BoseEinstein

open Set Filter MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {L M : SideLength} (o : Torus L) (p : Torus M)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Point" => Torus L ⊕ Torus M
local notation "inputVolume" => Measure.pi fun _ : ι ↦ localExchangeSumVolume L M

private theorem exchangeFillingInput_cover_measurable_bound
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    {F : (ι → Point) → E}
    (hF : ∀ s : ι → Bool, Continuous (fun Z : ι → Fin 3 → ℝ ↦
      F (fun i ↦ exchangeFillingInputProject o p (s i) (Z i)))) :
    Measurable F ∧ ∃ B : ℝ, ∀ x, ‖F x‖ ≤ B := by
  let s (x : ι → Point) (i : ι) := exchangeFillingInputPhysicalTag (x i)
  let Z (x : ι → Point) (i : ι) := Sum.elim (localExchangeLift L o) (localExchangeLift M p) (x i)
  let f (d : ι → Bool) (X : ι → Fin 3 → ℝ) := F (fun i ↦ exchangeFillingInputProject o p (d i) (X i))
  have hCover (x : ι → Point) : (fun i ↦ exchangeFillingInputProject o p (s x i) (Z x i)) = x := by
    funext i
    cases hi : x i <;> simp [s, Z, hi, exchangeFillingInputPhysicalTag, exchangeFillingInputProject]
  have hs : Measurable s := Measurable.of_eval fun i ↦
    (measurable_const.sumElim measurable_const).comp (measurable_pi_apply i)
  have hZ : Measurable Z := Measurable.of_eval fun i ↦
    (((measurePreserving_localExchangeLift L o).measurable).sumElim
      ((measurePreserving_localExchangeLift M p).measurable)).comp (measurable_pi_apply i)
  have hMeas : Measurable (fun x : ι → Point ↦ ∑ d : ι → Bool, if s x = d then f d (Z x) else 0) :=
    Finset.measurable_sum _ fun d _ ↦
      Measurable.ite (hs (measurableSet_singleton d)) ((hF d).measurable.comp hZ) measurable_const
  have hEq (x : ι → Point) : (∑ d : ι → Bool, if s x = d then f d (Z x) else 0) = F x := by
    rw [Finset.sum_eq_single (s x), ite_eq_left rfl]
    · exact congrArg F (hCover x)
    · exact fun d _ hd ↦ ite_eq_right hd.symm
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  exact ⟨(funext hEq) ▸ hMeas, by
    let Q : Set (ι → Fin 3 → ℝ) := Icc 0 (fun _ _ ↦ max L.val M.val)
    have hQ : IsCompact Q := isCompact_Icc
    have hPos (x : Point) (k : Fin 3) :
        Sum.elim (localExchangeLift L o) (localExchangeLift M p) x k ∈ Icc 0 (max L.val M.val) := by
      cases x with
      | inl x =>
        have h := liftedCoordinate_mem_Ico L ((x - o) k)
        exact ⟨h.1, h.2.le.trans (le_max_left _ _)⟩
      | inr y =>
        have h := liftedCoordinate_mem_Ico M ((y - p) k)
        exact ⟨h.1, h.2.le.trans (le_max_right _ _)⟩
    choose C hC using fun d ↦ hQ.exists_bound_of_continuousOn (hF d).continuousOn
    refine ⟨∑ d : ι → Bool, max 0 (C d), fun x ↦ ?_⟩
    have hMem : Z x ∈ Q := ⟨fun i k ↦ (hPos (x i) k).1, fun i k ↦ (hPos (x i) k).2⟩
    have h := hC (s x) (Z x) hMem
    rw [hCover] at h
    exact h.trans ((le_max_right _ _).trans
      (Finset.single_le_sum (fun d _ ↦ le_max_left 0 (C d)) (Finset.mem_univ (s x))))⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem exchangeFillingInputProject_shift (s : Bool) (z : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) :
    exchangeFillingInputProject o p s (z + t • (Pi.single j 1 : Fin 3 → ℝ)) =
      Sum.map (fun x ↦ x + exchangeTorusShift L j t) (fun y ↦ y + exchangeTorusShift M j t)
        (exchangeFillingInputProject o p s z) := by
  cases s <;> simp [exchangeFillingInputProject, exchangeTorusShift, localExchangeProject,
    localTorusPositionProject_add, add_right_comm]

/-- Native input derivatives agree with the corresponding Cartesian
Fréchet derivatives on each of the two-species branches. -/
theorem exchangeFillingInputDirectionalDerivative_project_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : (ι → Point) → E}
    (a : ι) (j : Fin 3) (s : ι → Bool) (X : ι → Fin 3 → ℝ)
    (hF : ContDiff ℝ 1 (fun Z : ι → Fin 3 → ℝ ↦ F (fun i ↦ exchangeFillingInputProject o p (s i) (Z i)))) :
    exchangeFillingInputDirectionalDerivative a j F
      (fun i ↦ exchangeFillingInputProject o p (s i) (X i)) =
      fderiv ℝ (fun Z : ι → Fin 3 → ℝ ↦ F (fun i ↦ exchangeFillingInputProject o p (s i) (Z i))) X
        (Pi.single a (Pi.single j 1)) := by
  let G (Z : ι → Fin 3 → ℝ) := F (fun i ↦ exchangeFillingInputProject o p (s i) (Z i))
  let u : ι → Fin 3 → ℝ := Pi.single a (Pi.single j 1)
  have hPath : HasDerivAt (fun t : ℝ ↦ X + t • u) u 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add X)
  have hG : HasFDerivAt G (fderiv ℝ G X) (X + (0 : ℝ) • u) := by
    rw [zero_smul, add_zero]
    exact (hF.differentiable (by simp) X).hasFDerivAt
  rw [exchangeFillingInputDirectionalDerivative, ← (hG.comp_hasDerivAt 0 hPath).deriv]
  congr 1
  funext t
  apply congrArg F
  funext i
  by_cases hi : i = a
  · subst i
    simp only [exchangeFillingInputShiftAt, Function.update_self, Pi.add_apply,
      Pi.smul_apply, u, Pi.single_eq_same]
    exact (exchangeFillingInputProject_shift o p (s a) (X a) j t).symm
  · simp [exchangeFillingInputShiftAt, hi, u]

/-- Smooth native input waves and their coordinate derivatives are
square-integrable under the original labelled product volume. -/
theorem memLp_exchangeFillingInputSmooth {U : (ι → Point) → ℂ}
    (hU : ExchangeFillingInputSmooth o p U) :
    MemLp U 2 inputVolume ∧ ∀ a j, MemLp (exchangeFillingInputDirectionalDerivative a j U) 2 inputVolume := by
  let _ : IsFiniteMeasure (localExchangeSumVolume L M) := by unfold localExchangeSumVolume; infer_instance
  have hAux {F : (ι → Point) → ℂ} (hF : ∀ s : ι → Bool, Continuous (fun Z : ι → Fin 3 → ℝ ↦
      F (fun i ↦ exchangeFillingInputProject o p (s i) (Z i)))) : MemLp F 2 inputVolume := by
    obtain ⟨hm, B, hB⟩ := exchangeFillingInput_cover_measurable_bound o p hF
    exact (memLp_top_of_bound hm.aestronglyMeasurable B (Eventually.of_forall hB)).mono_exponent le_top
  refine ⟨hAux fun s ↦ (hU s).continuous, fun a j ↦ hAux fun s ↦ ?_⟩
  have hS := (hU s).of_le (by simp : (1 : WithTop ℕ∞) ≤ smoothOrder)
  simp_rw [exchangeFillingInputDirectionalDerivative_project_eq o p a j s _ hS]
  exact (hS.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- Each directional screening derivative has a measurable bounded
representative on the fixed total-number native torus product. -/
theorem measurable_bound_exchangeFillingScreenAngleDerivative
    {θ : ι → (ι → Point) → ℝ} (hθ : ExchangeFillingScreenAnglesSmooth o p θ)
    (a : ι) (j : Fin 3) (b : ι) :
    Measurable (exchangeFillingInputDirectionalDerivative a j (θ b)) ∧
      ∃ B : ℝ, ∀ x, |exchangeFillingInputDirectionalDerivative a j (θ b) x| ≤ B := by
  simpa only [Real.norm_eq_abs] using
    (exchangeFillingInput_cover_measurable_bound o p
      (F := exchangeFillingInputDirectionalDerivative a j (θ b)) (fun s ↦ by
        have hS := (hθ s b).of_le (by simp : (1 : WithTop ℕ∞) ≤ smoothOrder)
        simp_rw [exchangeFillingInputDirectionalDerivative_project_eq o p a j s _ hS]
        exact (hS.continuous_fderiv (by norm_num)).clm_apply continuous_const))

/-- Smooth screening has finite total directional cost on each fixed
particle-number sector, independently of the approximating wave. -/
theorem exists_exchangeFillingScreenAnglesSmooth_deriv_sq_bound
    {θ : ι → (ι → Point) → ℝ} (hθ : ExchangeFillingScreenAnglesSmooth o p θ)
    (a : ι) (j : Fin 3) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ x, (∑ b, exchangeFillingInputDirectionalDerivative a j (θ b) x ^ 2) ≤ Cs := by
  choose B hB using fun b ↦ (measurable_bound_exchangeFillingScreenAngleDerivative o p hθ a j b).2
  refine ⟨∑ b, B b ^ 2, Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _), fun x ↦ ?_⟩
  apply Finset.sum_le_sum
  intro b _
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB b x) 2

end
end BoseEinstein
