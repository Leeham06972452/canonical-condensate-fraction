import BoseEinstein.ExchangeFillingNativeDerivativeCommute

/-! Smooth native branch waves have square-integrable torus derivatives. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal
noncomputable section

open private exchangeFillingChartProject_shift from BoseEinstein.ExchangeFillingNativeDerivativeCommute

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "Point" => ExchangeFillingChartPoint L M M
local notation "outputVolume" => Measure.pi fun _ : ι ↦
  exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M) (volume : Measure (Torus M))

/-- The directional derivative of a smooth native output pulls back to
the Cartesian Fréchet derivative on each species assignment. -/
theorem exchangeFillingDirectionalDerivative_project_eq {U : (ι → Point) → ℂ}
    (hU : ExchangeFillingChartSmooth o p p U) (a : ι) (j : Fin 3) (s : ι → Option Bool)
    (X : ι → Fin 3 → ℝ) :
    exchangeFillingDirectionalDerivative a j U
      (fun i ↦ exchangeFillingChartProject o p p (s i) (X i)) =
      fderiv ℝ (fun Y : ι → Fin 3 → ℝ ↦ U (fun i ↦ exchangeFillingChartProject o p p (s i) (Y i))) X
        (Pi.single a (Pi.single j 1)) := by
  let f (Y : ι → Fin 3 → ℝ) := U (fun i ↦ exchangeFillingChartProject o p p (s i) (Y i))
  let u : ι → Fin 3 → ℝ := Pi.single a (Pi.single j 1)
  have hPath : HasDerivAt (fun t : ℝ ↦ X + t • u) u 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add X)
  have hF : HasFDerivAt f (fderiv ℝ f X) (X + (0 : ℝ) • u) := by
    rw [zero_smul, add_zero]
    exact ((hU s).differentiable (by simp) X).hasFDerivAt
  have hComp := hF.comp_hasDerivAt 0 hPath
  change deriv _ 0 = _
  rw [← hComp.deriv]
  congr 1
  funext t
  apply congrArg U
  funext i
  by_cases hi : i = a
  · subst i
    simp only [exchangeFillingShiftAt, Function.update_self, Pi.add_apply, Pi.smul_apply, u,
      Pi.single_eq_same]
    exact (exchangeFillingChartProject_shift o p (s a) (X a) j t).symm
  · simp [exchangeFillingShiftAt, hi, u]

/-- Continuity of native directional derivatives on the covering
coordinates of every species branch. -/
theorem continuous_exchangeFillingDirectionalDerivative_project
    {U : (ι → Point) → ℂ} (hU : ExchangeFillingChartSmooth o p p U)
    (a : ι) (j : Fin 3) (s : ι → Option Bool) :
    Continuous (fun X : ι → Fin 3 → ℝ ↦ exchangeFillingDirectionalDerivative a j U
      (fun i ↦ exchangeFillingChartProject o p p (s i) (X i))) := by
  simp_rw [exchangeFillingDirectionalDerivative_project_eq o p hU a j s]
  exact (((hU s).of_le (by simp : (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞)))).continuous_fderiv
    (by norm_num)).clm_apply continuous_const

private def exchangeFillingOutputTag : Point → Option Bool :=
  Sum.elim (Sum.elim (fun _ ↦ some false) (fun _ ↦ some true)) (fun _ ↦ none)

private def exchangeFillingOutputLift : Point → Fin 3 → ℝ :=
  Sum.elim (Sum.elim (localExchangeLift L o) (localExchangeLift M p)) (localExchangeLift M p)

omit [Fintype ι] [DecidableEq ι] in
private theorem exchangeFillingOutputProject_lift (x : Point) :
    exchangeFillingChartProject o p p (exchangeFillingOutputTag x) (exchangeFillingOutputLift o p x) = x := by
  cases x with
  | inl y => cases y <;> simp [exchangeFillingOutputTag, exchangeFillingOutputLift, exchangeFillingChartProject]
  | inr y => simp [exchangeFillingOutputTag, exchangeFillingOutputLift, exchangeFillingChartProject]

/-- A complex wave measurable on the Cartesian cover of every species
assignment is measurable on the native labelled positions. -/
theorem measurable_exchangeFillingChartFunction {U : (ι → Point) → ℂ}
    (hU : ∀ d : ι → Option Bool,
      Measurable (fun X : ι → Fin 3 → ℝ ↦ U (fun i ↦ exchangeFillingChartProject o p p (d i) (X i)))) :
    Measurable U := by
  let s (x : ι → Point) := fun i ↦ exchangeFillingOutputTag (x i)
  let Z (x : ι → Point) := fun i ↦ exchangeFillingOutputLift o p (x i)
  let f (d : ι → Option Bool) (X : ι → Fin 3 → ℝ) :=
    U (fun i ↦ exchangeFillingChartProject o p p (d i) (X i))
  have hCover (x : ι → Point) : (fun i ↦ exchangeFillingChartProject o p p (s x i) (Z x i)) = x := by
    exact funext fun i ↦ exchangeFillingOutputProject_lift o p (x i)
  let _ : MeasurableSpace (Option Bool) := ⊤
  let _ : MeasurableSingletonClass (Option Bool) := ⟨fun _ ↦ trivial⟩
  have hs : Measurable s := Measurable.of_eval fun i ↦
    ((measurable_const.sumElim measurable_const).sumElim measurable_const).comp (measurable_pi_apply i)
  have hLf := (measurePreserving_localExchangeLift L o).measurable
  have hMf := (measurePreserving_localExchangeLift M p).measurable
  have hZ : Measurable Z := Measurable.of_eval fun i ↦
    ((hLf.sumElim hMf).sumElim hMf).comp (measurable_pi_apply i)
  let F (x : ι → Point) := ∑ d : ι → Option Bool, if s x = d then f d (Z x) else 0
  have hF : Measurable F := Finset.measurable_sum _
    (fun d _ ↦ Measurable.ite (hs (measurableSet_singleton d)) ((hU d).comp hZ) measurable_const)
  suffices hEq : F = U from hEq ▸ hF
  funext x
  unfold F
  rw [Finset.sum_eq_single (s x), ite_eq_left rfl]
  · exact congrArg U (hCover x)
  · exact fun d _ hd ↦ ite_eq_right (Ne.symm hd)
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- Smooth directional derivatives are measurable on the actual
three-species labelled position space. -/
theorem measurable_exchangeFillingDirectionalDerivative {U : (ι → Point) → ℂ}
    (hU : ExchangeFillingChartSmooth o p p U) (a : ι) (j : Fin 3) :
    Measurable (exchangeFillingDirectionalDerivative a j U) :=
  measurable_exchangeFillingChartFunction o p fun s ↦
    (continuous_exchangeFillingDirectionalDerivative_project o p hU a j s).measurable

set_option maxHeartbeats 1000000 in
/-- All directional kinetic integrals of a smooth native joint wave
are finite. This supplies the square-integrability premise in the
one-label reduction of the full rotation. -/
theorem memLp_exchangeFillingDirectionalDerivative {U : (ι → Point) → ℂ}
    (hU : ExchangeFillingChartSmooth o p p U) (a : ι) (j : Fin 3) :
    MemLp (exchangeFillingDirectionalDerivative a j U) 2 outputVolume := by
  let s (x : ι → Point) := fun i ↦ exchangeFillingOutputTag (x i)
  let Z (x : ι → Point) := fun i ↦ exchangeFillingOutputLift o p (x i)
  let f (d : ι → Option Bool) (X : ι → Fin 3 → ℝ) :=
    exchangeFillingDirectionalDerivative a j U (fun i ↦ exchangeFillingChartProject o p p (d i) (X i))
  have hCover (x : ι → Point) : (fun i ↦ exchangeFillingChartProject o p p (s x i) (Z x i)) = x :=
    funext fun i ↦ exchangeFillingOutputProject_lift o p (x i)
  have hCont d : Continuous (f d) := continuous_exchangeFillingDirectionalDerivative_project o p hU a j d
  have hMeas := measurable_exchangeFillingDirectionalDerivative o p hU a j
  let K : Set (ι → Fin 3 → ℝ) := Icc 0 (fun _ _ ↦ max L.val M.val)
  have hK : IsCompact K := isCompact_Icc
  have hPos (x : Point) (k : Fin 3) : exchangeFillingOutputLift o p x k ∈ Icc 0 (max L.val M.val) := by
    cases x with
    | inl x =>
      cases x with
      | inl x =>
        have h := liftedCoordinate_mem_Ico L ((x - o) k)
        exact ⟨h.1, h.2.le.trans (le_max_left _ _)⟩
      | inr x =>
        have h := liftedCoordinate_mem_Ico M ((x - p) k)
        exact ⟨h.1, h.2.le.trans (le_max_right _ _)⟩
    | inr x =>
      have h := liftedCoordinate_mem_Ico M ((x - p) k)
      exact ⟨h.1, h.2.le.trans (le_max_right _ _)⟩
  have hBounds d := hK.exists_bound_of_continuousOn (hCont d).continuousOn
  choose C hC using hBounds
  let B := ∑ d : ι → Option Bool, max 0 (C d)
  have hBound (x : ι → Point) : ‖exchangeFillingDirectionalDerivative a j U x‖ ≤ B := by
    have hx : Z x ∈ K := ⟨fun i k ↦ (hPos (x i) k).1, fun i k ↦ (hPos (x i) k).2⟩
    have h := hC (s x) (Z x) hx
    change ‖exchangeFillingDirectionalDerivative a j U
      (fun i ↦ exchangeFillingChartProject o p p (s x i) (Z x i))‖ ≤ _ at h
    rw [hCover] at h
    exact h.trans ((le_max_right _ _).trans
      (Finset.single_le_sum (fun d _ ↦ le_max_left 0 (C d)) (Finset.mem_univ (s x))))
  let _ : IsFiniteMeasure (localExchangeSumVolume L M) := by unfold localExchangeSumVolume; infer_instance
  let _ : IsFiniteMeasure (exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M)
      (volume : Measure (Torus M))) := by unfold exchangeFillingWithSpectatorMeasure; infer_instance
  exact (memLp_top_of_bound hMeas.aestronglyMeasurable B (Eventually.of_forall hBound)).mono_exponent le_top

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- On the smooth core, the full native kinetic integral reduces in every
direction to that of the single differentiated label's rotation. -/
theorem lintegral_exchangeFillingDirectionalDerivative_smooth_eq_oneLabel
    {a : ι} {H δ : ℝ} (hδ : 0 < δ) (hL : H ≤ L.val) (hM : H ≤ M.val)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ smoothOrder φ)
    (hSupport : Function.support φ ⊆ localExchangeInset H δ)
    (j : Fin 3) (U : (ι → Point) → ℂ) (hU : ExchangeFillingChartSmooth o p p U)
    (order : List ι) (hOrder : order.Nodup) (ha : a ∈ order) :
    (∫⁻ x, ENNReal.ofReal
      ‖exchangeFillingDirectionalDerivative a j (exchangeFillingPointwiseChartRotation o p H φ order U) x‖ ^ 2
      ∂outputVolume) =
      ∫⁻ x, ENNReal.ofReal
        ‖exchangeFillingDirectionalDerivative a j (exchangeFillingPointwiseChartStep o p H φ a U) x‖ ^ 2
        ∂outputVolume :=
  lintegral_exchangeFillingDirectionalDerivative_chartRotation_eq_oneLabel o p hδ hL hM hφ hSupport j U hU
    (memLp_exchangeFillingDirectionalDerivative o p
      (exchangeFillingPointwiseChartStep_smooth o p p hδ hL hM hφ hSupport a hU) a j)
    order hOrder ha

end
end BoseEinstein
