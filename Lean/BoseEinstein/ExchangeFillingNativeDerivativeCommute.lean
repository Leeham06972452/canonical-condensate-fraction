import BoseEinstein.ExchangeFillingNativeScreenAngles

/-! A native chart rotation commutes with differentiation in the other labels. -/

namespace BoseEinstein

open Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section

open private swapAt commute_swapAt from BoseEinstein.ExchangeFillingCoordinateRotationWave
open private exchangeFillingChartSwap exchangeFillingChartCos exchangeFillingChartSin
  from BoseEinstein.ExchangeFillingLabelledSmoothWave

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "Point" => ExchangeFillingChartPoint L M M

/-- Shift one Cartesian component of a position on its own species
torus. The physical, retained and discarded tags are kept. -/
def exchangeFillingShiftPoint (j : Fin 3) (t : ℝ) : Point → Point :=
  Sum.map (Sum.map (fun x ↦ x + exchangeTorusShift L j t) (fun y ↦ y + exchangeTorusShift M j t))
    (fun y ↦ y + exchangeTorusShift M j t)

/-- Shift a single Cartesian component of the indicated label. -/
def exchangeFillingShiftAt (a : ι) (j : Fin 3) (t : ℝ) (x : ι → Point) : ι → Point :=
  Function.update x a (exchangeFillingShiftPoint j t (x a))

/-- Differentiate the indicated Cartesian component on the particle's
own periodic torus. -/
def exchangeFillingDirectionalDerivative (a : ι) (j : Fin 3)
    (U : (ι → Point) → ℂ) (x : ι → Point) : ℂ :=
  deriv (fun t ↦ U (exchangeFillingShiftAt a j t x)) 0

omit [Fintype ι] in
private theorem exchangeFillingSwapAt_shiftAt {a b : ι} (hab : a ≠ b)
    (H : ℝ) (j : Fin 3) (t : ℝ) (x : ι → Point) :
    swapAt (exchangeFillingChartSwap o p H) b (exchangeFillingShiftAt a j t x) =
      exchangeFillingShiftAt a j t (swapAt (exchangeFillingChartSwap o p H) b x) := by
  funext i
  by_cases hi : i = a
  · subst i
    simp [swapAt, exchangeFillingShiftAt, hab]
  · by_cases hj : i = b
    · subst i
      simp [swapAt, exchangeFillingShiftAt, hab.symm]
    · simp [swapAt, exchangeFillingShiftAt, hi, hj]

omit [Fintype ι] in
/-- In the true native pointwise representative, rotations in any
other label commute with this Cartesian derivative. -/
theorem exchangeFillingDirectionalDerivative_chartStep {a b : ι} (hab : a ≠ b)
    (H : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (j : Fin 3) (U : (ι → Point) → ℂ)
    (hDiff : ∀ x, DifferentiableAt ℝ (fun t ↦ U (exchangeFillingShiftAt a j t x)) 0) :
    exchangeFillingDirectionalDerivative a j (exchangeFillingPointwiseChartStep o p H φ b U) =
      exchangeFillingPointwiseChartStep o p H φ b (exchangeFillingDirectionalDerivative a j U) := by
  funext x
  have hBase := (hDiff x).hasDerivAt
  have hSwap := (hDiff (swapAt (exchangeFillingChartSwap o p H) b x)).hasDerivAt
  let c := (exchangeFillingChartCos o p φ (x b) : ℂ)
  let d := (exchangeFillingChartSin o p φ (x b) : ℂ)
  have hDeriv := (hBase.const_mul c).add (hSwap.const_mul d)
  have hEq : (fun t ↦ exchangeFillingPointwiseChartStep o p H φ b U (exchangeFillingShiftAt a j t x)) =
      (fun t ↦ c * U (exchangeFillingShiftAt a j t x)) +
        (fun t ↦ d * U (exchangeFillingShiftAt a j t (swapAt (exchangeFillingChartSwap o p H) b x))) := by
    funext t
    have hb : exchangeFillingShiftAt a j t x b = x b := Function.update_of_ne hab.symm _ _
    rw [exchangeFillingPointwiseChartStep, hb, exchangeFillingSwapAt_shiftAt o p hab]
    rfl
  rw [exchangeFillingDirectionalDerivative, hEq, hDeriv.deriv]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem exchangeFillingChartProject_shift (s : Option Bool) (z : Fin 3 → ℝ)
    (j : Fin 3) (t : ℝ) :
    exchangeFillingChartProject o p p s (z + t • (Pi.single j 1 : Fin 3 → ℝ)) =
      exchangeFillingShiftPoint j t (exchangeFillingChartProject o p p s z) := by
  cases s with
  | none =>
    simp [exchangeFillingChartProject, exchangeFillingShiftPoint, exchangeTorusShift,
      localExchangeProject, localTorusPositionProject_add, add_right_comm]
  | some b =>
    cases b <;> simp [exchangeFillingChartProject, exchangeFillingShiftPoint, exchangeTorusShift,
      localExchangeProject, localTorusPositionProject_add, add_right_comm]

omit [DecidableEq ι] in
private theorem exists_exchangeFillingChartProject_lift (x : Point) :
    ∃ (s : Option Bool) (z : Fin 3 → ℝ), exchangeFillingChartProject o p p s z = x := by
  cases x with
  | inl u =>
    cases u with
    | inl u => exact ⟨some false, localExchangeLift L o u, by simp [exchangeFillingChartProject]⟩
    | inr u => exact ⟨some true, localExchangeLift M p u, by simp [exchangeFillingChartProject]⟩
  | inr u => exact ⟨none, localExchangeLift M p u, by simp [exchangeFillingChartProject]⟩

/-- Smoothness in the branch coordinates gives all native directional
derivatives on the tori. -/
theorem ExchangeFillingChartSmooth.differentiable_exchangeFillingShiftAt
    {U : (ι → Point) → ℂ} (hU : ExchangeFillingChartSmooth o p p U)
    (a : ι) (j : Fin 3) (x : ι → Point) :
    DifferentiableAt ℝ (fun t ↦ U (exchangeFillingShiftAt a j t x)) 0 := by
  choose s z h using fun i : ι ↦ exists_exchangeFillingChartProject_lift o p (x i)
  let Z (t : ℝ) (i : ι) := Function.update z a (z a + t • (Pi.single j 1 : Fin 3 → ℝ)) i
  have hZ : ContDiff ℝ smoothOrder Z := by
    apply contDiff_pi.2
    intro i
    by_cases hi : i = a
    · subst i
      simp only [Z, Function.update_self]
      exact contDiff_const.add (contDiff_id.smul contDiff_const)
    · simp only [Z, Function.update_of_ne hi]
      exact contDiff_const
  have hEq : (fun t ↦ U (exchangeFillingShiftAt a j t x)) =
      (fun t ↦ U (fun i ↦ exchangeFillingChartProject o p p (s i) (Z t i))) := by
    funext t
    apply congrArg U
    funext i
    by_cases hi : i = a
    · subst i
      simp only [exchangeFillingShiftAt, Function.update_self, Z]
      rw [exchangeFillingChartProject_shift, h]
    · simp only [exchangeFillingShiftAt, Function.update_of_ne hi, Z, h]
  rw [hEq]
  exact ((hU s).comp hZ).differentiable (by simp) 0

set_option maxHeartbeats 1100000 in
/-- Arbitrarily many rotations of other labels can be moved past a
given derivative of the native smooth representative. -/
theorem exchangeFillingDirectionalDerivative_chartRotation {a : ι}
    {H δ : ℝ} (hδ : 0 < δ) (hL : H ≤ L.val) (hM : H ≤ M.val)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ smoothOrder φ)
    (hSupport : Function.support φ ⊆ localExchangeInset H δ)
    (j : Fin 3) (U : (ι → Point) → ℂ) (hU : ExchangeFillingChartSmooth o p p U)
    (order : List ι) (hOrder : a ∉ order) :
    exchangeFillingDirectionalDerivative a j (exchangeFillingPointwiseChartRotation o p H φ order U) =
      exchangeFillingPointwiseChartRotation o p H φ order (exchangeFillingDirectionalDerivative a j U) := by
  induction order with
  | nil => rfl
  | cons b rest ih =>
    have hNot : a ≠ b ∧ a ∉ rest := by simpa only [List.mem_cons, not_or] using hOrder
    have hR := exchangeFillingPointwiseChartRotation_smooth o p p hδ hL hM hφ hSupport rest hU
    have hD := exchangeFillingDirectionalDerivative_chartStep o p hNot.1 H φ j
      (exchangeFillingPointwiseChartRotation o p H φ rest U)
      (hR.differentiable_exchangeFillingShiftAt o p a j)
    change exchangeFillingDirectionalDerivative a j
        (exchangeFillingPointwiseChartStep o p H φ b (exchangeFillingPointwiseChartRotation o p H φ rest U)) =
      exchangeFillingPointwiseChartStep o p H φ b
        (exchangeFillingPointwiseChartRotation o p H φ rest (exchangeFillingDirectionalDerivative a j U))
    rw [hD, ih hNot.2]

omit [Fintype ι] in
/-- Pointwise rotations commute on different labels, independently of
the chosen representative and without a differentiability premise. -/
theorem exchangeFillingPointwiseChartStep_commute (H : ℝ) (φ : (Fin 3 → ℝ) → ℝ)
    {a b : ι} (hab : a ≠ b) :
    Function.Commute (exchangeFillingPointwiseChartStep (D := M) o p H φ a)
      (exchangeFillingPointwiseChartStep (D := M) o p H φ b) := by
  intro U
  funext x
  unfold exchangeFillingPointwiseChartStep
  rw [commute_swapAt (exchangeFillingChartSwap (D := M) o p H) hab x]
  simp only [swapAt, hab, hab.symm, ite_false]
  ring

omit [Fintype ι] in
theorem exchangeFillingPointwiseChartRotation_eq_of_perm (H : ℝ) (φ : (Fin 3 → ℝ) → ℝ)
    {order₁ order₂ : List ι} (hOrder : order₁.Perm order₂) (U : (ι → Point) → ℂ) :
    exchangeFillingPointwiseChartRotation o p H φ order₁ U =
      exchangeFillingPointwiseChartRotation o p H φ order₂ U := by
  induction hOrder with
  | nil => rfl
  | cons a _ ih => simp only [exchangeFillingPointwiseChartRotation, List.foldr_cons] at ih ⊢; rw [ih]
  | swap a b rest =>
    by_cases hab : a = b
    · subst b
      rfl
    · exact exchangeFillingPointwiseChartStep_commute o p H φ (Ne.symm hab) _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

local notation "outputVolume" => Measure.pi fun _ : ι ↦
  exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M) (volume : Measure (Torus M))

set_option maxHeartbeats 1100000 in
/-- The integrated directional kinetic energy is unchanged by all
rotations of other labels. This holds on the full native product volume. -/
theorem lintegral_exchangeFillingDirectionalDerivative_chartRotation {a : ι}
    {H δ : ℝ} (hδ : 0 < δ) (hL : H ≤ L.val) (hM : H ≤ M.val)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ smoothOrder φ)
    (hSupport : Function.support φ ⊆ localExchangeInset H δ)
    (j : Fin 3) (U : (ι → Point) → ℂ) (hU : ExchangeFillingChartSmooth o p p U)
    (hD : MemLp (exchangeFillingDirectionalDerivative a j U) 2 outputVolume)
    (order : List ι) (hOrder : a ∉ order) :
    (∫⁻ x, ENNReal.ofReal
      ‖exchangeFillingDirectionalDerivative a j (exchangeFillingPointwiseChartRotation o p H φ order U) x‖ ^ 2
      ∂outputVolume) =
      ∫⁻ x, ENNReal.ofReal ‖exchangeFillingDirectionalDerivative a j U x‖ ^ 2 ∂outputVolume := by
  let V := exchangeFillingDirectionalDerivative a j U
  let v := hD.toLp V
  let T := exchangeFillingLabelledChartRotationWithSpectators L M o p (volume : Measure (Torus M))
    hL hM φ hφ.continuous.measurable (fun _ hx ↦ localExchangeInset_subset hδ (hSupport hx)) order
  have hRot : T v =ᵐ[outputVolume] exchangeFillingPointwiseChartRotation o p H φ order V :=
    exchangeFillingLabelledChartRotationWithSpectators_ae o p hL hM φ hφ.continuous.measurable
      (fun _ hx ↦ localExchangeInset_subset hδ (hSupport hx)) order volume v V hD.coeFn_toLp
  have hNorm (u : Lp ℂ 2 outputVolume) :
      (∫⁻ x, ENNReal.ofReal ‖u x‖ ^ 2 ∂outputVolume) = ENNReal.ofReal (‖u‖ ^ 2) := by
    have hu := norm_toLp_complex_sq (Lp.memLp u)
    rw [Lp.toLp_coeFn] at hu
    rw [hu, ofReal_integral_eq_lintegral_ofReal
      ((Lp.memLp u).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    congr 1
    funext x
    exact (ENNReal.ofReal_pow (norm_nonneg _) _).symm
  rw [exchangeFillingDirectionalDerivative_chartRotation o p hδ hL hM hφ hSupport j U hU order hOrder]
  calc
    _ = ∫⁻ x, ENNReal.ofReal ‖T v x‖ ^ 2 ∂outputVolume :=
      lintegral_congr_ae (hRot.symm.fun_comp fun z ↦ ENNReal.ofReal ‖z‖ ^ 2)
    _ = ∫⁻ x, ENNReal.ofReal ‖v x‖ ^ 2 ∂outputVolume := by rw [hNorm, hNorm, T.norm_map]
    _ = _ := lintegral_congr_ae (hD.coeFn_toLp.fun_comp fun z ↦ ENNReal.ofReal ‖z‖ ^ 2)

/-- Each directional energy of the full rotation reduces to the energy
after just the rotation of the differentiated label. The other labels
are true isometries on its differentiated wave. -/
theorem lintegral_exchangeFillingDirectionalDerivative_chartRotation_eq_oneLabel
    {a : ι} {H δ : ℝ} (hδ : 0 < δ) (hL : H ≤ L.val) (hM : H ≤ M.val)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ smoothOrder φ)
    (hSupport : Function.support φ ⊆ localExchangeInset H δ)
    (j : Fin 3) (U : (ι → Point) → ℂ) (hU : ExchangeFillingChartSmooth o p p U)
    (hD : MemLp (exchangeFillingDirectionalDerivative a j (exchangeFillingPointwiseChartStep o p H φ a U))
      2 outputVolume)
    (order : List ι) (hOrder : order.Nodup) (ha : a ∈ order) :
    (∫⁻ x, ENNReal.ofReal
      ‖exchangeFillingDirectionalDerivative a j (exchangeFillingPointwiseChartRotation o p H φ order U) x‖ ^ 2
      ∂outputVolume) =
      ∫⁻ x, ENNReal.ofReal
        ‖exchangeFillingDirectionalDerivative a j (exchangeFillingPointwiseChartStep o p H φ a U) x‖ ^ 2
        ∂outputVolume := by
  have hPerm := (List.perm_cons_erase ha).trans (List.perm_append_singleton a (order.erase a)).symm
  rw [exchangeFillingPointwiseChartRotation_eq_of_perm o p H φ hPerm U]
  have hSm := exchangeFillingPointwiseChartStep_smooth o p p hδ hL hM hφ hSupport a hU
  change (∫⁻ x, ENNReal.ofReal
      ‖exchangeFillingDirectionalDerivative a j
        ((order.erase a ++ [a]).foldr (exchangeFillingPointwiseChartStep o p H φ) U) x‖ ^ 2
      ∂outputVolume) = _
  rw [List.foldr_append]
  exact lintegral_exchangeFillingDirectionalDerivative_chartRotation o p hδ hL hM hφ hSupport j
    (exchangeFillingPointwiseChartStep o p H φ a U) hSm hD (order.erase a) hOrder.not_mem_erase

end
end BoseEinstein
