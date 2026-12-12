import BoseEinstein.ExchangeFillingNativeManyChartIntegral

/-! Label independence for the native rotation on disjoint charts. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter Set MeasureTheory
open scoped BigOperators ENNReal Topology
noncomputable section

open private chartPoint_shift rotateLabel_apply_physical_chart rotateLabel_apply_auxiliary_chart
  rotateLabel_apply_physical_exterior rotateLabel_apply_auxiliary_exterior rotateLabel_apply_discarded
  from BoseEinstein.ExchangeFillingNativeManyChartWave
open private exchangeFillingZone_eventually_outside from BoseEinstein.ExchangeFillingNativeOneLabelExterior

variable {C ι : Type*} [Fintype C] [DecidableEq C] [DecidableEq ι]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

local notation "Point" => ExchangeFillingManyChartPoint C L M

private def physicalAngle (c : C) := localExchangeAngle L (F.physicalOrigin c) (F.angle c)
private def auxiliaryAngle (c : C) := localExchangeAngle M (F.auxiliaryOrigin c) (F.angle c)

private def cosineChange (c : C) : Point → ℂ :=
  Sum.elim (fun y ↦ (Real.cos (F.physicalAngle c y) - 1 : ℝ))
    (fun y ↦ if y.1 = c ∧ y.2.1 = false then (Real.cos (F.auxiliaryAngle c y.2.2) - 1 : ℝ) else 0)

private def sineCoefficient (c : C) : Point → ℂ :=
  Sum.elim (fun y ↦ (Real.sin (F.physicalAngle c y) : ℂ))
    (fun y ↦ if y.1 = c ∧ y.2.1 = false then -(Real.sin (F.auxiliaryAngle c y.2.2) : ℂ) else 0)

private def coefficient : Option C → Point → ℂ
  | none => fun y ↦ 1 + ∑ c, F.cosineChange c y
  | some c => F.sineCoefficient c

private def partner (c : C) : Point → Point :=
  Sum.elim (fun y ↦ .inr (c, false, localExchangeTransport L M (F.physicalOrigin c) (F.auxiliaryOrigin c) y))
    (fun y ↦ .inl (localExchangeTransport M L (F.auxiliaryOrigin c) (F.physicalOrigin c) y.2.2))

private def destination : Option C → Point → Point
  | none => id
  | some c => F.partner c

private theorem rotateLabel_eq_sum (a : ι) (U : (ι → Point) → ℂ) (x : ι → Point) :
    F.rotateLabel a U x = ∑ k : Option C,
      F.coefficient k (x a) * U (Function.update x a (F.destination k (x a))) := by
  rw [rotateLabel, Fintype.sum_option]
  simp only [coefficient, destination, id_eq, Function.update_eq_self, add_mul, one_mul, Finset.sum_mul,
    add_assoc, ← Finset.sum_add_distrib]
  apply congrArg (U x + ·)
  apply Finset.sum_congr rfl
  intro c _
  rcases hx : x a with y | ⟨d, b, y⟩
  · simp [increment, hx, cosineChange, sineCoefficient, partner, physicalAngle]
  · cases b <;> by_cases hdc : d = c <;>
      simp [increment, hx, cosineChange, sineCoefficient, partner, hdc, auxiliaryAngle, sub_eq_add_neg]

/-- Rotations on distinct labels commute, even with all the auxiliary tori present. -/
theorem commute_rotateLabel {a b : ι} (hab : a ≠ b) :
    Function.Commute (F.rotateLabel a) (F.rotateLabel b) := by
  intro U
  funext x
  simp only [rotateLabel_eq_sum, Function.update_of_ne hab, Function.update_of_ne hab.symm,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Function.update_comm hab, ← mul_assoc, ← mul_assoc,
    mul_comm (F.coefficient l (x a)) (F.coefficient k (x b))]

theorem rotate_eq_of_perm {order rest : List ι} (h : order.Perm rest) (U : (ι → Point) → ℂ) :
    F.rotate order U = F.rotate rest U := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    simp only [rotate, List.foldr_cons] at ih ⊢
    rw [ih]
  | swap a b rest =>
    by_cases h : a = b
    · subst b
      rfl
    · exact F.commute_rotateLabel (Ne.symm h) _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The specified torus derivative exists along the exact labelled shifts. -/
def DirectionallyDifferentiable (a : ι) (j : Fin 3) (U : (ι → Point) → ℂ) : Prop :=
  ∀ x, DifferentiableAt ℝ (fun t ↦ U (Function.update x a (shiftPoint j t (x a)))) 0

private theorem differentiableAt_rotateLabel_interior (c : C) (a : ι) (j : Fin 3)
    (U : (ι → Point) → ℂ) (hU : DirectionallyDifferentiable a j U) (x : ι → Point)
    (z : Fin 3 → ℝ) (hz : ∀ k, z k ∈ Ioo 0 (F.H c)) (b : Bool) :
    let P := Function.update x a (F.chartPoint c b z)
    DifferentiableAt ℝ (fun t ↦ F.rotateLabel a U (Function.update P a (shiftPoint j t (P a)))) 0 := by
  let zt (t : ℝ) := z + t • (Pi.single j 1 : Fin 3 → ℝ)
  let Y (d : Bool) (t : ℝ) := Function.update x a (F.chartPoint c d (zt t))
  let A (t : ℝ) := U (Y false t)
  let B (t : ℝ) := U (Y true t)
  let g (t : ℝ) := F.angle c (zt t)
  have hPath (d : Bool) (t : ℝ) : Function.update (Y d 0) a (shiftPoint j t (Y d 0 a)) = Y d t := by
    simp [Y, zt, chartPoint_shift F]
  have hNear : ∀ᶠ t in 𝓝 0, zt t ∈ localHalfOpenCube 0 (F.H c) := by
    have hI (k : Fin 3) : ∀ᶠ t in 𝓝 0, zt t k ∈ Ioo 0 (F.H c) := by
      have hFun : Continuous (fun t ↦ zt t k) :=
        (continuous_apply k).comp (continuous_const.add (continuous_id.smul continuous_const))
      exact hFun.continuousAt (by simpa [zt] using Ioo_mem_nhds (hz k).1 (hz k).2)
    filter_upwards [eventually_all.2 hI] with t ht
    exact fun k _ ↦ ⟨(ht k).1.le, by simpa only [Pi.zero_apply, zero_add] using (ht k).2⟩
  have hg : DifferentiableAt ℝ g 0 := by
    have hDZ : HasDerivAt zt (Pi.single j 1) 0 := by
      simpa only [zt, one_smul] using
        (((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add z)
    have hZ := hDZ.differentiableAt
    exact ((F.smooth_angle c).differentiable (by simp) (zt 0)).comp 0 hZ
  have hA : DifferentiableAt ℝ A 0 := by simpa only [A, hPath] using hU (Y false 0)
  have hB : DifferentiableAt ℝ B 0 := by simpa only [B, hPath] using hU (Y true 0)
  have hC : DifferentiableAt ℝ (fun t ↦ (Real.cos (g t) : ℂ)) 0 :=
    Complex.ofRealCLM.differentiableAt.comp 0 hg.cos
  have hS : DifferentiableAt ℝ (fun t ↦ (Real.sin (g t) : ℂ)) 0 :=
    Complex.ofRealCLM.differentiableAt.comp 0 hg.sin
  dsimp only
  have hY : Y b 0 = Function.update x a (F.chartPoint c b z) := by simp [Y, zt]
  rw [← hY]
  simp only [hPath]
  cases b
  · apply ((hC.mul hA).add (hS.mul hB)).congr_of_eventuallyEq
    filter_upwards [hNear] with t ht
    exact rotateLabel_apply_physical_chart F c a U x ht
  · apply ((hS.neg.mul hA).add (hC.mul hB)).congr_of_eventuallyEq
    filter_upwards [hNear] with t ht
    exact rotateLabel_apply_auxiliary_chart F c a U x ht

/-- A rotated direction remains differentiable on the common interior and across its seams.
On the complement of the closed insets, the local rotation is the identity. -/
theorem directionallyDifferentiable_rotateLabel_self (a : ι) (j : Fin 3)
    (U : (ι → Point) → ℂ) (hU : DirectionallyDifferentiable a j U) :
    DirectionallyDifferentiable a j (F.rotateLabel a U) := by
  intro x
  have hInterior (c : C) {z : Fin 3 → ℝ} (hz : z ∈ localExchangeInset (F.H c) (F.margin c)) :
      ∀ k, z k ∈ Ioo 0 (F.H c) := by
    intro k
    have h : F.margin c ≤ z k ∧ z k ≤ F.H c - F.margin c := hz k (mem_univ k)
    exact ⟨(F.margin_pos c).trans_le h.1, h.2.trans_lt (sub_lt_self _ (F.margin_pos c))⟩
  rcases hx : x a with y | ⟨c, d, y⟩
  · by_cases h : ∃ c, y ∈ localExchangeProject L (F.physicalOrigin c) '' localExchangeInset (F.H c) (F.margin c)
    · obtain ⟨c, z, hz, rfl⟩ := h
      have he : Function.update x a (F.chartPoint c false z) = x := by
        rw [show F.chartPoint c false z = x a from hx.symm, Function.update_eq_self]
      simpa only [he, hx] using F.differentiableAt_rotateLabel_interior c a j U hU x z (hInterior c hz) false
    · have hOutside (c : C) := exchangeFillingZone_eventually_outside L (F.physicalOrigin c)
        (fun hc ↦ h ⟨c, hc⟩) j
      apply (hU x).congr_of_eventuallyEq
      filter_upwards [eventually_all.2 hOutside] with t ht
      simp only [hx, shiftPoint]
      exact rotateLabel_apply_physical_exterior F a U
        (Function.update x a (.inl (y + exchangeTorusShift L j t))) (Function.update_self _ _ _) ht
  · cases d
    · by_cases h : y ∈ localExchangeProject M (F.auxiliaryOrigin c) '' localExchangeInset (F.H c) (F.margin c)
      · obtain ⟨z, hz, rfl⟩ := h
        have he : Function.update x a (F.chartPoint c true z) = x := by
          rw [show F.chartPoint c true z = x a from hx.symm, Function.update_eq_self]
        simpa only [he, hx] using F.differentiableAt_rotateLabel_interior c a j U hU x z (hInterior c hz) true
      · have hOutside := exchangeFillingZone_eventually_outside M (F.auxiliaryOrigin c) h j
        apply (hU x).congr_of_eventuallyEq
        filter_upwards [hOutside] with t ht
        simp only [hx, shiftPoint]
        exact rotateLabel_apply_auxiliary_exterior F c a U
          (Function.update x a (.inr (c, false, y + exchangeTorusShift M j t))) (Function.update_self _ _ _) ht
    · apply (hU x).congr_of_eventuallyEq
      filter_upwards with t
      simp only [hx, shiftPoint]
      exact rotateLabel_apply_discarded F c a U
        (Function.update x a (.inr (c, true, y + exchangeTorusShift M j t))) (Function.update_self _ _ _)

private theorem hasDerivAt_rotateLabel_other {a b : ι} (hab : a ≠ b)
    (j : Fin 3) (U : (ι → Point) → ℂ) (hU : DirectionallyDifferentiable a j U) (x : ι → Point) :
    HasDerivAt (fun t ↦ F.rotateLabel b U (Function.update x a (shiftPoint j t (x a))))
      (F.rotateLabel b (directionalDerivative a j U) x) 0 := by
  have hTerm (k : Option C) : HasDerivAt
      (fun t ↦ F.coefficient k (x b) * U (Function.update (Function.update x b (F.destination k (x b)))
        a (shiftPoint j t (x a))))
      (F.coefficient k (x b) * directionalDerivative a j U (Function.update x b (F.destination k (x b)))) 0 := by
    simpa only [directionalDerivative, Function.update_of_ne hab] using
      ((hU (Function.update x b (F.destination k (x b)))).hasDerivAt.const_mul (F.coefficient k (x b)))
  have hSum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hTerm k
  convert hSum using 1
  · funext t
    simp only [rotateLabel_eq_sum, Function.update_of_ne hab.symm]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg (fun y ↦ F.coefficient k (x b) * U y)
      (Function.update_comm hab _ _ x)
  · exact F.rotateLabel_eq_sum b (directionalDerivative a j U) x

/-- Rotating the other label commutes with the actual torus derivative. -/
theorem directionalDerivative_rotateLabel_other {a b : ι} (hab : a ≠ b)
    (j : Fin 3) (U : (ι → Point) → ℂ) (hU : DirectionallyDifferentiable a j U) :
    directionalDerivative a j (F.rotateLabel b U) = F.rotateLabel b (directionalDerivative a j U) :=
  funext fun x ↦ (F.hasDerivAt_rotateLabel_other hab j U hU x).deriv

theorem directionallyDifferentiable_rotateLabel_other {a b : ι} (hab : a ≠ b)
    (j : Fin 3) (U : (ι → Point) → ℂ) (hU : DirectionallyDifferentiable a j U) :
    DirectionallyDifferentiable a j (F.rotateLabel b U) :=
  fun x ↦ (F.hasDerivAt_rotateLabel_other hab j U hU x).differentiableAt

/-- Rotations of all the other labels commute with differentiation. -/
theorem directionalDerivative_rotate_other {a : ι} (j : Fin 3) (U : (ι → Point) → ℂ)
    (hU : DirectionallyDifferentiable a j U) (rest : List ι) (ha : a ∉ rest) :
    DirectionallyDifferentiable a j (F.rotate rest U) ∧
      directionalDerivative a j (F.rotate rest U) = F.rotate rest (directionalDerivative a j U) := by
  induction rest with
  | nil => exact ⟨hU, rfl⟩
  | cons b rest ih =>
    have hab : a ≠ b ∧ a ∉ rest := by simpa only [List.mem_cons, not_or] using ha
    obtain ⟨hRest, hEq⟩ := ih hab.2
    have hDiff := F.directionallyDifferentiable_rotateLabel_other hab.1 j (F.rotate rest U) hRest
    have hD := F.directionalDerivative_rotateLabel_other hab.1 j (F.rotate rest U) hRest
    rw [hEq] at hD
    exact ⟨hDiff, hD⟩

section Measure

variable [MeasurableSpace C] [MeasurableSingletonClass C]

omit [Fintype C] [DecidableEq C] [MeasurableSingletonClass C] in
private theorem measurable_updatePoint (a : ι) :
    Measurable (fun z : (ι → Point) × Point ↦ Function.update z.1 a z.2) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i = a
  · subst i
    simpa only [Function.update_self] using
      (measurable_snd : Measurable (Prod.snd : (ι → Point) × Point → Point))
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply i).comp measurable_fst

omit [Fintype C] [DecidableEq C] in
private theorem measurableSet_living (c : C) :
    MeasurableSet {y : C × Bool × Torus M | y.1 = c ∧ y.2.1 = false} :=
  (measurable_fst (measurableSet_singleton c)).inter
    ((measurable_fst.comp measurable_snd) (measurableSet_singleton false))

private theorem measurable_coefficient (k : Option C) : Measurable (F.coefficient k) := by
  have hPh (c : C) : Measurable (F.physicalAngle c) :=
    measurable_localExchangeAngle L _ (F.smooth_angle c).continuous.measurable
  have hAu (c : C) : Measurable (F.auxiliaryAngle c) :=
    measurable_localExchangeAngle M _ (F.smooth_angle c).continuous.measurable
  cases k with
  | none =>
    apply measurable_const.add (Finset.measurable_sum _ fun c _ ↦ ?_)
    exact Measurable.sumElim
      (Complex.continuous_ofReal.measurable.comp ((Real.continuous_cos.measurable.comp (hPh c)).sub_const 1))
      (Measurable.ite (measurableSet_living c)
        (Complex.continuous_ofReal.measurable.comp
          (((Real.continuous_cos.measurable.comp (hAu c)).comp
            (measurable_snd.comp measurable_snd)).sub_const 1)) measurable_const)
  | some c =>
    exact Measurable.sumElim
      (Complex.continuous_ofReal.measurable.comp (Real.continuous_sin.measurable.comp (hPh c)))
      (Measurable.ite (measurableSet_living c)
        ((Complex.continuous_ofReal.measurable.comp
          ((Real.continuous_sin.measurable.comp (hAu c)).comp (measurable_snd.comp measurable_snd))).neg)
        measurable_const)

omit [Fintype C] [DecidableEq C] [MeasurableSingletonClass C] in
private theorem measurable_destination (k : Option C) : Measurable (F.destination k) := by
  cases k with
  | none => exact measurable_id
  | some c =>
    exact Measurable.sumElim
      ((measurable_auxiliaryPoint c false).comp (measurable_localExchangeTransport L M _ _))
      (measurable_inl.comp ((measurable_localExchangeTransport M L _ _).comp
        (measurable_snd.comp measurable_snd)))

theorem measurable_rotateLabel (a : ι) {U : (ι → Point) → ℂ} (hU : Measurable U) :
    Measurable (F.rotateLabel a U) := by
  rw [show F.rotateLabel a U = _ from funext (F.rotateLabel_eq_sum a U)]
  exact Finset.measurable_sum _ fun k _ ↦ ((F.measurable_coefficient k).comp (measurable_pi_apply a)).mul
    (hU.comp ((measurable_updatePoint a).comp (measurable_id.prodMk
      ((F.measurable_destination k).comp (measurable_pi_apply a)))))

omit [Fintype C] [DecidableEq C] [MeasurableSingletonClass C] in
private theorem measurable_shiftPoint (j : Fin 3) (t : ℝ) :
    Measurable (shiftPoint (C := C) (L := L) (M := M) j t) :=
  Measurable.sumElim (measurable_inl.comp (measurable_id.add_const _))
    (measurable_inr.comp (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).add_const _))))

omit [Fintype C] [DecidableEq C] [MeasurableSingletonClass C] in
theorem measurable_directionalDerivative (a : ι) (j : Fin 3) {U : (ι → Point) → ℂ}
    (hU : Measurable U) (hDiff : DirectionallyDifferentiable a j U) :
    Measurable (directionalDerivative a j U) := by
  let f (t : ℝ) (x : ι → Point) := U (Function.update x a (shiftPoint j t (x a)))
  apply measurable_of_tendsto_metrizable' (𝓝[≠] (0 : ℝ))
    (f := fun t x ↦ t⁻¹ • (f t x - f 0 x))
  · intro t
    have hf (r : ℝ) : Measurable (f r) := hU.comp ((measurable_updatePoint a).comp
      (measurable_id.prodMk ((measurable_shiftPoint j r).comp (measurable_pi_apply a))))
    exact (measurable_const : Measurable (fun _ : ι → Point ↦ t⁻¹)).smul ((hf t).sub (hf 0))
  · rw [tendsto_pi_nhds]
    intro x
    simpa only [f, zero_add, directionalDerivative] using
      hasDerivAt_iff_tendsto_slope_zero.mp (hDiff x).hasDerivAt

end Measure

section ProductVolume

variable [MeasurableSpace C] [MeasurableSingletonClass C]
variable {m : ℕ}

local notation "μ₁" => pointVolume C L M
local notation "μN" => Measure.pi (fun _ : Fin (m + 1) ↦ μ₁)
local notation "μrest" => Measure.pi (fun _ : Fin m ↦ μ₁)

private abbrev insertAt (a : Fin (m + 1)) (t : Point) (y : Fin m → Point) :=
  a.insertNth (α := fun _ : Fin (m + 1) ↦ Point) t y

omit [DecidableEq C] [MeasurableSingletonClass C] in
private theorem lintegral_split_label (a : Fin (m + 1)) (f : (Fin (m + 1) → Point) → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ x, f x ∂μN) = ∫⁻ y, ∫⁻ t, f (insertAt a t y) ∂μ₁ ∂μrest := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Point) a
  have he : MeasurePreserving e.symm (Measure.prod μ₁ μrest) μN :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ₁) a).symm _
  rw [← he.map_eq, lintegral_map hf he.measurable]
  have hFe : Measurable (fun z : Point × (Fin m → Point) ↦ f (e.symm z)) := hf.comp he.measurable
  rw [lintegral_prod_symm' _ hFe]
  rfl

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem update_insertNth (a : Fin (m + 1)) (t : Point) (y : Fin m → Point) :
    Function.update (insertAt a (.inl 0) y) a t = insertAt a t y := by
  funext i
  apply (Fin.forall_iff_succAbove a).mpr _ i
  constructor
  · simp only [Function.update_self, Fin.insertNth_apply_same]
  · intro k
    simp only [insertAt, Function.update_of_ne (a.succAbove_ne k), Fin.insertNth_apply_succAbove]

/-- A coordinate rotation preserves the mass of the entire actual labelled product wave. -/
theorem lintegral_product_norm_sq_rotateLabel (a : Fin (m + 1)) (U : (Fin (m + 1) → Point) → ℂ)
    (hU : Measurable U) :
    (∫⁻ x, ENNReal.ofReal (‖F.rotateLabel a U x‖ ^ 2) ∂μN) =
      ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) ∂μN := by
  have hV := F.measurable_rotateLabel a hU
  have hf : Measurable (fun x ↦ ENNReal.ofReal (‖F.rotateLabel a U x‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hV.norm.pow_const 2)
  have hg : Measurable (fun x ↦ ENNReal.ofReal (‖U x‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2)
  rw [lintegral_split_label a _ hf, lintegral_split_label a _ hg]
  apply lintegral_congr
  intro y
  have hUpdate : Measurable (fun t : Point ↦ Function.update (insertAt a (.inl 0) y) a t) :=
    (measurable_updatePoint a).comp (measurable_const.prodMk measurable_id)
  have h := F.lintegral_norm_sq_rotateLabel a U (insertAt a (.inl 0) y) (hU.comp hUpdate) (hV.comp hUpdate)
  simpa only [update_insertNth] using h

/-- The actual rotation of the labelled wave is measurable and preserves its native mass. -/
theorem measurable_lintegral_norm_sq_rotate (order : List (Fin (m + 1))) (U : (Fin (m + 1) → Point) → ℂ)
    (hU : Measurable U) :
    Measurable (F.rotate order U) ∧
      (∫⁻ x, ENNReal.ofReal (‖F.rotate order U x‖ ^ 2) ∂μN) =
        ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) ∂μN := by
  induction order with
  | nil => exact ⟨hU, rfl⟩
  | cons a rest ih =>
    exact ⟨F.measurable_rotateLabel a ih.1,
      (F.lintegral_product_norm_sq_rotateLabel a (F.rotate rest U) ih.1).trans ih.2⟩

omit [Fintype C] [DecidableEq C] [MeasurableSingletonClass C] in
private theorem measurable_angularDensity_insertNth (c : C) (a : Fin (m + 1)) (j : Fin 3)
    (U : (Fin (m + 1) → Point) → ℂ) (hU : Measurable U) :
    Measurable (fun yz : (Fin m → Point) × (Fin 3 → ℝ) ↦
      F.angularDensity c a j U (insertAt a (.inl 0) yz.1) yz.2) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Point) a
  have hInsert (b : Bool) : Measurable (fun yz : (Fin m → Point) × (Fin 3 → ℝ) ↦
      insertAt a (F.chartPoint c b yz.2) yz.1) :=
    e.symm.measurable.comp (((F.measurable_chartPoint c b).comp measurable_snd).prodMk measurable_fst)
  have hGrad : Measurable (fun z : Fin 3 → ℝ ↦ fderiv ℝ (F.angle c) z (Pi.single j 1)) :=
    (((F.smooth_angle c).of_le (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).continuous_fderiv
      (by norm_num) |>.clm_apply continuous_const).measurable
  have h (b : Bool) (yz : (Fin m → Point) × (Fin 3 → ℝ)) :
      Function.update (insertAt a (.inl 0) yz.1) a (F.chartPoint c b yz.2) =
        insertAt a (F.chartPoint c b yz.2) yz.1 := update_insertNth a _ _
  simp only [angularDensity, h]
  exact ENNReal.measurable_ofReal.comp (((hGrad.comp measurable_snd).pow_const 2).mul
    (((hU.comp (hInsert false)).norm.pow_const 2).add ((hU.comp (hInsert true)).norm.pow_const 2)))

set_option maxHeartbeats 1600000 in
/-- Exact kinetic balance of the actual labelled wave on all physical, retained, and discarded tori.
Each chart pays its own angular kinetic charge measured in the pre-rotation wave. -/
theorem lintegral_directionalKinetic_rotate
    (a : Fin (m + 1)) (j : Fin 3) (U : (Fin (m + 1) → Point) → ℂ)
    (hU : Measurable U) (hDiff : DirectionallyDifferentiable a j U)
    (n : ℕ) (hNum : ∀ x, localExchangePhysicalCount (physicalTag ∘ x) ≠ n → U x = 0)
    (order : List (Fin (m + 1))) (hOrder : order.Nodup) (ha : a ∈ order) :
    (∫⁻ x, ENNReal.ofReal (‖directionalDerivative a j (F.rotate order U) x‖ ^ 2) ∂μN) =
      (∫⁻ x, ENNReal.ofReal (‖directionalDerivative a j U x‖ ^ 2) ∂μN) +
        ∑ c, ∫⁻ y, ∫⁻ z, F.angularDensity c a j U (insertAt a (.inl 0) y) z ∂chartVolume (F.H c) ∂μrest := by
  let V := F.rotateLabel a U
  let K (Z : (Fin (m + 1) → Point) → ℂ) (x : Fin (m + 1) → Point) :=
    ENNReal.ofReal (‖directionalDerivative a j Z x‖ ^ 2)
  let A (c : C) (y : Fin m → Point) (z : Fin 3 → ℝ) :=
    F.angularDensity c a j U (insertAt a (.inl 0) y) z
  have hPerm := (List.perm_cons_erase ha).trans (List.perm_append_singleton a (order.erase a)).symm
  have hVDiff : DirectionallyDifferentiable a j V := F.directionallyDifferentiable_rotateLabel_self a j U hDiff
  have hDerivIn := measurable_directionalDerivative a j hU hDiff
  have hDerivOut := measurable_directionalDerivative a j (F.measurable_rotateLabel a hU) hVDiff
  rw [F.rotate_eq_of_perm hPerm U]
  have hRotate : F.rotate (order.erase a ++ [a]) U = F.rotate (order.erase a) V := by
    simp [rotate, List.foldr_append, V]
  rw [hRotate, (F.directionalDerivative_rotate_other j V hVDiff (order.erase a) hOrder.not_mem_erase).2,
    (F.measurable_lintegral_norm_sq_rotate (order.erase a) _ hDerivOut).2]
  change (∫⁻ x, K V x ∂μN) = (∫⁻ x, K U x ∂μN) + ∑ c, ∫⁻ y, ∫⁻ z, A c y z ∂chartVolume (F.H c) ∂μrest
  have hKIn : Measurable (K U) := ENNReal.measurable_ofReal.comp (hDerivIn.norm.pow_const 2)
  have hKOut : Measurable (K V) := ENNReal.measurable_ofReal.comp (hDerivOut.norm.pow_const 2)
  have hKin (y : Fin m → Point) :
      (∫⁻ t, K V (insertAt a t y) ∂μ₁) = (∫⁻ t, K U (insertAt a t y) ∂μ₁) +
        ∑ c, ∫⁻ z, A c y z ∂chartVolume (F.H c) := by
    have hUpdate : Measurable (fun t : Point ↦ Function.update (insertAt a (.inl 0) y) a t) :=
      (measurable_updatePoint a).comp (measurable_const.prodMk measurable_id)
    have h := F.lintegral_directionalKinetic_rotateLabel a j U hDiff n hNum
      (insertAt a (.inl 0) y) (hDerivIn.comp hUpdate) (hDerivOut.comp hUpdate)
    simpa only [update_insertNth] using h
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Point) a
  have hMeasK : Measurable (fun y : Fin m → Point ↦ ∫⁻ t, K U (insertAt a t y) ∂μ₁) := by
    apply Measurable.lintegral_prod_right
    exact hKIn.comp (e.symm.measurable.comp measurable_swap)
  have hA (c : C) : Measurable (fun y : Fin m → Point ↦ ∫⁻ z, A c y z ∂chartVolume (F.H c)) := by
    apply Measurable.lintegral_prod_right
    exact F.measurable_angularDensity_insertNth c a j U hU
  rw [lintegral_split_label a _ hKOut, lintegral_split_label a _ hKIn]
  simp_rw [hKin]
  rw [lintegral_add_left hMeasK, lintegral_finsetSum _ (fun c _ ↦ hA c)]

end ProductVolume
end
end ExchangeFillingNativeChartFamily
end BoseEinstein
