import BoseEinstein.ExchangeFillingNativeManyChartRouting

/-! Exact kinetic accounting across the two stages of the native multichart exchange. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

open private routedVolume_pi routeBranch measurable_routeBranch from BoseEinstein.ExchangeFillingNativeManyChartRouting
open private exchangeFillingAmplitude_eq_zero_of_invalid from BoseEinstein.ExchangeFillingNativeRoutingWave
open private measurable_screeningAmplitude from BoseEinstein.ExchangeFillingScreeningIsometryWave

variable {C ι : Type*} [Fintype C] [Fintype ι] [DecidableEq ι] [MeasurableSpace C]
variable {L M : SideLength}

local notation "InPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "ν" => Measure.pi (fun _ : ι ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : ι ↦ pointVolume C L M)

omit [Fintype C] [Fintype ι] [DecidableEq ι] in
private theorem measurable_forgetRoute' : Measurable (forgetRoute : Point → InPoint) :=
  Measurable.sumElim measurable_inl (measurable_inr.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

omit [Fintype C] [Fintype ι] [DecidableEq ι] in
private theorem measurable_readRoute' : Measurable (readRoute : Point → Bool) :=
  Measurable.sumElim measurable_const (measurable_fst.comp measurable_snd)

set_option maxHeartbeats 1300000 in
/-- A retained output slot from screening carries exactly its squared cosine survival factor. -/
theorem lintegral_routingValue_retainedObservable
    (θ : ι → (ι → InPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (U : (ι → InPoint) → ℂ) (hU : Measurable U) (a : ι)
    (w : (ι → InPoint) → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ z, ENNReal.ofReal (‖routingValue θ U z‖ ^ 2) *
        (if readRoute (z a) then 0 else w (fun i ↦ forgetRoute (z i))) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * w x * ENNReal.ofReal (Real.cos (θ a x) ^ 2) ∂ν := by
  let f (z : ι → Point) := fun i ↦ forgetRoute (z i)
  let g (z : ι → Point) := ENNReal.ofReal (‖routingValue θ U z‖ ^ 2) *
    (if readRoute (z a) then 0 else w (f z))
  let K (d : ι → Bool) (x : ι → InPoint) := (ENNReal.ofReal (‖U x‖ ^ 2) * w x) *
    ENNReal.ofReal (if d a then 0 else exchangeScreenAssignmentAmplitude (fun i ↦ θ i x) d ^ 2)
  have hf : Measurable f := Measurable.of_eval fun i ↦ measurable_forgetRoute'.comp (measurable_pi_apply i)
  have hg : Measurable g := (ENNReal.measurable_ofReal.comp ((measurable_routingValue θ hθ U hU).norm.pow_const 2)).mul
     (Measurable.ite ((measurable_readRoute'.comp (measurable_pi_apply a)) (measurableSet_singleton true))
       measurable_const (hw.comp hf))
  have hK (d : ι → Bool) : Measurable (K d) := by
    cases hd : d a
    · have hm : Measurable (fun x ↦ ENNReal.ofReal (‖U x‖ ^ 2) * w x *
          ENNReal.ofReal (exchangeScreenAssignmentAmplitude (fun i ↦ θ i x) d ^ 2)) :=
        ((ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2)).mul hw).mul
          (ENNReal.measurable_ofReal.comp ((measurable_screeningAmplitude θ hθ d).pow_const 2))
      simpa only [K, hd, Bool.false_eq_true, ite_false] using hm
    · simp [K, hd]
  change (∫⁻ z, g z ∂μ) = _
  calc
    _ = ∑ d : ι → Bool, ∫⁻ x, K d x ∂ν := by
      rw [routedVolume_pi, lintegral_finsetSum_measure]
      apply Finset.sum_congr rfl
      intro d _
      rw [lintegral_map hg (measurable_routeBranch d), ← lintegral_indicator (measurableSet_exchangeFillingValidRoute d)]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ exchangeFillingValidRoute d
      · rw [indicator_of_mem hx]
        have hForget : f (routeBranch d x) = x := by
          funext i
          change forgetRoute (tagRoute (d i) (x i)) = x i
          rcases x i with (_ | ⟨_, _⟩) <;> rfl
        have hRead : readRoute (routeBranch d x a) = d a := by
          change readRoute (tagRoute (d a) (x a)) = d a
          rcases ha : x a with (y | ⟨c, y⟩)
          · have h := hx a (mem_univ a)
            cases hd : d a
            · rfl
            · simp [hd, ha] at h
          · rfl
        unfold g
        rw [hForget, hRead, routingValue_tagRoute θ U d hx,
          norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ENNReal.ofReal_mul (sq_nonneg _)]
        cases hd : d a <;> simp [K, hd, mul_assoc, mul_comm]
      · rw [indicator_of_notMem hx]
        simp [K, exchangeFillingAmplitude_eq_zero_of_invalid θ hPhysical d hx]
    _ = _ := by
      rw [← lintegral_finsetSum _ (fun d _ ↦ hK d)]
      apply lintegral_congr
      intro x
      have hn (d : ι → Bool) : 0 ≤ (if d a then 0 else
        exchangeScreenAssignmentAmplitude (fun i ↦ θ i x) d ^ 2) := by split <;> positivity
      simp only [K, ← Finset.mul_sum]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun d _ ↦ hn d), sum_exchangeScreenAssignmentAmplitude_retained]

variable [DecidableEq C] [MeasurableSingletonClass C] (F : ExchangeFillingNativeChartFamily C L M)

/-- An input particle carries the angular weight of the corresponding living position. -/
def inputAngularWeight (c : C) (j : Fin 3) (t : InPoint) : ℝ≥0∞ :=
  F.angularWeight c j (tagRoute false t)

omit [Fintype C] in
theorem measurable_inputAngularWeight (c : C) (j : Fin 3) : Measurable (F.inputAngularWeight c j) := by
  have hTag : Measurable (tagRoute (C := C) (L := L) (M := M) false) := by
    change Measurable (Sum.elim Sum.inl (fun y : C × Torus M ↦ (Sum.inr (y.1, false, y.2) : Point)))
    exact Measurable.sumElim measurable_inl (measurable_inr.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  exact (F.measurable_angularWeight c j).comp hTag

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem angularWeight_eq_inputAngularWeight (c : C) (j : Fin 3) (t : Point) :
    F.angularWeight c j t = if readRoute t then 0 else F.inputAngularWeight c j (forgetRoute t) := by
  rcases t with x | ⟨d, b, y⟩
  · rfl
  · cases b
    · rfl
    · simp [angularWeight, livingFeature, readRoute]

/-- The exact rotation charge in one chart can be read against the original input wave
and the corresponding survival weight from screening. -/
theorem lintegral_routingValue_angularWeight (c : C) (a : ι) (j : Fin 3)
    (θ : ι → (ι → InPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (U : (ι → InPoint) → ℂ) (hU : Measurable U) :
    (∫⁻ z, F.angularWeight c j (z a) * ENNReal.ofReal (‖routingValue θ U z‖ ^ 2) ∂μ) =
      ∫⁻ x, (F.inputAngularWeight c j (x a) * ENNReal.ofReal (Real.cos (θ a x) ^ 2)) *
        ENNReal.ofReal (‖U x‖ ^ 2) ∂ν := by
  let w (x : ι → InPoint) := F.inputAngularWeight c j (x a)
  have hw : Measurable w := (F.measurable_inputAngularWeight c j).comp (measurable_pi_apply a)
  calc
    _ = ∫⁻ z, ENNReal.ofReal (‖routingValue θ U z‖ ^ 2) *
        (if readRoute (z a) then 0 else w (fun i ↦ forgetRoute (z i))) ∂μ := by
      apply lintegral_congr
      intro z
      rw [F.angularWeight_eq_inputAngularWeight c j]
      exact mul_comm _ _
    _ = ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * w x * ENNReal.ofReal (Real.cos (θ a x) ^ 2) ∂ν :=
      lintegral_routingValue_retainedObservable θ hθ hPhysical U hU a w hw
    _ = _ := lintegral_congr fun _ ↦ by unfold w; ac_rfl

section TotalKinetic

variable {m : ℕ}

local notation "νN" => Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)
local notation "μN" => Measure.pi (fun _ : Fin (m + 1) ↦ pointVolume C L M)
local notation "InWave" => (Fin (m + 1) → InPoint) → ℂ

/-- The complete native labelled wave after simultaneous routing and rotation. -/
def jointValue (θ : Fin (m + 1) → (Fin (m + 1) → InPoint) → ℝ) (U : InWave) :
    (Fin (m + 1) → Point) → ℂ :=
  F.rotate (List.finRange (m + 1)) (routingValue θ U)

/-- The exact squared screening-angle charge in a specified differentiation direction. -/
def screeningWeight (θ : Fin (m + 1) → (Fin (m + 1) → InPoint) → ℝ)
    (a : Fin (m + 1)) (j : Fin 3) (x : Fin (m + 1) → InPoint) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ b, inputDirectionalDerivative a j (θ b) x ^ 2)

set_option maxHeartbeats 1000000 in
/-- The full directional kinetic cost of the actual jointly exchanged wave.
The rotation term carries the survival factor of its own auxiliary coordinate. -/
theorem lintegral_directionalKinetic_jointValue
    (θ : Fin (m + 1) → (Fin (m + 1) → InPoint) → ℝ) (hθ : ∀ b, Measurable (θ b))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (U : InWave) (hU : Measurable U)
    (n : ℕ) (hNum : ∀ x, localExchangePhysicalCount (inputPhysicalTag ∘ x) ≠ n → U x = 0)
    (a : Fin (m + 1)) (j : Fin 3)
    (hDiffθ : ∀ b, InputDirectionallyDifferentiable a j (θ b)) (hDiffU : InputDirectionallyDifferentiable a j U) :
    (∫⁻ z, ENNReal.ofReal (‖directionalDerivative a j (F.jointValue θ U) z‖ ^ 2) ∂μN) =
      (∫⁻ x, ENNReal.ofReal (‖inputDirectionalDerivative a j U x‖ ^ 2) ∂νN) +
        (∫⁻ x, screeningWeight θ a j x * ENNReal.ofReal (‖U x‖ ^ 2) ∂νN) +
        ∑ c, ∫⁻ x, (F.inputAngularWeight c j (x a) * ENNReal.ofReal (Real.cos (θ a x) ^ 2)) *
          ENNReal.ofReal (‖U x‖ ^ 2) ∂νN := by
  unfold jointValue
  rw [F.lintegral_directionalKinetic_rotate_eq_angularWeight a j (routingValue θ U)
    (measurable_routingValue θ hθ U hU)
    (directionallyDifferentiable_routingValue θ U a j hDiffθ hDiffU) n
    (routingValue_fixedPhysicalNumber n θ U hNum) _ (List.nodup_finRange _) (by simp),
    lintegral_directionalKinetic_routing θ hθ hPhysical U hU a j hDiffθ hDiffU]
  simp_rw [F.lintegral_routingValue_angularWeight _ a j θ hθ hPhysical U hU]
  have hK : Measurable (fun x ↦ ENNReal.ofReal (‖inputDirectionalDerivative a j U x‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_inputDirectionalDerivative a j hU hDiffU).norm.pow_const 2)
  simp_rw [ENNReal.ofReal_add (sq_nonneg _) (by positivity : 0 ≤
    (∑ b, inputDirectionalDerivative a j (θ b) _ ^ 2) * ‖U _‖ ^ 2), ENNReal.ofReal_mul (Finset.sum_nonneg
      (fun b _ ↦ sq_nonneg (inputDirectionalDerivative a j (θ b) _)))]
  rw [lintegral_add_left hK]
  rfl

/-- Exact total kinetic accounting on the original independent input tori for
the simultaneous exchange of every labelled coordinate. -/
theorem lintegral_totalKinetic_jointValue
    (θ : Fin (m + 1) → (Fin (m + 1) → InPoint) → ℝ) (hθ : ∀ b, Measurable (θ b))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (U : InWave) (hU : Measurable U)
    (n : ℕ) (hNum : ∀ x, localExchangePhysicalCount (inputPhysicalTag ∘ x) ≠ n → U x = 0)
    (hDiffθ : ∀ a j b, InputDirectionallyDifferentiable a j (θ b))
    (hDiffU : ∀ a j, InputDirectionallyDifferentiable a j U) :
    (∑ q : Fin (m + 1) × Fin 3, ∫⁻ z, ENNReal.ofReal (‖directionalDerivative q.1 q.2
        (F.jointValue θ U) z‖ ^ 2) ∂μN) =
      (∑ q : Fin (m + 1) × Fin 3, ∫⁻ x, ENNReal.ofReal (‖inputDirectionalDerivative q.1 q.2 U x‖ ^ 2) ∂νN) +
      (∑ q : Fin (m + 1) × Fin 3, ∫⁻ x, screeningWeight θ q.1 q.2 x * ENNReal.ofReal (‖U x‖ ^ 2) ∂νN) +
      ∑ c, ∑ q : Fin (m + 1) × Fin 3, ∫⁻ x,
        (F.inputAngularWeight c q.2 (x q.1) * ENNReal.ofReal (Real.cos (θ q.1 x) ^ 2)) *
          ENNReal.ofReal (‖U x‖ ^ 2) ∂νN := by
  simp_rw [F.lintegral_directionalKinetic_jointValue θ hθ hPhysical U hU n hNum _ _ (hDiffθ _ _) (hDiffU _ _),
    Finset.sum_add_distrib]
  rw [Finset.sum_comm]

/-- The canonical angular charges of a whole native labelled input are controlled
by the collar expectations on each actual channel, with its own transition width. -/
theorem exists_sum_angularCharge_canonical_le_collar :
    ∃ D > (0 : ℝ), ∀ (c : C) {α β : ℝ}, α < β →
      F.angle c = canonicalExchangeRotationAngle (F.H c) α β →
      ∀ (θ : Fin (m + 1) → (Fin (m + 1) → InPoint) → ℝ) (U : InWave), Measurable U →
      (∑ q : Fin (m + 1) × Fin 3, ∫⁻ x,
        (F.inputAngularWeight c q.2 (x q.1) * ENNReal.ofReal (Real.cos (θ q.1 x) ^ 2)) *
          ENNReal.ofReal (‖U x‖ ^ 2) ∂νN) ≤
        ENNReal.ofReal ((D / (β - α)) ^ 2) *
          (∑ q : Fin (m + 1) × Fin 3, ∫⁻ x,
            F.collarIndicator c α β (tagRoute false (x q.1)) * ENNReal.ofReal (‖U x‖ ^ 2) ∂νN) := by
  obtain ⟨D, hD, hWeight⟩ := F.exists_angularWeight_canonical_le_collarIndicator
  refine ⟨D, hD, fun c {α β} hab hφ θ U hU ↦ ?_⟩
  have hTag : Measurable (tagRoute (C := C) (L := L) (M := M) false) := by
    change Measurable (Sum.elim Sum.inl (fun y : C × Torus M ↦ (Sum.inr (y.1, false, y.2) : Point)))
    exact Measurable.sumElim measurable_inl (measurable_inr.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  have hCollar : Measurable (fun x : Fin (m + 1) → InPoint ↦
      F.collarIndicator c α β (tagRoute false (x q.1)) * ENNReal.ofReal (‖U x‖ ^ 2)) :=
    ((F.measurable_collarIndicator c α β).comp (hTag.comp (measurable_pi_apply q.1))).mul
      (ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2))
  rw [← lintegral_const_mul _ hCollar]
  apply lintegral_mono
  intro x
  have hCos : ENNReal.ofReal (Real.cos (θ q.1 x) ^ 2) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [Real.sin_sq_add_cos_sq (θ q.1 x), sq_nonneg (Real.sin (θ q.1 x))])
  calc
    _ ≤ (F.inputAngularWeight c q.2 (x q.1) * 1) * ENNReal.ofReal (‖U x‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCos zero_le) zero_le
    _ ≤ (ENNReal.ofReal ((D / (β - α)) ^ 2) * F.collarIndicator c α β (tagRoute false (x q.1))) *
        ENNReal.ofReal (‖U x‖ ^ 2) := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (hWeight c q.2 hab hφ (tagRoute false (x q.1))) zero_le
    _ = _ := mul_assoc _ _ _

end TotalKinetic
end
end ExchangeFillingNativeChartFamily
end BoseEinstein
