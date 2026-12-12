import BoseEinstein.ExchangeFillingNativeManyChartLp
import BoseEinstein.ExchangeFillingNativeKineticWeightLimit

/-! Closure of the actual directional form graph under simultaneous labelled exchange. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter Set MeasureTheory
open scoped BigOperators ENNReal Topology
noncomputable section

open private memLp_of_lintegral_norm_sq_lt_top from BoseEinstein.ExchangeFillingNativeManyChartLp
open private exchangeFilling_lintegral_norm_sq_toLp from BoseEinstein.ExchangeFillingNativeKineticBound
open private exchangeFilling_toLp_sub from BoseEinstein.ExchangeFillingNativeKineticClosure

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) {m : ℕ}

local notation "InPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "ν" => Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : Fin (m + 1) ↦ pointVolume C L M)
local notation "Θ" => Fin (m + 1) → (Fin (m + 1) → InPoint) → ℝ
local notation "InWave" => (Fin (m + 1) → InPoint) → ℂ
local notation "Wave" => (Fin (m + 1) → Point) → ℂ
local notation "Dir" => Fin (m + 1) × Fin 3

/-- Both exact angular charges in one directional graph identity. -/
def kineticWeight (θ : Θ) (q : Dir) (x : Fin (m + 1) → InPoint) : ℝ≥0∞ :=
  screeningWeight θ q.1 q.2 x +
    ∑ c, F.inputAngularWeight c q.2 (x q.1) * ENNReal.ofReal (Real.cos (θ q.1 x) ^ 2)

theorem measurable_kineticWeight (θ : Θ) (hθ : ∀ a, Measurable (θ a))
    (q : Dir) (hDiffθ : ∀ b, InputDirectionallyDifferentiable q.1 q.2 (θ b)) :
    Measurable (F.kineticWeight θ q) := by
  have hs : Measurable (screeningWeight θ q.1 q.2) := ENNReal.measurable_ofReal.comp
    (Finset.measurable_sum _ fun b _ ↦
      (measurable_inputDirectionalDerivative q.1 q.2 (hθ b) (hDiffθ b)).pow_const 2)
  exact hs.add (Finset.measurable_sum _ fun c _ ↦
    ((F.measurable_inputAngularWeight c q.2).comp (measurable_pi_apply q.1)).mul
      (ENNReal.measurable_ofReal.comp ((Real.continuous_cos.measurable.comp (hθ q.1)).pow_const 2)))

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem directionallyDifferentiable_jointValue (θ : Θ) (U : InWave) (q : Dir)
    (hDiffθ : ∀ b, InputDirectionallyDifferentiable q.1 q.2 (θ b))
    (hDiffU : InputDirectionallyDifferentiable q.1 q.2 U) :
    DirectionallyDifferentiable q.1 q.2 (F.jointValue θ U) := by
  unfold jointValue
  generalize List.finRange (m + 1) = order
  induction order with
  | nil => exact directionallyDifferentiable_routingValue θ U q.1 q.2 hDiffθ hDiffU
  | cons a rest ih =>
    by_cases h : q.1 = a
    · subst a
      exact F.directionallyDifferentiable_rotateLabel_self q.1 q.2 _ ih
    · exact F.directionallyDifferentiable_rotateLabel_other h q.2 _ ih

theorem lintegral_directionalKinetic_jointValue_eq_weight
    (θ : Θ) (hθ : ∀ b, Measurable (θ b)) (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (U : InWave) (hU : Measurable U)
    (n : ℕ) (hNum : ∀ x, localExchangePhysicalCount (inputPhysicalTag ∘ x) ≠ n → U x = 0)
    (q : Dir) (hDiffθ : ∀ b, InputDirectionallyDifferentiable q.1 q.2 (θ b))
    (hDiffU : InputDirectionallyDifferentiable q.1 q.2 U) :
    (∫⁻ z, ENNReal.ofReal (‖directionalDerivative q.1 q.2 (F.jointValue θ U) z‖ ^ 2) ∂μ) =
      (∫⁻ x, ENNReal.ofReal (‖inputDirectionalDerivative q.1 q.2 U x‖ ^ 2) ∂ν) +
        ∫⁻ x, F.kineticWeight θ q x * ENNReal.ofReal (‖U x‖ ^ 2) ∂ν := by
  rw [F.lintegral_directionalKinetic_jointValue θ hθ hPhysical U hU n hNum q.1 q.2 hDiffθ hDiffU, add_assoc]
  unfold kineticWeight
  simp_rw [add_mul, Finset.sum_mul]
  have hS : Measurable (fun x ↦ screeningWeight θ q.1 q.2 x * ENNReal.ofReal (‖U x‖ ^ 2)) :=
    (ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun b _ ↦
      (measurable_inputDirectionalDerivative q.1 q.2 (hθ b) (hDiffθ b)).pow_const 2)).mul
      (ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2))
  rw [lintegral_add_left hS, lintegral_finsetSum]
  intro c _
  exact (((F.measurable_inputAngularWeight c q.2).comp (measurable_pi_apply q.1)).mul
    (ENNReal.measurable_ofReal.comp ((Real.continuous_cos.measurable.comp (hθ q.1)).pow_const 2))).mul
    (ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2))

set_option maxHeartbeats 1300000 in
/-- A bounded exact angular weight transfers the genuine directional derivative into L²
and gives the corresponding estimate in the graph norm. -/
theorem exists_memLp_jointDirectionalDerivative_le
    (θ : Θ) (hθ : ∀ b, Measurable (θ b)) (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (U : InWave) (hU : Measurable U)
    (n : ℕ) (hNum : ∀ x, localExchangePhysicalCount (inputPhysicalTag ∘ x) ≠ n → U x = 0)
    (q : Dir) (hDiffθ : ∀ b, InputDirectionallyDifferentiable q.1 q.2 (θ b))
    (hDiffU : InputDirectionallyDifferentiable q.1 q.2 U)
    (hULp : MemLp U 2 ν) (hDU : MemLp (inputDirectionalDerivative q.1 q.2 U) 2 ν)
    {B : ℝ} (hB : 0 ≤ B) (hWeight : ∀ x, F.kineticWeight θ q x ≤ ENNReal.ofReal B) :
    ∃ h : MemLp (directionalDerivative q.1 q.2 (F.jointValue θ U)) 2 μ,
      ‖h.toLp (directionalDerivative q.1 q.2 (F.jointValue θ U))‖ ^ 2 ≤
        ‖hDU.toLp (inputDirectionalDerivative q.1 q.2 U)‖ ^ 2 + B * ‖hULp.toLp U‖ ^ 2 := by
  let D := directionalDerivative q.1 q.2 (F.jointValue θ U)
  have hMeas := measurable_directionalDerivative q.1 q.2 (F.measurable_jointValue θ hθ U hU)
    (F.directionallyDifferentiable_jointValue θ U q hDiffθ hDiffU)
  have hBound : (∫⁻ z, ENNReal.ofReal (‖D z‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (‖hDU.toLp (inputDirectionalDerivative q.1 q.2 U)‖ ^ 2 + B * ‖hULp.toLp U‖ ^ 2) := by
    rw [ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg hB (sq_nonneg _)), ENNReal.ofReal_mul hB,
      ← exchangeFilling_lintegral_norm_sq_toLp hDU, ← exchangeFilling_lintegral_norm_sq_toLp hULp,
      F.lintegral_directionalKinetic_jointValue_eq_weight θ hθ hPhysical U hU n hNum q hDiffθ hDiffU]
    apply add_le_add_right
    have hMass : Measurable (fun x ↦ ENNReal.ofReal (‖U x‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2)
    rw [← lintegral_const_mul _ hMass]
    exact lintegral_mono fun x ↦ mul_le_mul_of_nonneg_right (hWeight x) zero_le
  have h := memLp_of_lintegral_norm_sq_lt_top hMeas (hBound.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨h, ?_⟩
  rw [exchangeFilling_lintegral_norm_sq_toLp h] at hBound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hBound

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem kineticWeight_toReal_le (θ : Θ) (q : Dir) {B : ℝ} (hB : 0 ≤ B)
    (hWeight : ∀ x, F.kineticWeight θ q x ≤ ENNReal.ofReal B) (x : Fin (m + 1) → InPoint) :
    (F.kineticWeight θ q x).toReal ≤ B := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hWeight x)
  rwa [ENNReal.toReal_ofReal hB] at h

set_option maxHeartbeats 1300000 in
/-- The exact directional cost on a genuine L² core wave uses its own
measured screen and chart weights on the original input. -/
theorem norm_sq_jointDirectionalDerivative_toLp_eq
    (θ : Θ) (hθ : ∀ b, Measurable (θ b)) (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (U : InWave) (hU : Measurable U)
    (n : ℕ) (hNum : ∀ x, localExchangePhysicalCount (inputPhysicalTag ∘ x) ≠ n → U x = 0)
    (q : Dir) (hDiffθ : ∀ b, InputDirectionallyDifferentiable q.1 q.2 (θ b))
    (hDiffU : InputDirectionallyDifferentiable q.1 q.2 U)
    (hULp : MemLp U 2 ν) (hDU : MemLp (inputDirectionalDerivative q.1 q.2 U) 2 ν)
    (hDW : MemLp (directionalDerivative q.1 q.2 (F.jointValue θ U)) 2 μ)
    {B : ℝ} (hB : 0 ≤ B) (hWeight : ∀ x, F.kineticWeight θ q x ≤ ENNReal.ofReal B) :
    ‖hDW.toLp (directionalDerivative q.1 q.2 (F.jointValue θ U))‖ ^ 2 =
      ‖hDU.toLp (inputDirectionalDerivative q.1 q.2 U)‖ ^ 2 +
        ∫ x, (F.kineticWeight θ q x).toReal * ‖hULp.toLp U x‖ ^ 2 ∂ν := by
  let w (x : Fin (m + 1) → InPoint) := (F.kineticWeight θ q x).toReal
  have hMeas : Measurable w := (F.measurable_kineticWeight θ hθ q hDiffθ).ennreal_toReal
  have hw (x : Fin (m + 1) → InPoint) : 0 ≤ w x := ENNReal.toReal_nonneg
  have hInt := integrable_weighted_norm_sq w hMeas hw (F.kineticWeight_toReal_le θ q hB hWeight)
    (hULp.toLp U)
  have hMass : (∫⁻ x, F.kineticWeight θ q x * ENNReal.ofReal (‖U x‖ ^ 2) ∂ν) =
      ENNReal.ofReal (∫ x, w x * ‖hULp.toLp U x‖ ^ 2 ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun x ↦ mul_nonneg (hw x) (sq_nonneg _))]
    apply lintegral_congr_ae
    filter_upwards [hULp.coeFn_toLp] with x hx
    rw [hx, ENNReal.ofReal_mul (hw x), show ENNReal.ofReal (w x) = F.kineticWeight θ q x from
      ENNReal.ofReal_toReal ((hWeight x).trans_lt ENNReal.ofReal_lt_top).ne]
  have he := F.lintegral_directionalKinetic_jointValue_eq_weight θ hθ hPhysical U hU n hNum q hDiffθ hDiffU
  rw [exchangeFilling_lintegral_norm_sq_toLp hDW, exchangeFilling_lintegral_norm_sq_toLp hDU, hMass,
    ← ENNReal.ofReal_add (sq_nonneg _) (integral_nonneg fun x ↦ mul_nonneg (hw x) (sq_nonneg _))] at he
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (by positivity)).mp he

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem inputDerivative_sub (q : Dir) {U V : InWave}
    (hU : InputDirectionallyDifferentiable q.1 q.2 U) (hV : InputDirectionallyDifferentiable q.1 q.2 V) :
    inputDirectionalDerivative q.1 q.2 (U - V) =
      inputDirectionalDerivative q.1 q.2 U - inputDirectionalDerivative q.1 q.2 V := by
  funext x
  exact ((hU x).hasDerivAt.sub (hV x).hasDerivAt).deriv

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem outputDerivative_sub (q : Dir) {U V : Wave}
    (hU : DirectionallyDifferentiable q.1 q.2 U) (hV : DirectionallyDifferentiable q.1 q.2 V) :
    directionalDerivative q.1 q.2 (U - V) =
      directionalDerivative q.1 q.2 U - directionalDerivative q.1 q.2 V := by
  funext x
  exact ((hU x).hasDerivAt.sub (hV x).hasDerivAt).deriv

/-- Directional test jets on the actual output tori.
The set of test representatives can impose the hard-core support condition. -/
def outputDirectionalJets (A : Set Wave) :
    Set (Lp ℂ 2 μ × (Dir → Lp ℂ 2 μ)) :=
  {J | ∃ (V : Wave), V ∈ A ∧ Measurable V ∧ (∀ q : Dir, DirectionallyDifferentiable q.1 q.2 V) ∧
    ∃ (hV : MemLp V 2 μ) (hD : ∀ q : Dir, MemLp (directionalDerivative q.1 q.2 V) 2 μ),
      J = (hV.toLp V, fun q ↦ (hD q).toLp (directionalDerivative q.1 q.2 V))}

set_option maxHeartbeats 1900000 in
/-- The actual native isometry carries a graph limit of fixed-number input
approximants into the closed output kinetic graph. Restrictions shared by
the transformed approximants, such as hard-core support, are retained in the chosen graph. -/
theorem exists_jointIsometry_outputForm
    (θ : Θ) (hθ : ∀ b, Measurable (θ b)) (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (hDiffθ : ∀ (q : Dir) b, InputDirectionallyDifferentiable q.1 q.2 (θ b))
    (B : Dir → ℝ) (hB : ∀ q, 0 ≤ B q) (hWeight : ∀ q x, F.kineticWeight θ q x ≤ ENNReal.ofReal (B q))
    (U : ℕ → InWave) (hU : ∀ k, Measurable (U k))
    (hDiffU : ∀ k (q : Dir), InputDirectionallyDifferentiable q.1 q.2 (U k))
    (n : ℕ) (hNum : ∀ k x, localExchangePhysicalCount (inputPhysicalTag ∘ x) ≠ n → U k x = 0)
    (hULp : ∀ k, MemLp (U k) 2 ν)
    (hD : ∀ k (q : Dir), MemLp (inputDirectionalDerivative q.1 q.2 (U k)) 2 ν)
    (u : Lp ℂ 2 ν) (du : Dir → Lp ℂ 2 ν)
    (hu : Tendsto (fun k ↦ (hULp k).toLp (U k)) atTop (𝓝 u))
    (hdu : ∀ q, Tendsto (fun k ↦ (hD k q).toLp (inputDirectionalDerivative q.1 q.2 (U k))) atTop (𝓝 (du q)))
    (A : Set Wave) (hA : ∀ k, F.jointValue θ (U k) ∈ A) :
    ∃ e : Dir → Lp ℂ 2 μ,
      (F.jointIsometry θ hθ hPhysical u, e) ∈ closure (outputDirectionalJets A) ∧
      (∀ q, ‖e q‖ ^ 2 ≤ ‖du q‖ ^ 2 + B q * ‖u‖ ^ 2) ∧
      ∀ q, ‖e q‖ ^ 2 = ‖du q‖ ^ 2 + ∫ x, (F.kineticWeight θ q x).toReal * ‖u x‖ ^ 2 ∂ν := by
  let T := F.jointIsometry θ hθ hPhysical
  let W (k : ℕ) := F.jointValue θ (U k)
  let v (k : ℕ) := (hULp k).toLp (U k)
  let dv (k : ℕ) (q : Dir) := (hD k q).toLp (inputDirectionalDerivative q.1 q.2 (U k))
  have hWMeas (k : ℕ) : Measurable (W k) := F.measurable_jointValue θ hθ (U k) (hU k)
  have hWdiff (k : ℕ) (q : Dir) : DirectionallyDifferentiable q.1 q.2 (W k) :=
    F.directionallyDifferentiable_jointValue θ (U k) q (hDiffθ q) (hDiffU k q)
  have hWLP (k : ℕ) : MemLp (W k) 2 μ := F.memLp_jointValue θ hθ hPhysical (U k) (hU k) (hULp k)
  have hDW (k : ℕ) (q : Dir) := (F.exists_memLp_jointDirectionalDerivative_le θ hθ hPhysical
    (U k) (hU k) n (hNum k) q (hDiffθ q) (hDiffU k q) (hULp k) (hD k q) (hB q) (hWeight q)).choose
  let D (k : ℕ) (q : Dir) := (hDW k q).toLp (directionalDerivative q.1 q.2 (W k))
  have hApprox (k : ℕ) (q : Dir) : ‖D k q‖ ^ 2 ≤ ‖dv k q‖ ^ 2 + B q * ‖v k‖ ^ 2 :=
    (F.exists_memLp_jointDirectionalDerivative_le θ hθ hPhysical (U k) (hU k) n (hNum k) q
      (hDiffθ q) (hDiffU k q) (hULp k) (hD k q) (hB q) (hWeight q)).choose_spec
  have hDiff (q : Dir) (i k : ℕ) : ‖D i q - D k q‖ ^ 2 ≤ ‖dv i q - dv k q‖ ^ 2 + B q * ‖v i - v k‖ ^ 2 := by
    have hSub : InputDirectionallyDifferentiable q.1 q.2 (U i - U k) :=
      fun x ↦ (hDiffU i q x).sub (hDiffU k q x)
    have hSubNum x (hx : localExchangePhysicalCount (inputPhysicalTag ∘ x) ≠ n) :
        (U i - U k) x = 0 := by simp [hNum i x hx, hNum k x hx]
    have hDeriv := inputDerivative_sub q (hDiffU i q) (hDiffU k q)
    have hSubDU : MemLp (inputDirectionalDerivative q.1 q.2 (U i - U k)) 2 ν :=
      hDeriv ▸ (hD i q).sub (hD k q)
    obtain ⟨hSubW, h⟩ := F.exists_memLp_jointDirectionalDerivative_le θ hθ hPhysical (U i - U k)
      ((hU i).sub (hU k)) n hSubNum q (hDiffθ q) hSub ((hULp i).sub (hULp k)) hSubDU (hB q) (hWeight q)
    have hDWsub : directionalDerivative q.1 q.2 (F.jointValue θ (U i - U k)) =
        directionalDerivative q.1 q.2 (W i) - directionalDerivative q.1 q.2 (W k) := by
      rw [F.jointValue_sub]
      exact outputDerivative_sub q (hWdiff i q) (hWdiff k q)
    rw [exchangeFilling_toLp_sub (hDW i q) (hDW k q) hSubW hDWsub,
      exchangeFilling_toLp_sub (hD i q) (hD k q) hSubDU hDeriv, (hULp i).toLp_sub (hULp k)] at h
    exact h
  have hDir (q : Dir) : ∃ e : Lp ℂ 2 μ, Tendsto (fun k ↦ D k q) atTop (𝓝 e) ∧
      ‖e‖ ^ 2 ≤ ‖du q‖ ^ 2 + B q * ‖u‖ ^ 2 := by
    have hDistV := cauchySeq_iff_tendsto_dist_atTop_0.mp (hu.cauchySeq)
    have hDistD := cauchySeq_iff_tendsto_dist_atTop_0.mp ((hdu q).cauchySeq)
    have hBound : Tendsto (fun z : ℕ × ℕ ↦ ‖dv z.1 q - dv z.2 q‖ ^ 2 + B q * ‖v z.1 - v z.2‖ ^ 2)
        atTop (𝓝 0) := by
      simpa only [← dist_eq_norm, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using
        (hDistD.pow 2).add ((hDistV.pow 2).const_mul (B q))
    have hCauchy : CauchySeq (fun k ↦ D k q) := by
      apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
      have hSq : Tendsto (fun z : ℕ × ℕ ↦ ‖D z.1 q - D z.2 q‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _) (fun z ↦ hDiff q z.1 z.2) hBound
      have hRoot := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
      change Tendsto (fun z : ℕ × ℕ ↦ Real.sqrt (‖D z.1 q - D z.2 q‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) at hRoot
      simp only [dist_eq_norm]
      simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hRoot
    obtain ⟨e, he⟩ := cauchySeq_tendsto_of_complete hCauchy
    refine ⟨e, he, ?_⟩
    exact le_of_tendsto_of_tendsto' (he.norm.pow 2) (((hdu q).norm.pow 2).add ((hu.norm.pow 2).const_mul (B q)))
      (fun k ↦ hApprox k q)
  choose e he hE using hDir
  have hExact (q : Dir) : ‖e q‖ ^ 2 = ‖du q‖ ^ 2 + ∫ x, (F.kineticWeight θ q x).toReal * ‖u x‖ ^ 2 ∂ν := by
    let w (x : Fin (m + 1) → InPoint) := (F.kineticWeight θ q x).toReal
    have hMeas : Measurable w := (F.measurable_kineticWeight θ hθ q (hDiffθ q)).ennreal_toReal
    have hContinuous : Continuous (fun ψ : Lp ℂ 2 ν ↦ ∫ x, w x * ‖ψ x‖ ^ 2 ∂ν) :=
      continuous_integral_weighted_norm_sq w hMeas
      (fun _ ↦ ENNReal.toReal_nonneg) (F.kineticWeight_toReal_le θ q (hB q) (hWeight q))
    have hRight := ((hdu q).norm.pow 2).add ((hContinuous.tendsto u).comp hu)
    apply tendsto_nhds_unique ((he q).norm.pow 2)
    apply hRight.congr
    intro k
    exact (F.norm_sq_jointDirectionalDerivative_toLp_eq θ hθ hPhysical (U k) (hU k) n (hNum k)
      q (hDiffθ q) (hDiffU k q) (hULp k) (hD k q) (hDW k q) (hB q) (hWeight q)).symm
  refine ⟨e, ?_, hE, hExact⟩
  have hTend : Tendsto (fun k ↦ (T (v k), D k)) atTop (𝓝 (T u, e)) :=
    ((T.continuous.tendsto u).comp hu).prodMk_nhds (tendsto_pi_nhds.2 he)
  apply mem_closure_of_tendsto hTend
  apply Eventually.of_forall
  intro k
  refine ⟨W k, hA k, hWMeas k, hWdiff k, hWLP k, hDW k, Prod.ext ?_ rfl⟩
  exact Lp.ext ((F.jointIsometry_ae θ hθ hPhysical (v k) (U k) (hU k) (hULp k).coeFn_toLp).trans
    (hWLP k).coeFn_toLp.symm)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
