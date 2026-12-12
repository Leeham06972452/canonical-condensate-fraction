import BoseEinstein.CanonicalExchangeCollisionBudget
import BoseEinstein.TrialUpperMarkedPairs

/-! The ideal auxiliary Gibbs state has the first and second position
intensity bounds used by the exchange screen. -/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal Topology

open private lintegral_intensity_product_le lintegral_le_of_eventually_setwise_bound
  massiveIdealBoxDensity_eq_coherentVariance
  from BoseEinstein.TrialUpperMarkedPairs
open private tendsto_weylTruncatedPosition_apply from BoseEinstein.ScatteringTrialFullGaussianPosition
open private scatteringFiniteMassiveModeWeight_mem_Ioo from BoseEinstein.ScatteringTrialFiniteThermalPosition

noncomputable section

private def localExchangeSingleLabel (n : ℕ) : Fin n ≃ (Fin 1 ↪ Fin n) where
  toFun i := ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  invFun e := e 0
  left_inv _ := rfl
  right_inv e := by
    ext j
    have h : j = 0 := Subsingleton.elim _ _
    subst j
    rfl

private theorem localExchangePositionCount_eq_factorial {X : Type*} [MeasurableSpace X]
    (S : Set X) (z : CoherentPositionConfiguration X) :
    localExchangePositionCount S z =
      coherentPositionFactorialObservable 1
        (fun x ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x 0)) z := by
  unfold localExchangePositionCount coherentPositionFactorialObservable
  exact Equiv.sum_comp (localExchangeSingleLabel z.1) (fun e : Fin 1 ↪ Fin z.1 ↦
    S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z.2 (e 0)))

/-- The unshifted massive auxiliary Gibbs position law has local first
intensity bounded by its thermal density and ordered second intensity
bounded by twice the squared thermal density. The bounds apply to all
measurable nonnegative second factorial tests. -/
theorem weylDisplacedThermalPosition_ideal_exchange_intensity (L : SideLength)
    {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    let Q := weylDisplacedThermalPosition L hβ hm 0
    let b := massiveIdealBoxDensity L β m
    (∀ S : Set (Torus L), MeasurableSet S →
      (∫⁻ z, localExchangePositionCount S z ∂Q) ≤ ENNReal.ofReal b * volume S) ∧
    (∀ F : (Fin 2 → Torus L) → ℝ≥0∞, Measurable F →
      (∫⁻ z, coherentPositionFactorialObservable 2 F z ∂Q) ≤
        ENNReal.ofReal (2 * b ^ 2) * (∫⁻ x, F x ∂Measure.pi (fun _ ↦ volume))) := by
  intro Q b
  let q (k : Mode) := massiveIdealModeWeight L β m k
  let V : Measure (Torus L) := volume
  have hq₀ (k : Mode) : 0 < q k := (scatteringFiniteMassiveModeWeight_mem_Ioo L hβ hm k).1
  have hq₁ (k : Mode) : q k < 1 := (scatteringFiniteMassiveModeWeight_mem_Ioo L hβ hm k).2
  have hVar (k : Mode) : 0 < q k / (1 - q k) := div_pos (hq₀ k) (sub_pos.2 (hq₁ k))
  have hApprox {G : CoherentPositionConfiguration (Torus L) → ℝ≥0∞} {C : ℝ≥0∞}
      (hG : ∀ A : Finset Mode, (0 : Mode) ∈ A →
        (∫⁻ z, G z ∂weylDisplacedThermalTruncatedPosition L hβ hm 0 A) ≤ C) :
      (∫⁻ z, G z ∂Q) ≤ C := by
    refine lintegral_le_of_eventually_setwise_bound (l := atTop)
      (fun _ hs ↦ tendsto_weylTruncatedPosition_apply L hβ hm 0 hs) ?_
    filter_upwards [eventually_ge_atTop ({0} : Finset Mode)] with A hA
    exact hG A (hA (Finset.mem_singleton_self 0))
  have hFinite (A : Finset Mode) (hA : (0 : Mode) ∈ A) :
      let Q' := weylDisplacedThermalTruncatedPosition L hβ hm 0 A
      (∀ S : Set (Torus L), MeasurableSet S →
        (∫⁻ z, localExchangePositionCount S z ∂Q') ≤ ENNReal.ofReal b * V S) ∧
      (∀ F : (Fin 2 → Torus L) → ℝ≥0∞, Measurable F →
        (∫⁻ z, coherentPositionFactorialObservable 2 F z ∂Q') ≤
          ENNReal.ofReal (2 * b ^ 2) * (∫⁻ x, F x ∂Measure.pi (fun _ ↦ V))) := by
    intro Q'
    let bA := (∑ k : A, q k.val / (1 - q k.val)) / L.val ^ 3
    let ρ := scatteringFiniteModeCoherentLaw (fun k : A ↦ q k.val)
    let φ (z : A → ℂ) (x : Torus L) := scatteringFiniteModeAmplitude L A z x
    have hbA : 0 < bA := by
      apply div_pos _ (pow_pos L.property 3)
      have : Nonempty A := ⟨⟨0, hA⟩⟩
      exact Finset.sum_pos (fun k _ ↦ hVar k.val) Finset.univ_nonempty
    have hbb : bA ≤ b := by
      change bA ≤ massiveIdealBoxDensity L β m
      rw [massiveIdealBoxDensity_eq_coherentVariance L hβ hm]
      apply div_le_div_of_nonneg_right _ (pow_nonneg L.property.le 3)
      let f (k : Mode) := q k / (1 - q k)
      calc
        (∑ k : A, f k.val) = ∑ k ∈ A, f k := Finset.sum_coe_sort A f
        _ ≤ ∑' k, f k :=
          (summable_massiveIdealCoherentVariance L hβ hm).sum_le_tsum A (fun k _ ↦ (hVar k).le)
    have hφC : Continuous (fun p : (A → ℂ) × Torus L ↦ φ p.1 p.2) :=
      continuous_scatteringFiniteModeAmplitude L A
    have hφ₂ (z : A → ℂ) : Integrable (fun x ↦ ‖φ z x‖ ^ 2) V :=
      ((hφC.comp (continuous_const.prodMk continuous_id : Continuous (fun x : Torus L ↦ (z, x)))).norm.pow 2
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hQ' : Q' = coherentPositionMixture ρ V φ := by
      rw [coherentPositionMixture_eq ρ V hφC.measurable hφ₂]
      simpa only [Q', q, φ, ρ, Real.sqrt_zero, Complex.ofReal_zero, zero_add] using
        weylDisplacedThermalTruncatedPosition_eq_cox L A hA hβ hm (D := 0) le_rfl
    have hEval (x : Torus L) : Measurable (fun z ↦ φ z x) :=
      hφC.measurable.comp (measurable_id.prodMk measurable_const)
    have hMap (x : Torus L) : ρ.map (fun z ↦ φ z x) = circularGaussian bA.toNNReal :=
      map_scatteringFiniteModeAmplitude L A _ (fun k ↦ (hq₀ k.val).le) (fun k ↦ hq₁ k.val) x
    have hMom₂ (x : Torus L) : (∫⁻ z, ENNReal.ofReal (‖φ z x‖ ^ 2) ∂ρ) = ENNReal.ofReal bA := by
      have hS := integral_circularGaussian_shift_sq bA.toNNReal 0
      simp only [zero_add, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        zero_add, Real.coe_toNNReal _ hbA.le] at hS
      have hInt := Integrable.of_integral_ne_zero (hS.trans_ne hbA.ne')
      rw [← lintegral_map (by fun_prop : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 2)))
        (hEval x), hMap, ← ofReal_integral_eq_lintegral_ofReal hInt, hS]
      exact Eventually.of_forall fun _ ↦ sq_nonneg _
    have hMom₄ (x : Torus L) : (∫⁻ z, ENNReal.ofReal (‖φ z x‖ ^ 4) ∂ρ) ≤
        ENNReal.ofReal (2 * b ^ 2) := by
      have hS := circularGaussian_shift_fourth bA.toNNReal 0
      simp only [zero_add, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        zero_pow (by decide : (4 : ℕ) ≠ 0), mul_zero, add_zero, Real.coe_toNNReal _ hbA.le] at hS
      rw [← lintegral_map (by fun_prop : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 4)))
        (hEval x), hMap, ← ofReal_integral_eq_lintegral_ofReal hS.1, hS.2]
      · gcongr
      · exact Eventually.of_forall fun _ ↦ by positivity
    refine ⟨?_, ?_⟩
    · intro S hS
      let G (x : Torus L) := S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x
      let e := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ Torus L)
      have hE := measurePreserving_piUnique (fun _ : Fin 1 ↦ V)
      simp_rw [localExchangePositionCount_eq_factorial]
      have hG : Measurable (fun x : Fin 1 → Torus L ↦ G (x 0)) :=
        (measurable_const.indicator hS).comp (measurable_pi_apply 0)
      rw [hQ', coherentPositionMixture_factorial_density ρ V hφC.measurable hφ₂ 1 hG]
      simp_rw [Fin.prod_univ_one, hMom₂]
      change (∫⁻ x, ENNReal.ofReal bA * G (e x) ∂Measure.pi (fun _ ↦ V)) ≤ _
      rw [← hE.lintegral_map_equiv (fun y ↦ ENNReal.ofReal bA * G y) e,
        lintegral_const_mul _ (measurable_const.indicator hS),
        lintegral_indicator hS, lintegral_const, one_mul, Measure.restrict_apply_univ]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hbb) bot_le
    · intro F hF
      rw [hQ', coherentPositionMixture_factorial_density ρ V hφC.measurable hφ₂ 2 hF]
      rw [← lintegral_const_mul _ hF]
      apply lintegral_mono
      intro x
      change (∫⁻ a, ∏ i : Fin 2, ENNReal.ofReal (‖φ a (x i)‖ ^ 2) ∂ρ) * F x ≤ _
      simp only [Fin.prod_univ_two]
      exact mul_le_mul_of_nonneg_right (lintegral_intensity_product_le ρ (x 0) (x 1) hEval hMom₄) bot_le
  exact ⟨fun S hS ↦ hApprox fun A hA ↦ (hFinite A hA).1 S hS,
    fun F hF ↦ hApprox fun A hA ↦ (hFinite A hA).2 F hF⟩


/-- The ideal auxiliary-state screen has an explicit collision cost, with
no assumption on the physical configuration law beyond normalization. -/
theorem lintegral_localExchangeIdealScreenCollision_le
    {X : Type*} [MeasurableSpace X] [Nonempty X]
    (L : SideLength)
    (P : Measure (CoherentPositionConfiguration X)) [IsProbabilityMeasure P]
    {β m : ℝ} (hβ : 0 < β) (hm : 0 < m)
    {W : Set X} {V : Set (Torus L)} (hW : MeasurableSet W) (hV : MeasurableSet V)
    {center : X → Torus L} (hcenter : Measurable center)
    {r : ℝ} (hr : 0 ≤ r) :
    let Q := weylDisplacedThermalPosition L hβ hm 0
    let b := massiveIdealBoxDensity L β m
    (∫⁻ p, (localExchangeCrossCollision (localExchangeCollisionRegion L W center r) p +
        localExchangeAuxCollision (localExchangeCollisionRegion L V id r) p.2) ∂P.prod Q) ≤
      ENNReal.ofReal (4 * Real.pi * r ^ 3) *
        (ENNReal.ofReal b * (∫⁻ z, localExchangePositionCount W z ∂P) +
          ENNReal.ofReal (2 * b ^ 2) * volume V) := by
  exact lintegral_localExchangeScreenCollision_le L P _ hW hV hcenter hr
    (weylDisplacedThermalPosition_ideal_exchange_intensity L hβ hm).1
    (weylDisplacedThermalPosition_ideal_exchange_intensity L hβ hm).2
end
end BoseEinstein


