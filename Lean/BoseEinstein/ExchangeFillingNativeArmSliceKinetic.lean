import BoseEinstein.ExchangeFillingNativeArmKinetic

/-! Integrated smooth-slice kinetic energy from the actual native arm derivatives. -/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

open private hasDerivAt_update_configurationCoordinate from BoseEinstein.ExchangeFillingNativeProductDerivative

section Slice

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]

/-- A jointly square-integrable derivative field gives an integrable
slice kinetic form. Its exact integral is the sum of the squared norms
of the same joint derivatives. -/
theorem exchangeFillingSmoothSliceKinetic_integral (b : Box) {v : Interaction}
    (g : Y → SmoothTest b v) (D : Direction b → Lp ℂ 2 ((volume : Measure (Configuration b)).prod ν))
    (hD : ∀ d : Direction b, D d =ᵐ[(volume : Measure (Configuration b)).prod ν]
      fun z ↦ coordinateDerivative b (g z.2).toFun d z.1) :
    Integrable (fun y ↦ ∑ d, ‖(g y).jet.2 d‖ ^ 2) ν ∧
      (∫ y, ∑ d, ‖(g y).jet.2 d‖ ^ 2 ∂ν) = ∑ d, ‖D d‖ ^ 2 := by
  let μ := (volume : Measure (Configuration b))
  let G (d : Direction b) (y : Y) := ∫ X, ‖D d (X, y)‖ ^ 2 ∂μ
  have hInt (d : Direction b) : Integrable (fun z : Configuration b × Y ↦ ‖D d z‖ ^ 2) (μ.prod ν) :=
    (Lp.memLp (D d)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hGInt (d : Direction b) : Integrable (G d) ν := (hInt d).integral_prod_right
  have hEq (d : Direction b) : G d =ᵐ[ν] fun y ↦ ‖(g y).jet.2 d‖ ^ 2 := by
    have hSlice := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hD d))
    filter_upwards [hSlice] with y hy
    change G d y = ‖((g y).partial_memLp d).toLp (coordinateDerivative b (g y).toFun d)‖ ^ 2
    rw [norm_toLp_complex_sq]
    exact integral_congr_ae (hy.mono fun x hx ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hx)
  have hAll : (fun y ↦ ∑ d, G d y) =ᵐ[ν] fun y ↦ ∑ d, ‖(g y).jet.2 d‖ ^ 2 := by
    filter_upwards [ae_all_iff.2 hEq] with y hy
    exact Finset.sum_congr rfl fun d _ ↦ hy d
  refine ⟨(integrable_finsetSum Finset.univ (fun d _ ↦ hGInt d)).congr hAll, ?_⟩
  calc
    _ = ∫ y, ∑ d, G d y ∂ν := integral_congr_ae hAll.symm
    _ = ∑ d, ∫ y, G d y ∂ν := integral_finsetSum Finset.univ (fun d _ ↦ hGInt d)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      have hNorm := norm_toLp_complex_sq (Lp.memLp (D d))
      rw [Lp.toLp_coeFn] at hNorm
      exact ((integral_prod_symm _ (hInt d)).symm.trans hNorm.symm)

end Slice

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (L M : SideLength)

local notation "Point" => ExchangeFillingChartPoint L M M
local notation "Tori" => exchangeFillingOutputTorus L M
local notation "SpeciesVolume" => exchangeFillingOutputSpeciesVolume L M
local notation "Occupations" => ExchangeOccupations (Option Bool) (Fintype.card ι)

set_option maxHeartbeats 1700000 in
/-- The retained arm's smooth slice kinetic energy is integrable and
equals the retained share of the true normalized occupation derivative
energy. The slice tests may come from the bounded or Dirichlet form core. -/
theorem exchangeFillingNativeRetainedArmSmoothSlice_kinetic
    (o : Torus L) (p : Torus M) {V : (ι → Point) → ℂ} (hV : ExchangeFillingChartSmooth o p p V)
    (k : Occupations) {v : Interaction}
    (g : ExchangeSectorSpectators (X := Tori) k.val (some true) → SmoothTest ⟨k.val (some true), M⟩ v)
    (hG : ∀ X y, (g y).toFun X = exchangeFillingNativeReblockedArmValue L M V k (some true) (X, y)) :
    let ν := exchangeSectorSpectatorMeasure SpeciesVolume k.val (some true)
    let D := fun q : ι × Fin 3 ↦ (memLp_exchangeFillingDirectionalDerivative o p hV q.1 q.2).toLp
      (exchangeFillingDirectionalDerivative q.1 q.2 V)
    Integrable (fun y ↦ ∑ d, ‖(g y).jet.2 d‖ ^ 2) ν ∧
      (∫ y, ∑ d, ‖(g y).jet.2 d‖ ^ 2 ∂ν) =
        ∑ q : Direction ⟨k.val (some true), M⟩,
          ‖exchangeFillingNativeReblockedDerivative L M D k (⟨some true, q.1⟩, q.2)‖ ^ 2 := by
  intro ν D
  let B : Box := ⟨k.val (some true), M⟩
  let G (q : Direction B) := exchangeSectorArmWave SpeciesVolume k.val (some true)
    (exchangeFillingNativeReblockedDerivative L M D k (⟨some true, q.1⟩, q.2))
  have hRep (q : Direction B) : G q =ᵐ[(volume : Measure (Configuration B)).prod ν]
      fun z ↦ coordinateDerivative B (g z.2).toFun q z.1 := by
    have h := exchangeFillingNativeReblockedArmDerivative_ae L M o p hV k (some true) q.1 q.2
    filter_upwards [h] with z hz
    rw [hz]
    have hCurve : (fun t ↦ exchangeFillingNativeReblockedArmValue L M V k (some true)
        (Function.update z.1 q.1 (z.1 q.1 + exchangeTorusShift M q.2 t), z.2)) =
      fun t ↦ (g z.2).toFun (Function.update z.1 q.1 (z.1 q.1 + exchangeTorusShift M q.2 t)) :=
        funext fun t ↦ (hG _ _).symm
    change deriv (fun t ↦ exchangeFillingNativeReblockedArmValue L M V k (some true)
      (Function.update z.1 q.1 (z.1 q.1 + exchangeTorusShift M q.2 t), z.2)) 0 = _
    rw [hCurve, (hasDerivAt_update_configurationCoordinate B (g z.2) z.1 q.1 q.2).deriv]
  obtain ⟨hInt, hEq⟩ := exchangeFillingSmoothSliceKinetic_integral B g G hRep
  refine ⟨hInt, hEq.trans ?_⟩
  exact Finset.sum_congr rfl fun q _ ↦ congrArg (· ^ (2 : ℕ)) ((exchangeSectorArmWave SpeciesVolume k.val (some true)).norm_map _)

end
end BoseEinstein
