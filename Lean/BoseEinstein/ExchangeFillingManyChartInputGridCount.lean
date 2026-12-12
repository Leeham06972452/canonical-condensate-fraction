import BoseEinstein.ExchangeFillingNativeManyChartInputBranch
import BoseEinstein.ExchangeFillingNativeManyChartPhysicalGrid

/-! The original physical count on the independent native Gibbs factors. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set GoodSiteRouting
open scoped Classical ENNReal BigOperators

open private sum_indicator_eq_card_localCellLabels from BoseEinstein.ExchangeFillingNativeManyChartPlateauCount

noncomputable section

variable {C : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable (L M : SideLength) (k : Option C → ℕ)

local notation "X" => ExchangeFillingManyChartInputPoint C L M
local notation "Labels" => Σ s, Fin (k s)
local notation "Config" => InputSpeciesConfigurations L M k
local notation "ν" => inputSpeciesConfigurationVolume L M k
local notation "μ" => Measure.pi (fun _ : Labels ↦ inputVolume C L M)
local notation "B" => inputSpeciesBox L M k

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem localMultipleCount_embedInputSpecies (Q : Set (Torus L)) (x : Config) :
    localMultipleCount (inputPhysicalRegion Q) (embedInputSpecies L M k x) = localMultipleCount Q (x none) := by
  have hCard : (localCellLabels (inputPhysicalRegion Q) (embedInputSpecies L M k x)).card =
      (localCellLabels Q (x none)).card := by
    rw [← sum_indicator_eq_card_localCellLabels]
    refine Eq.trans ?_ (sum_indicator_eq_card_localCellLabels Q (x none))
    rw [Fintype.sum_sigma, Fintype.sum_option]
    have hZero : (∑ c : C, ∑ y : Fin (k (some c)),
        if embedInputSpecies L M k x ⟨some c, y⟩ ∈ inputPhysicalRegion Q then (1 : ℕ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro c _
      apply Finset.sum_eq_zero
      intro y _
      exact ite_eq_right (fun h ↦ (show False from h).elim)
    rw [hZero, Nat.add_zero]
    apply Finset.sum_congr rfl
    intro j _
    change (if x none j ∈ Q then 1 else 0) = _
    rfl
  simp only [localMultipleCount, hCard]

private theorem integral_extendInputSpecies_position (U : Config → ℂ) (hU : Measurable U)
    (G : (Labels → X) → ℝ) (hG : Measurable G) :
    (∫ z, G z * ‖extendInputSpecies L M k U z‖ ^ 2 ∂μ) =
      ∫ x, G (embedInputSpecies L M k x) * ‖U x‖ ^ 2 ∂ν := by
  let e := embedInputSpecies L M k
  let p := projectInputSpecies L M k
  let A := inputSpeciesBranch L M k
  let g (z : Labels → X) := G z * ‖U (p z)‖ ^ 2
  have hg : Measurable g := hG.mul ((hU.comp (measurePreserving_projectInputSpecies L M k).measurable).norm.pow_const 2)
  have he : ∀ z, G z * ‖extendInputSpecies L M k U z‖ ^ 2 = A.indicator g z := by
    intro z
    by_cases hz : z ∈ A <;> simp [extendInputSpecies, A, p, g, hz]
  have h := measurePreserving_embedInputSpecies L M k
  calc
    _ = ∫ z, g z ∂(Measure.restrict μ A) := by simp_rw [he]; rw [integral_indicator (measurableSet_inputSpeciesBranch L M k)]
    _ = ∫ x, g (e x) ∂ν := by
      exact (congrArg (fun η' : Measure (Labels → X) ↦ ∫ z, g z ∂η') h.map_eq).symm.trans
        (integral_map h.measurable.aemeasurable hg.aestronglyMeasurable)
    _ = _ := by
      have hp (x : Config) : p (e x) = x := by
        funext s i
        exact readSpecies_insertSpecies L M s (x s i)
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [g, hp, e])

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
/-- For the actual native ordered product input, the refined physical mesh
test factors exactly into the original canonical wave and the auxiliary norms. -/
theorem integral_orderedProductInput_physicalGridCount
    {p : ℕ} (cells : Finset (Child p)) (u : ∀ s, ConfigurationL2 (B s)) :
    let U := extendInputSpecies L M k (fun x ↦ ∏ s, u s (x s))
    (∫ z, (∑ i ∈ cells, (localMultipleCount (inputPhysicalRegion (torusMeshCell L i)) z : ℝ)) * ‖U z‖ ^ 2 ∂μ) =
      (∫ x, (∑ i ∈ cells, (localMultipleCount (torusMeshCell L i) x : ℝ)) * ‖u none x‖ ^ 2) *
        ∏ c : C, ‖u (some c)‖ ^ 2 := by
  intro U
  let : LinearOrder Labels := LinearOrder.lift' (Fintype.equivFin Labels) (Equiv.injective _)
  let G (z : Labels → X) : ℝ := ∑ i ∈ cells, (localMultipleCount (inputPhysicalRegion (torusMeshCell L i)) z : ℝ)
  let D (z : Configuration (B none)) : ℝ := ∑ i ∈ cells, (localMultipleCount (torusMeshCell L i) z : ℝ)
  have hG : Measurable G := Finset.measurable_fun_sum _ fun i _ ↦ measurable_localMultipleCount_real
    (measurableSet_sum_iff.mpr ⟨measurableSet_torusMeshCell L i, MeasurableSet.empty⟩)
  have hU : Measurable (fun x : Config ↦ ∏ s, u s (x s)) :=
    Finset.measurable_prod _ fun s _ ↦ (Lp.stronglyMeasurable (u s)).measurable.comp (measurable_pi_apply s)
  change (∫ z, G z * ‖U z‖ ^ 2 ∂μ) = _
  rw [show U = extendInputSpecies L M k (fun x ↦ ∏ s, u s (x s)) from rfl,
    integral_extendInputSpecies_position L M k _ hU G hG]
  let g : ∀ s, Configuration (B s) → ℝ
    | none => fun x ↦ D x * ‖u none x‖ ^ 2
    | some c => fun x ↦ ‖u (some c) x‖ ^ 2
  have hf (x : Config) : G (embedInputSpecies L M k x) * ‖∏ s, u s (x s)‖ ^ 2 = ∏ s, g s (x s) := by
    rw [norm_prod, ← Finset.prod_pow, Fintype.prod_option (fun s ↦ ‖u s (x s)‖ ^ 2), Fintype.prod_option (fun s ↦ g s (x s))]
    have hC : G (embedInputSpecies L M k x) = D (x none) := Finset.sum_congr rfl (fun i _ ↦
      congrArg (fun n : ℕ ↦ (n : ℝ)) (localMultipleCount_embedInputSpecies L M k (torusMeshCell L i) x))
    rw [hC, ← mul_assoc]
  simp_rw [hf]
  calc
    _ = ∏ s, ∫ x : Configuration (B s), g s x := integral_fintype_prod_eq_prod g
    _ = _ := by
      rw [Fintype.prod_option]
      exact congrArg (fun y ↦ (∫ x, D x * ‖u none x‖ ^ 2) * y)
        (Finset.prod_congr rfl fun c _ ↦ integral_lp_norm_sq (u (some c)))

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
