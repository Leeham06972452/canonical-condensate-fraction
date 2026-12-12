import BoseEinstein.ExchangeFillingNativeManyChartGradientSplit
import BoseEinstein.ExchangeFillingManyChartSymmetricInputGridCount
import BoseEinstein.CanonicalColdGramProductFubini
import Mathlib.Probability.Independence.Basic

/-! The labelled screen gradient read from the independent bosonic input law. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

open private inputShiftAt_comp_perm from BoseEinstein.ExchangeFillingNativeManyChartSymmetricInput
open private measurePreserving_inputLabelReindex from BoseEinstein.ExchangeFillingNativeManyChartGibbsCore

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
variable {N : ℕ}
local notation "X" => ExchangeFillingManyChartInputPoint C L M
local notation "Coord" => Fin 3 → ℝ

omit [Fintype C] in
private theorem manyChartScreenAngle_perm (ζ : C → Coord → ℝ) (r : ℝ) (b : Bool)
    (p : Equiv.Perm (Fin N)) (a : Fin N) (x : Fin N → X) :
    F.manyChartScreenAngle ζ r b a (x ∘ p) = F.manyChartScreenAngle ζ r b (p a) x := by
  have hp (i : Fin N) : i = a ↔ p i = p a := p.injective.eq_iff.symm
  rcases hx : x (p a) with y | ⟨c, y⟩
  · simp [manyChartScreenAngle, hx]
  · simp only [manyChartScreenAngle, Function.comp_apply, hx, exchangeScreenAngle, hp]
    let A (i : Fin N) : ℝ := 1 - (if i = p a then 0 else F.manyChartPairScreen ζ r b c y (x i)) ^ 2
    exact congrArg (fun v : ℝ ↦ Real.pi / 2 * (1 - v)) (Equiv.prod_comp p A)

omit [Fintype C] in
theorem manyChartScreenGradient_perm (ζ : C → Coord → ℝ) (r : ℝ) (b : Bool)
    (p : Equiv.Perm (Fin N)) (x : Fin N → X) :
    manyChartScreenGradient (F.manyChartScreenAngle ζ r b) (x ∘ p) =
      manyChartScreenGradient (F.manyChartScreenAngle ζ r b) x := by
  let θ := F.manyChartScreenAngle (I := Fin N) ζ r b
  have hDer (a i : Fin N) (j : Fin 3) :
      inputDirectionalDerivative i j (θ a) (x ∘ p) = inputDirectionalDerivative (p i) j (θ (p a)) x := by
    unfold inputDirectionalDerivative
    congr 1
    funext t
    rw [← show inputShiftAt (p i) j t x ∘ p = inputShiftAt i j t (x ∘ p) by rw [inputShiftAt_comp_perm, p.symm_apply_apply]]
    exact F.manyChartScreenAngle_perm ζ r b p a _
  change (∑ q : Fin N × Fin 3, ∑ a : Fin N, inputDirectionalDerivative q.1 q.2 (θ a) (x ∘ p) ^ 2) =
    ∑ q : Fin N × Fin 3, ∑ a : Fin N, inputDirectionalDerivative q.1 q.2 (θ a) x ^ 2
  simp only [hDer]
  calc
    _ = ∑ q : Fin N × Fin 3, ∑ a : Fin N, inputDirectionalDerivative (p q.1) q.2 (θ a) x ^ 2 := by
      exact Finset.sum_congr rfl (fun q _ ↦ Equiv.sum_comp p
        (fun a ↦ inputDirectionalDerivative (p q.1) q.2 (θ a) x ^ 2))
    _ = _ := Equiv.sum_comp (p.prodCongr (Equiv.refl (Fin 3)))
      (fun q ↦ ∑ a : Fin N, inputDirectionalDerivative q.1 q.2 (θ a) x ^ 2)

omit [Fintype C] [DecidableEq C] in
private theorem manyChartScreenGradient_nonneg (θ : Fin N → (Fin N → X) → ℝ) (x : Fin N → X) :
    0 ≤ manyChartScreenGradient θ x :=
  Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))

variable [MeasurableSpace C] [MeasurableSingletonClass C]

omit [Fintype C] [DecidableEq C] [MeasurableSingletonClass C] in
private theorem measurable_manyChartScreenGradient (θ : Fin N → (Fin N → X) → ℝ)
    (hMeas : ∀ a, Measurable (θ a)) (hDer : ∀ a i j, InputDirectionallyDifferentiable i j (θ a)) :
    Measurable (manyChartScreenGradient θ) :=
  Finset.measurable_fun_sum _ (fun q _ ↦ Finset.measurable_fun_sum _ (fun a _ ↦
    (measurable_inputDirectionalDerivative q.1 q.2 (hMeas a) (hDer a q.1 q.2)).pow_const 2))

variable (L M) (k : Option C → ℕ)
local notation "Labels" => Σ s, Fin (k s)
local notation "Conf" => InputSpeciesConfigurations L M k
local notation "B" => inputSpeciesBox L M k
local notation "μ" => Measure.pi (fun _ : Fin N ↦ inputVolume C L M)
local notation "η" => Measure.pi (fun _ : Labels ↦ inputVolume C L M)
local notation "ν" => inputSpeciesConfigurationVolume L M k

set_option backward.isDefEq.respectTransparency false in
/-- Bounded nonnegative symmetric tests on the actual bosonic product wave evaluate
against the original independent factors in the prescribed global label order. -/
theorem lintegral_symmetricProductJetAt_weightedPosition_embed (E : Labels ≃ Fin N) (u : ∀ s, Jet (B s))
    (hu : ∀ s, IsBosonic (B s) (u s).1) (g : (Fin N → X) → ℝ) (hg : Measurable g)
    (hg₀ : ∀ x, 0 ≤ g x) (D : ℝ) (hgD : ∀ x, g x ≤ D)
    (hSym : ∀ (p : Equiv.Perm (Fin N)) x, g (x ∘ p) = g x) :
    (∫⁻ x, ENNReal.ofReal (g x) * ENNReal.ofReal (‖(symmetricProductJetAt L M k E u).1 x‖ ^ 2) ∂μ) =
       ∫⁻ z, ENNReal.ofReal (g (embedInputSpeciesAt L M k E z)) * ∏ s, ENNReal.ofReal (‖(u s).1 (z s)‖ ^ 2) ∂ν := by
  classical
  let W := (symmetricProductJetAt L M k E u).1
  let V := (orderedProductJetAt L M k E u).1
  let U (z : Conf) := ∏ s, (u s).1 (z s)
  let G (x : Labels → X) := g (x ∘ E.symm)
  let S := extendInputSpecies L M k U
  have hB : MemLp (fun x ↦ (g x : ℂ)) ∞ μ := MemLp.of_bound
    (Complex.continuous_ofReal.measurable.comp hg).aestronglyMeasurable D
    (Eventually.of_forall fun x ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (hg₀ x)]; exact hgD x)
  have hU : Measurable U := Finset.measurable_prod _ (fun s _ ↦
    (Lp.stronglyMeasurable (u s).1).measurable.comp (measurable_pi_apply s))
  have hG : Measurable G := hg.comp (Measurable.of_eval (fun a ↦ measurable_pi_apply (E.symm a)))
  have hS : Measurable S := (hU.comp (measurePreserving_projectInputSpecies L M k).measurable).indicator
    (measurableSet_inputSpeciesBranch L M k)
  have hW := integrable_weighted_norm_sq g hg hg₀ hgD W
  have hV := integrable_weighted_norm_sq g hg hg₀ hgD V
  have hE := measurePreserving_inputLabelReindex L M k E
  have hBranch := measurePreserving_embedInputSpecies L M k
  have hVRep := orderedProductJetAt_ae_inputRep L M k E u
  have hSame : (∫ x, g x * ‖W x‖ ^ 2 ∂μ) = ∫ x, g x * ‖V x‖ ^ 2 ∂μ := by
    refine (integral_symmetricProductJetAt_weightedPosition_eq L M k E u hu g hB hSym).trans ?_
    exact integral_congr_ae (hVRep.mono (fun x hx ↦ congrArg (fun v : ℂ ↦ g x * ‖v‖ ^ 2) hx.symm))
  let J (x : Labels → X) := ENNReal.ofReal (G x) * ENNReal.ofReal (‖S x‖ ^ 2)
  have hJ : Measurable J := (ENNReal.measurable_ofReal.comp hG).mul
    (ENNReal.measurable_ofReal.comp (hS.norm.pow_const 2))
  change (∫⁻ x, ENNReal.ofReal (g x) * ENNReal.ofReal (‖W x‖ ^ 2) ∂μ) = _
  calc
    _ = ENNReal.ofReal (∫ x, g x * ‖W x‖ ^ 2 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hW (Eventually.of_forall (fun x ↦ mul_nonneg (hg₀ x) (sq_nonneg _)))]
      simp only [ENNReal.ofReal_mul (hg₀ _)]
    _ = ENNReal.ofReal (∫ x, g x * ‖V x‖ ^ 2 ∂μ) := congrArg ENNReal.ofReal hSame
    _ = ∫⁻ x, J (x ∘ E) ∂μ := by
      rw [ofReal_integral_eq_lintegral_ofReal hV (Eventually.of_forall (fun x ↦ mul_nonneg (hg₀ x) (sq_nonneg _)))]
      apply lintegral_congr_ae
      filter_upwards [hVRep] with x hx
      have hComp : (x ∘ E) ∘ E.symm = x := by funext i; simp
      rw [ENNReal.ofReal_mul (hg₀ x), hx]
      simp only [J, G, hComp, S, U, orderedProductInputRep]
    _ = ∫⁻ x, J x ∂η := (lintegral_map hJ hE.measurable).symm.trans
      (congrArg (fun δ : Measure (Labels → X) ↦ ∫⁻ x, J x ∂δ) hE.map_eq)
    _ = ∫⁻ x, ENNReal.ofReal (G x) * ENNReal.ofReal (‖U (projectInputSpecies L M k x)‖ ^ 2)
        ∂(Measure.restrict η (inputSpeciesBranch L M k)) := by
      rw [← lintegral_indicator (measurableSet_inputSpeciesBranch L M k)]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ inputSpeciesBranch L M k <;> simp [J, S, extendInputSpecies, hx]
    _ = ∫⁻ z, ENNReal.ofReal (g (embedInputSpeciesAt L M k E z)) *
        ∏ s, ENNReal.ofReal (‖(u s).1 (z s)‖ ^ 2) ∂ν := by
      have hI : Measurable (fun x : Labels → X ↦
          ENNReal.ofReal (G x) * ENNReal.ofReal (‖U (projectInputSpecies L M k x)‖ ^ 2)) :=
        (ENNReal.measurable_ofReal.comp hG).mul
          (ENNReal.measurable_ofReal.comp ((hU.comp (measurePreserving_projectInputSpecies L M k).measurable).norm.pow_const 2))
      rw [← hBranch.map_eq, lintegral_map hI hBranch.measurable]
      apply lintegral_congr
      intro z
      have hp : projectInputSpecies L M k (embedInputSpecies L M k z) = z := by
        funext s i
        exact readSpecies_insertSpecies L M s (z s i)
      rw [hp]
      change ENNReal.ofReal (g (embedInputSpeciesAt L M k E z)) * ENNReal.ofReal (‖U z‖ ^ 2) = _
      have hNorm : ‖U z‖ ^ 2 = ∏ s, ‖(u s).1 (z s)‖ ^ 2 := by
        dsimp only [U]
        rw [norm_prod, Finset.prod_pow]
      rw [hNorm]
      rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ sq_nonneg _)]

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- The actual position density of one input kinetic jet. -/
def inputJetPositionLaw (s : Option C) (u : Jet (B s)) : Measure (Configuration (B s)) :=
  (volume : Measure (Configuration (B s))).withDensity (fun x ↦ ENNReal.ofReal (‖u.1 x‖ ^ 2))

set_option backward.isDefEq.respectTransparency false in
omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem isProbabilityMeasure_inputJetPositionLaw (s : Option C) (u : Jet (B s)) (hu : ‖u.1‖ = 1) :
    IsProbabilityMeasure (inputJetPositionLaw L M k s u) := by
  refine ⟨?_⟩
  rw [inputJetPositionLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((Lp.memLp u.1).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
      (Eventually.of_forall (fun _ ↦ sq_nonneg _)), integral_lp_norm_sq, hu]
  norm_num

omit [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem measurePreserving_physicalChart_eval (P : ∀ s : Option C, Measure (Configuration (B s)))
    [∀ s, IsProbabilityMeasure (P s)] (c : C) :
    MeasurePreserving (fun z : Conf ↦ (z none, z (some c))) (Measure.pi P) ((P none).prod (P (some c))) := by
  classical
  let X' (s : Option C) := Configuration (B s)
  have hIndependent : ProbabilityTheory.iIndepFun (fun (s : Option C) (z : ∀ s, X' s) ↦ z s) (Measure.pi P) :=
    ProbabilityTheory.iIndepFun_pi («X» := fun s ↦ (id : X' s → X' s)) («μ» := P) (fun _ ↦ aemeasurable_id)
  have h := hIndependent.indepFun (i := none) (j := some c) (by simp)
  refine ⟨(measurable_pi_apply none).prodMk (measurable_pi_apply (some c)), ?_⟩
  have hProd := h.map_prod_eq_prod_map_map (measurable_pi_apply none).aemeasurable
    (measurable_pi_apply (some c)).aemeasurable
  rw [← (measurePreserving_eval P none).map_eq, ← (measurePreserving_eval P (some c)).map_eq]
  exact hProd

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Any measurable majorants for the single-chart screen gradients control the
actual symmetric product's kinetic screening charge by their two-factor means. -/
theorem lintegral_manyChartScreenGradient_le_chartMajorants (E : Labels ≃ Fin N) (u : ∀ s, Jet (B s))
    (hu : ∀ s, IsBosonic (B s) (u s).1) (hNorm : ∀ s, ‖(u s).1‖ = 1)
    (ζ : C → Coord → ℝ) (r : ℝ) (b : Bool)
    (hMeas : ∀ a : Fin N, Measurable (F.manyChartScreenAngle ζ r b a))
    (hDer : ∀ (a i : Fin N) j, InputDirectionallyDifferentiable i j (F.manyChartScreenAngle ζ r b a))
    (D : ℝ) (hBound : ∀ x : Fin N → X, manyChartScreenGradient (F.manyChartScreenAngle ζ r b) x ≤ D)
    (G : ∀ c, Configuration (B none) × Configuration (B (some c)) → ℝ≥0∞) (hG : ∀ c, Measurable (G c))
    (hMajorant : ∀ (c : C) (z : Conf), ENNReal.ofReal (if b then
      exchangeFillingNativeFullScreenGradient (F.physicalOrigin c) (F.auxiliaryOrigin c) r (ζ c)
        ⟨k none, z none⟩ ⟨k (some c), z (some c)⟩ else
      exchangeFillingNativeCrossScreenGradient (F.physicalOrigin c) (F.auxiliaryOrigin c) r (ζ c)
        ⟨k none, z none⟩ ⟨k (some c), z (some c)⟩) ≤ G c (z none, z (some c))) :
    (∫⁻ x, ENNReal.ofReal (manyChartScreenGradient (F.manyChartScreenAngle ζ r b) x) *
        ENNReal.ofReal (‖(symmetricProductJetAt L M k E u).1 x‖ ^ 2) ∂μ) ≤
      ∑ c, ∫⁻ y, G c y ∂((inputJetPositionLaw L M k none (u none)).prod
        (inputJetPositionLaw L M k (some c) (u (some c)))) := by
  classical
  let g := manyChartScreenGradient (F.manyChartScreenAngle (I := Fin N) ζ r b)
  let P (s : Option C) := inputJetPositionLaw L M k s (u s)
  let (s : Option C) : IsProbabilityMeasure (P s) := isProbabilityMeasure_inputJetPositionLaw L M k s (u s) (hNorm s)
  let w (s : Option C) (x : Configuration (B s)) := ENNReal.ofReal (‖(u s).1 x‖ ^ 2)
  let V (s : Option C) : Measure (Configuration (B s)) := volume
  have hw (s : Option C) : Measurable (w s) := ENNReal.measurable_ofReal.comp
    ((Lp.stronglyMeasurable (u s).1).measurable.norm.pow_const 2)
  let (s : Option C) : SigmaFinite ((V s).withDensity (w s)) := inferInstanceAs (SigmaFinite (P s))
  have hLaw : Measure.withDensity (Measure.pi V) (fun z ↦ ∏ s, w s (z s)) = Measure.pi P :=
    MarkedSegment.withDensity_depPi_prod V w hw
  have hNonneg (c : C) (z : Conf) : 0 ≤ (if b then
      exchangeFillingNativeFullScreenGradient (F.physicalOrigin c) (F.auxiliaryOrigin c) r (ζ c)
        ⟨k none, z none⟩ ⟨k (some c), z (some c)⟩ else
      exchangeFillingNativeCrossScreenGradient (F.physicalOrigin c) (F.auxiliaryOrigin c) r (ζ c)
        ⟨k none, z none⟩ ⟨k (some c), z (some c)⟩) := by
    cases b <;> simp [exchangeFillingNativeFullScreenGradient, exchangeFillingNativeCrossScreenGradient] <;> positivity
  rw [lintegral_symmetricProductJetAt_weightedPosition_embed L M k E u hu g
    (measurable_manyChartScreenGradient _ hMeas hDer) (manyChartScreenGradient_nonneg _) D hBound
    (F.manyChartScreenGradient_perm ζ r b)]
  calc
    _ ≤ ∫⁻ z, (∑ c, G c (z none, z (some c))) * (∏ s, w s (z s)) ∂ν := by
      apply lintegral_mono
      intro z
      apply mul_le_mul_of_nonneg_right _ zero_le
      rw [show g (embedInputSpeciesAt L M k E z) = _ from F.manyChartScreenGradient_embedInputSpeciesAt k E ζ r b z,
        ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ hNonneg c z)]
      exact Finset.sum_le_sum (fun c _ ↦ hMajorant c z)
    _ = ∫⁻ z, (∑ c, G c (z none, z (some c))) ∂(Measure.pi P) := by
      let H (z : ∀ s : Option C, Configuration (B s)) := ∑ c, G c (z none, z (some c))
      have hh : Measurable H := Finset.measurable_fun_sum _
        (fun c _ ↦ (hG c).comp ((measurable_pi_apply none).prodMk (measurable_pi_apply (some c))))
      have hDensity : Measurable (fun z : ∀ s : Option C, Configuration (B s) ↦ ∏ s, w s (z s)) :=
        Finset.measurable_prod _ (fun s _ ↦ (hw s).comp (measurable_pi_apply s))
      change (∫⁻ z, H z * (∏ s, w s (z s)) ∂(Measure.pi V)) = ∫⁻ z, H z ∂(Measure.pi P)
      rw [← hLaw, lintegral_withDensity_eq_lintegral_mul (Measure.pi V) hDensity hh]
      exact lintegral_congr (fun z ↦ mul_comm _ _)
    _ = ∑ c, ∫⁻ y, G c y ∂((P none).prod (P (some c))) := by
      have hEach (c : C) : Measurable (fun z : ∀ s : Option C, Configuration (B s) ↦ G c (z none, z (some c))) :=
        (hG c).comp ((measurable_pi_apply none).prodMk (measurable_pi_apply (some c)))
      rw [lintegral_finsetSum _ (fun c _ ↦ hEach c)]
      exact Finset.sum_congr rfl (fun c _ ↦ (measurePreserving_physicalChart_eval L M k P c).lintegral_comp (hG c))

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
