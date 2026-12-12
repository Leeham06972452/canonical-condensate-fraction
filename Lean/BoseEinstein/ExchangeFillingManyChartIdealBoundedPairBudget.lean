import BoseEinstein.ExchangeFillingNativeManyChartPairTotal
import BoseEinstein.ExchangeFillingManyChartIdealGibbsOutput
import BoseEinstein.ExchangeFillingManyChartInputGridCount
import BoseEinstein.ExchangeFillingManyChartSymmetricInputGridCount

/-! Physical bounded pair energy in the actual upper canonical and ideal exchange. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private boundedTorusPairWeight measurable_boundedTorusPairWeight
  from BoseEinstein.ExchangeFillingNativeManyChartInteractions
open private measurable_physicalPairWeight from BoseEinstein.ExchangeFillingNativeManyChartUpperPairs
open private physicalStayPairWeight_add_plateau_le from BoseEinstein.ExchangeFillingNativeManyChartUpperSavings
open private integral_exchangeFilling_weighted_norm_sq_ofReal from BoseEinstein.ExchangeFillingNativeUpperPairEnergy
open private integral_extendInputSpecies_position from BoseEinstein.ExchangeFillingManyChartInputGridCount
open private measurePreserving_inputLabelReindex from BoseEinstein.ExchangeFillingNativeManyChartGibbsCore
open private measurable_inputPhysicalPairWeight from BoseEinstein.ExchangeFillingNativeManyChartUpperSavings
open private occupationSpeciesPair from BoseEinstein.ExchangeFillingNativeManyChartOccupationPairs

noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) {m : ℕ}

local notation "S" => Option (C × Bool)
local notation "X" => ExchangeFillingManyChartInputPoint C L M
local notation "Y" => ExchangeFillingManyChartPoint C L M
local notation "Idx" => Fin (m + 1)
local notation "ν" => Measure.pi (fun _ : Idx ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : Idx ↦ pointVolume C L M)
local notation "Occ" => ExchangeOccupations S (Fintype.card Idx)
local notation "η" => outputSpeciesVolume L M (C := C)
local notation "A" => (fun _ _ : Torus M ↦ (0 : ℝ≥0∞))

local instance boundedPairBudgetOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) :=
  Fintype.ofFinite _

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem livePairWeight_zero_other (w : Torus L → Torus L → ℝ≥0∞) (x y : Y) :
    livePairWeight w A x y = physicalPairWeight w x y := by
  rcases x with (x | ⟨c, (_ | _), x⟩) <;> rcases y with (y | ⟨e, (_ | _), y⟩) <;>
    simp [livePairWeight, physicalPairWeight]

omit [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem measurable_plateauPairWeight (P : C → Set (Torus L)) (hP : ∀ c, MeasurableSet (P c))
    (w : Torus L → Torus L → ℝ≥0∞) (hw : Measurable (Function.uncurry w)) :
    Measurable (Function.uncurry (plateauPairWeight P w)) := by
  unfold Function.uncurry plateauPairWeight
  exact Finset.measurable_fun_sum _ fun c _ ↦ Measurable.ite ((hP c).prod (hP c)) hw measurable_const

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- The genuine simultaneous occupation output retains at most the input
physical pair energy minus the pair energy internal to the exchange plateaus. -/
theorem integral_upperOccupations_orderedPhysicalPair_add_plateaus_le {K r : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hF : F.IsCanonicalUpper K) (hRange : 3 * r ≤ K / 4)
    (v : BoundedRepulsion) (hdr : v.range ≤ 2 * r)
    (P : C → Set (Torus L)) (hP : ∀ c, MeasurableSet (P c))
    (hPlateau : ∀ c x, x ∈ P c →
      localExchangeLift L (F.physicalOrigin c) x ∈ localExchangeInset (5 * K) (3 * K / 2))
    (u : Lp ℂ 2 ν) (U : (Idx → X) → ℂ) (hU : Measurable U) (hRep : u =ᵐ[ν] U)
    (hSym : ∀ (σ : Equiv.Perm Idx) x, U (x ∘ σ) = U x) :
    let w := boundedTorusPairWeight v L
    let O := F.upperOccupations K r u U hU hRep hSym
    (∑ k : Occ, ∫ x, occupationOrderedLivePairEnergy w A k x * ‖(O k).val x‖ ^ 2
      ∂exchangeSectorMeasure η k.val) +
      (∫ x, nativeOrderedLivePairEnergy (plateauPairWeight P w) A (tagRoute false ∘ x) * ‖u x‖ ^ 2 ∂ν) ≤
      ∫ x, nativeOrderedLivePairEnergy w A (tagRoute false ∘ x) * ‖u x‖ ^ 2 ∂ν := by
  intro w O
  let wP := plateauPairWeight P w
  let θ := F.upperScreenAngle K r (ι := Idx)
  let hθ := F.measurable_upperScreenAngle K r (ι := Idx)
  let hz := F.upperScreenAngle_physical_zero K r (m := m)
  let V := F.jointIsometry θ hθ hz u
  have hV : V =ᵐ[μ] F.jointValue θ U := F.jointIsometry_ae θ hθ hz u U hU hRep
  obtain ⟨D, hD, hBound⟩ := v.periodize_bounded L
  have hw := measurable_boundedTorusPairWeight v L
  have hwP := measurable_plateauPairWeight P hP w hw
  have hwF (x y : Torus L) : w x y ≠ ⊤ := ENNReal.ofReal_ne_top
  have hWB (x y : Torus L) : (w x y).toReal ≤ D :=
    (ENNReal.toReal_ofReal (v.periodize_nonneg L (x - y))).le.trans (hBound _)
  have hPW (x y : Torus L) : wP x y ≤ w x y :=
    le_trans le_add_self (physicalStayPairWeight_add_plateau_le F hK hF w P hPlateau x y)
  have hWPF (x y : Torus L) : wP x y ≠ ⊤ := ne_top_of_le_ne_top (hwF x y) (hPW x y)
  have hWPB (x y : Torus L) : (wP x y).toReal ≤ D :=
    (ENNReal.toReal_mono (hwF x y) (hPW x y)).trans (hWB x y)
  have hTrace := F.integral_jointOccupations_orderedLivePairEnergy θ hθ hz
    (F.upperScreenAngle_relabel K r) u U hU hRep hSym w A hw measurable_const hD hWB (fun _ _ ↦ hD)
  change (∑ k : Occ, ∫ x, occupationOrderedLivePairEnergy w A k x * ‖(O k).val x‖ ^ 2
    ∂exchangeSectorMeasure η k.val) = _ at hTrace
  rw [hTrace]
  rw [show (∫ z, nativeOrderedLivePairEnergy w A z * ‖F.jointValue θ U z‖ ^ 2 ∂μ) =
    ∫ z, nativeOrderedLivePairEnergy w A z * ‖V z‖ ^ 2 ∂μ from
      integral_congr_ae (hV.mono fun z hz ↦
        congrArg (fun t : ℂ ↦ nativeOrderedLivePairEnergy w A z * ‖t‖ ^ 2) hz.symm)]
  let T (q : Torus L → Torus L → ℝ≥0∞) (a b : Idx) (z : Idx → Y) :=
    if a = b then 0 else (physicalPairWeight q (z a) (z b)).toReal
  let G (q : Torus L → Torus L → ℝ≥0∞) (a b : Idx) (x : Idx → X) := T q a b (tagRoute false ∘ x)
  have hTmeas (q : Torus L → Torus L → ℝ≥0∞) (hq : Measurable (Function.uncurry q)) (a b : Idx) :
      Measurable (T q a b) := by
    by_cases h : a = b
    · simp [T, h]
    · simp only [T, h, ite_false]
      have hEval : Measurable (fun z : Idx → Y ↦ (z a, z b)) :=
        (measurable_pi_apply a).prodMk (measurable_pi_apply b)
      exact ENNReal.measurable_toReal.comp ((measurable_physicalPairWeight q hq).comp hEval)
  have hTag : Measurable (tagRoute false : X → Y) := Measurable.sumElim measurable_inl
    (measurable_inr.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  have hGmeas (q : Torus L → Torus L → ℝ≥0∞) (hq : Measurable (Function.uncurry q)) (a b : Idx) :
      Measurable (G q a b) := (hTmeas q hq a b).comp (Measurable.of_eval fun i ↦ hTag.comp (measurable_pi_apply i))
  have hT₀ (q : Torus L → Torus L → ℝ≥0∞) (a b : Idx) (z : Idx → Y) : 0 ≤ T q a b z := by
    unfold T
    split <;> positivity
  have hTB (q : Torus L → Torus L → ℝ≥0∞) (hq : ∀ x y, (q x y).toReal ≤ D) (a b : Idx) (z : Idx → Y) :
      T q a b z ≤ D := by
    by_cases hab : a = b
    · simp [T, hab, hD]
    · unfold T
      rw [ite_eq_right hab]
      rcases z a with (x | x) <;> rcases z b with (y | y) <;> first | exact hq _ _ | exact hD
  have hTI (a b : Idx) : Integrable (fun z ↦ T w a b z * ‖V z‖ ^ 2) μ :=
    integrable_weighted_norm_sq _ (hTmeas w hw a b) (hT₀ w a b) (hTB w hWB a b) V
  have hGI (q : Torus L → Torus L → ℝ≥0∞) (hq : Measurable (Function.uncurry q))
      (hqB : ∀ x y, (q x y).toReal ≤ D) (a b : Idx) :
      Integrable (fun x ↦ G q a b x * ‖u x‖ ^ 2) ν :=
    integrable_weighted_norm_sq _ (hGmeas q hq a b) (fun x ↦ hT₀ q a b _) (fun x ↦ hTB q hqB a b _) u
  have hTfin (q : Torus L → Torus L → ℝ≥0∞) (hq : ∀ x y, q x y ≠ ⊤) (x y : Y) :
      physicalPairWeight q x y ≠ ⊤ := by
    rcases x with (x | x) <;> rcases y with (y | y) <;> first | exact hq _ _ | exact ENNReal.zero_ne_top
  have hPair (a b : Idx) : (∫ z, T w a b z * ‖V z‖ ^ 2 ∂μ) +
      (∫ x, G wP a b x * ‖u x‖ ^ 2 ∂ν) ≤ ∫ x, G w a b x * ‖u x‖ ^ 2 ∂ν := by
    by_cases hab : a = b
    · simp [T, G, hab]
    have h := F.lintegral_canonicalUpper_joint_boundedPair_add_plateaus_le hK hr hF hRange v hdr hab
      (List.finRange (m + 1)) (List.nodup_finRange _) (List.mem_finRange a) (List.mem_finRange b)
      U hU P hPlateau
    apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x ↦
      mul_nonneg (hT₀ w a b _) (sq_nonneg ‖u x‖))).mp
    rw [ENNReal.ofReal_add (integral_nonneg fun z ↦ mul_nonneg (hT₀ w a b z) (sq_nonneg _))
      (integral_nonneg fun x ↦ mul_nonneg (hT₀ wP a b _) (sq_nonneg _)),
      integral_exchangeFilling_weighted_norm_sq_ofReal _ (hTmeas w hw a b) (hT₀ w a b) (hTB w hWB a b) V,
      integral_exchangeFilling_weighted_norm_sq_ofReal _ (hGmeas wP hwP a b) (fun x ↦ hT₀ wP a b _)
        (fun x ↦ hTB wP hWPB a b _) u,
      integral_exchangeFilling_weighted_norm_sq_ofReal _ (hGmeas w hw a b) (fun x ↦ hT₀ w a b _)
        (fun x ↦ hTB w hWB a b _) u]
    simp only [T, G, hab, ite_false, Function.comp_apply, ENNReal.ofReal_toReal (hTfin w hwF _ _),
      ENNReal.ofReal_toReal (hTfin wP hWPF _ _)]
    have hOut : (∫⁻ z, ENNReal.ofReal (‖V z‖ ^ 2) * physicalPairWeight w (z a) (z b) ∂μ) =
        ∫⁻ z, ENNReal.ofReal (‖F.jointValue θ U z‖ ^ 2) * physicalPairWeight w (z a) (z b) ∂μ :=
      lintegral_congr_ae (hV.mono fun z hz ↦
        congrArg (fun t : ℂ ↦ ENNReal.ofReal (‖t‖ ^ 2) * physicalPairWeight w (z a) (z b)) hz)
    have hIn (q : Torus L → Torus L → ℝ≥0∞) :
        (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) *
          physicalPairWeight q (tagRoute false (x a)) (tagRoute false (x b)) ∂ν) =
          ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * inputPhysicalPairWeight q (x a) (x b) ∂ν :=
      lintegral_congr_ae (hRep.mono fun x hx ↦
        congrArg (fun t : ℂ ↦ ENNReal.ofReal (‖t‖ ^ 2) * inputPhysicalPairWeight q (x a) (x b)) hx)
    rw [hOut, hIn, hIn]
    exact h
  simp only [nativeOrderedLivePairEnergy, exchangeFillingOrderedPairs, livePairWeight_zero_other]
  change (∫ z, (∑ a, ∑ b, T w a b z) * ‖V z‖ ^ 2 ∂μ) +
    (∫ x, (∑ a, ∑ b, G wP a b x) * ‖u x‖ ^ 2 ∂ν) ≤
    ∫ x, (∑ a, ∑ b, G w a b x) * ‖u x‖ ^ 2 ∂ν
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun a _ ↦ integrable_finsetSum _ (fun b _ ↦ hTI a b)),
    integral_finsetSum _ (fun a _ ↦ integrable_finsetSum _ (fun b _ ↦ hGI wP hwP hWPB a b)),
    integral_finsetSum _ (fun a _ ↦ integrable_finsetSum _ (fun b _ ↦ hGI w hw hWB a b)),
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  rw [integral_finsetSum _ (fun b _ ↦ hTI a b), integral_finsetSum _ (fun b _ ↦ hGI wP hwP hWPB a b),
    integral_finsetSum _ (fun b _ ↦ hGI w hw hWB a b), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun b _ ↦ hPair a b

private def physicalOrderedInputPairs {J : Type*} [Fintype J] [DecidableEq J]
    (w : Torus L → Torus L → ℝ≥0∞) (x : J → X) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else (inputPhysicalPairWeight w (x i) (x j)).toReal

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem physicalOrderedInputPairs_comp {J K : Type*} [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] (w : Torus L → Torus L → ℝ≥0∞) (e : J ≃ K) (x : K → X) :
    physicalOrderedInputPairs w (x ∘ e) = physicalOrderedInputPairs w x := by
  unfold physicalOrderedInputPairs
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro j _
  simp [e.injective.eq_iff]

omit [Fintype C] [DecidableEq C] [MeasurableSingletonClass C] in
private theorem measurable_physicalOrderedInputPairs {J : Type*} [Fintype J] [DecidableEq J]
    (w : Torus L → Torus L → ℝ≥0∞) (hw : Measurable (Function.uncurry w)) :
    Measurable (physicalOrderedInputPairs (C := C) (M := M) (J := J) w) := by
  apply Finset.measurable_sum _
  intro i _
  apply Finset.measurable_sum _
  intro j _
  by_cases h : i = j
  · simp [h]
  · simp only [h, ite_false]
    have hEval : Measurable (fun z : J → X ↦ (z i, z j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact ENNReal.measurable_toReal.comp ((measurable_inputPhysicalPairWeight w hw).comp hEval)

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem physicalOrderedInputPairs_embed (q : Option C → ℕ) (w : Torus L → Torus L → ℝ≥0∞)
    (x : InputSpeciesConfigurations L M q) :
    physicalOrderedInputPairs w (embedInputSpecies L M q x) =
      exchangeFillingOrderedPairs (fun y z ↦ (w y z).toReal) (x none) := by
  unfold physicalOrderedInputPairs exchangeFillingOrderedPairs
  rw [Fintype.sum_sigma, Fintype.sum_option]
  have hAux : (∑ c : C, ∑ i : Fin (q (some c)), ∑ j : Σ t, Fin (q t),
      if (⟨some c, i⟩ : Σ t, Fin (q t)) = j then (0 : ℝ)
      else (inputPhysicalPairWeight w (embedInputSpecies L M q x ⟨some c, i⟩)
        (embedInputSpecies L M q x j)).toReal) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    rintro ⟨_ | d, j⟩ _ <;> simp [embedInputSpecies, insertSpecies, inputPhysicalPairWeight, tagRoute, physicalPairWeight]
  rw [hAux, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_sigma, Fintype.sum_option]
  have hAux' : (∑ c : C, ∑ j : Fin (q (some c)),
      if (⟨none, i⟩ : Σ t, Fin (q t)) = ⟨some c, j⟩ then (0 : ℝ)
      else (inputPhysicalPairWeight w (embedInputSpecies L M q x ⟨none, i⟩)
        (embedInputSpecies L M q x ⟨some c, j⟩)).toReal) = 0 := by
    simp [embedInputSpecies, insertSpecies, inputPhysicalPairWeight, tagRoute, physicalPairWeight]
  rw [hAux', add_zero]
  apply Finset.sum_congr rfl
  intro j _
  simp [embedInputSpecies, insertSpecies, inputPhysicalPairWeight, tagRoute, physicalPairWeight]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1750000 in
/-- Any bounded physical pair test of the true symmetrized product has the
exact original physical input expectation times the independent auxiliary masses. -/
theorem integral_symmetricProductInput_orderedPhysicalPair
    (q : Option C → ℕ) (E : (Σ t, Fin (q t)) ≃ Idx) (u : ∀ t, Jet (inputSpeciesBox L M q t))
    (hu : ∀ t, IsBosonic (inputSpeciesBox L M q t) (u t).1)
    (w : Torus L → Torus L → ℝ≥0∞) (hw : Measurable (Function.uncurry w)) {D : ℝ}
    (hD : 0 ≤ D) (hB : ∀ x y, (w x y).toReal ≤ D) :
    (∫ z, nativeOrderedLivePairEnergy w A (tagRoute false ∘ z) *
      ‖(symmetricProductJetAt L M q E u).1 z‖ ^ 2 ∂ν) =
      (∫ x : Configuration (inputSpeciesBox L M q none),
        exchangeFillingOrderedPairs (fun y z ↦ (w y z).toReal) x * ‖(u none).1 x‖ ^ 2) *
        ∏ c : C, ‖(u (some c)).1‖ ^ 2 := by
  let J := Σ t, Fin (q t)
  let Z := InputSpeciesConfigurations L M q
  let μ₀ := Measure.pi (fun _ : J ↦ inputVolume C L M)
  let G := physicalOrderedInputPairs (J := Idx) (C := C) (M := M) w
  let g := physicalOrderedInputPairs (J := J) (C := C) (M := M) w
  let f (x : Z) : ℂ := ∏ t, (u t).1 (x t)
  have hG₀ (z : Idx → X) : 0 ≤ G z := by
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by split <;> positivity
  have hG₁ (z : Idx → X) : G z ≤ ∑ _ : Idx, ∑ _ : Idx, D := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i = j
    · simp [hij, hD]
    · simp only [hij, ite_false]
      rcases z i with (x | x) <;> rcases z j with (y | y) <;> first | exact hB _ _ | exact hD
  have hG := measurable_physicalOrderedInputPairs (C := C) (M := M) (J := Idx) w hw
  have hGmem : MemLp (fun z ↦ (G z : ℂ)) ∞ ν := MemLp.of_bound
    (Complex.continuous_ofReal.measurable.comp hG).aestronglyMeasurable _
    (Eventually.of_forall fun z ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (hG₀ z)]; exact hG₁ z)
  have hg : Measurable g := measurable_physicalOrderedInputPairs w hw
  have hf : Measurable f := Finset.measurable_prod _ fun t _ ↦
    (Lp.stronglyMeasurable (u t).1).measurable.comp (measurable_pi_apply t)
  have hExt : Measurable (extendInputSpecies L M q f) :=
    (hf.comp (measurePreserving_projectInputSpecies L M q).measurable).indicator
      (measurableSet_inputSpeciesBranch L M q)
  let d (x : Configuration (inputSpeciesBox L M q none)) :=
    exchangeFillingOrderedPairs (fun y z ↦ (w y z).toReal) x
  let W : ∀ t, Configuration (inputSpeciesBox L M q t) → ℝ
    | none => fun x ↦ d x * ‖(u none).1 x‖ ^ 2
    | some c => fun x ↦ ‖(u (some c)).1 x‖ ^ 2
  have hEq (z : Idx → X) : nativeOrderedLivePairEnergy w A (tagRoute false ∘ z) = G z := by
    simp only [nativeOrderedLivePairEnergy, exchangeFillingOrderedPairs, livePairWeight_zero_other,
      G, physicalOrderedInputPairs, inputPhysicalPairWeight, Function.comp_apply]
  simp_rw [hEq]
  calc
    _ = ∫ z, G z * ‖orderedProductInputRep L M q E u z‖ ^ 2 ∂ν :=
      integral_symmetricProductJetAt_weightedPosition_eq L M q E u hu G hGmem
        (physicalOrderedInputPairs_comp w)
    _ = ∫ z, g z * ‖extendInputSpecies L M q f z‖ ^ 2 ∂μ₀ := by
      have hE := measurePreserving_inputLabelReindex L M q E
      simp_rw [← show ∀ z : Idx → X, g (z ∘ E) = G z from physicalOrderedInputPairs_comp w E,
        orderedProductInputRep]
      exact (integral_map hE.measurable.aemeasurable (hg.mul (hExt.norm.pow_const 2)).aestronglyMeasurable).symm.trans
        (congrArg (fun ρ : Measure (J → X) ↦ ∫ z, g z * ‖extendInputSpecies L M q f z‖ ^ 2 ∂ρ) hE.map_eq)
    _ = ∫ x : Z, g (embedInputSpecies L M q x) * ‖f x‖ ^ 2 ∂inputSpeciesConfigurationVolume L M q :=
      integral_extendInputSpecies_position L M q f hf g hg
    _ = ∫ x : Z, ∏ t, W t (x t) ∂inputSpeciesConfigurationVolume L M q := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x ↦ ?_
      change g (embedInputSpecies L M q x) * ‖f x‖ ^ 2 = ∏ t, W t (x t)
      rw [show g (embedInputSpecies L M q x) = d (x none) from physicalOrderedInputPairs_embed q w x,
        show ‖f x‖ = ∏ t, ‖(u t).1 (x t)‖ from norm_prod _ _, ← Finset.prod_pow, Fintype.prod_option,
        Fintype.prod_option, ← mul_assoc]
    _ = ∏ t, ∫ x : Configuration (inputSpeciesBox L M q t), W t x := integral_fintype_prod_eq_prod W
    _ = _ := by
      rw [Fintype.prod_option]
      exact congrArg (fun y ↦ (∫ x, d x * ‖(u none).1 x‖ ^ 2) * y)
        (Finset.prod_congr rfl fun c _ ↦ integral_lp_norm_sq (u (some c)).1)

/-- Physical pair energy in the actual outgoing occupation blocks. -/
def manyChartBoundedOutputPair (v : BoundedRepulsion) (N : ℕ)
    (W : ExchangeOccupationHilbertSum (I := Fin N) η) : ℝ :=
  ∑ k : ExchangeOccupations S (Fintype.card (Fin N)), ∫ x,
    (Interaction.bounded v).pairEnergy ⟨k.val none, L⟩ (x none) * ‖(W k).val x‖ ^ 2
      ∂exchangeSectorMeasure η k.val

/-- Physical input pair energy in the union of disjoint plateaus, with
the original pair counted once. -/
def manyChartBoundedPlateauPair (v : BoundedRepulsion) (b : Box) (P : C → Set (Torus b.side))
    (f : ConfigurationL2 b) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, exchangeFillingOrderedPairs
    (fun y z ↦ (plateauPairWeight P (boundedTorusPairWeight v b.side) y z).toReal) x * ‖f x‖ ^ 2

omit [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem manyChartBoundedPlateauPair_nonneg (v : BoundedRepulsion) (b : Box)
    (P : C → Set (Torus b.side)) (f : ConfigurationL2 b) :
    0 ≤ manyChartBoundedPlateauPair v b P f := by
  apply mul_nonneg (by norm_num)
  apply integral_nonneg
  intro x
  apply mul_nonneg _ (sq_nonneg _)
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by split <;> positivity

omit [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem occupationOrderedPhysicalPair_eq_twice
    (v : BoundedRepulsion) (k : Occ) (x : ExchangeSectorPositions (outputTorus L M) k.val) :
    occupationOrderedLivePairEnergy (boundedTorusPairWeight v L) A k x =
      2 * (Interaction.bounded v).pairEnergy ⟨k.val none, L⟩ (x none) := by
  have hZero (c : C × Bool) :
      exchangeFillingOrderedPairs (occupationSpeciesPair (boundedTorusPairWeight v L) A (some c))
        (x (some c)) = 0 := by
    rcases c with ⟨c, d⟩
    cases d <;> simp [exchangeFillingOrderedPairs, occupationSpeciesPair]
  rw [occupationOrderedLivePairEnergy, Fintype.sum_option]
  simp only [hZero, Finset.sum_const_zero, add_zero]
  refine Eq.trans ?_ (exchangeFillingOrderedPairs_periodize_eq_twice ⟨k.val none, L⟩ v (x none))
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [occupationSpeciesPair, boundedTorusPairWeight, ENNReal.toReal_ofReal (v.periodize_nonneg _ _)]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
/-- For one actual canonical and ideal Gibbs eigenlabel, physical output
pair energy plus the saved original plateau energy is bounded by the input
physical form energy's interaction term. -/
theorem manyChartIdealUpper_boundedPairBudget {b : Box}
    (G : ExchangeFillingNativeChartFamily C b.side M) {K r : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hG : G.IsCanonicalUpper K) (hRange : 3 * r ≤ K / 4)
    (v : BoundedRepulsion) (hdr : v.range ≤ 2 * r)
    (s : SectorSpectralTrial b (.bounded v)) (w : BoundedRepulsion) (hb : 0 < b.particles)
    (P : C → Set (Torus b.side)) (hP : ∀ c, MeasurableSet (P c))
    (hPlateau : ∀ c x, x ∈ P c →
      localExchangeLift b.side (G.physicalOrigin c) x ∈ localExchangeInset (5 * K) (3 * K / 2))
    (j : ManyChartIdealInputLabel s C) :
    let N := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let W := manyChartIdealUpperOutput G K r s w hb j
    let f := (formEmbedding b (.bounded v) (s.state j.1)).val
    manyChartBoundedOutputPair v N W + manyChartBoundedPlateauPair v b P f ≤
      ∫ x, (Interaction.bounded v).pairEnergy b x * ‖f x‖ ^ 2 := by
  intro N W f
  let q := manyChartIdealInputNumberBySpecies (b := b) j.2
  let E := manyChartIdealInputLabels hb j.2
  let U := manyChartIdealInputJet s M w j
  let u := (symmetricProductJetAt b.side M q E U).1
  let V := symmetricProductInputRepresentative b.side M q E U
  let wL := boundedTorusPairWeight v b.side
  let wP := plateauPairWeight P wL
  let ν₀ := Measure.pi (fun _ : Fin N ↦ inputVolume C b.side M)
  have h := G.integral_upperOccupations_orderedPhysicalPair_add_plateaus_le hK hr hG hRange v hdr P hP hPlateau
    u V (measurable_symmetricProductInputRepresentative b.side M q E U)
    (symmetricProductInputRepresentative_ae b.side M q E U)
    (symmetricProductInputRepresentative_symmetric b.side M q E U)
  change (∑ k : ExchangeOccupations S (Fintype.card (Fin N)), ∫ x,
      occupationOrderedLivePairEnergy wL A k x * ‖(W k).val x‖ ^ 2
        ∂exchangeSectorMeasure (outputSpeciesVolume b.side M) k.val) +
    (∫ z, nativeOrderedLivePairEnergy wP A (tagRoute false ∘ z) * ‖u z‖ ^ 2 ∂ν₀) ≤
      ∫ z, nativeOrderedLivePairEnergy wL A (tagRoute false ∘ z) * ‖u z‖ ^ 2 ∂ν₀ at h
  obtain ⟨D, hD, hB⟩ := v.periodize_bounded b.side
  have hWL (x y : Torus b.side) : (wL x y).toReal ≤ D :=
    (ENNReal.toReal_ofReal (v.periodize_nonneg _ _)).le.trans (hB _)
  have hWP (x y : Torus b.side) : (wP x y).toReal ≤ D :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (le_trans le_add_self (physicalStayPairWeight_add_plateau_le G hK hG wL P hPlateau x y))).trans (hWL x y)
  have h₁ := integral_symmetricProductInput_orderedPhysicalPair q E U
    (manyChartIdealInputJet_isBosonic s M w j) wL (measurable_boundedTorusPairWeight v b.side) hD hWL
  have h₂ := integral_symmetricProductInput_orderedPhysicalPair q E U
    (manyChartIdealInputJet_isBosonic s M w j) wP
    (measurable_plateauPairWeight P hP wL (measurable_boundedTorusPairWeight v b.side)) hD hWP
  have hNorm : (∏ c : C, ‖(U (some c)).1‖ ^ 2) = 1 := Finset.prod_eq_one (fun c _ ↦
    by rw [norm_manyChartIdealInputJet_wave s M w j (some c), one_pow])
  rw [h₁, h₂, hNorm, mul_one, mul_one] at h
  have hOrd (k : ExchangeOccupations S (Fintype.card (Fin N)))
      (x : ExchangeSectorPositions (outputTorus b.side M) k.val) :
      occupationOrderedLivePairEnergy wL A k x =
        2 * (Interaction.bounded v).pairEnergy ⟨k.val none, b.side⟩ (x none) :=
    occupationOrderedPhysicalPair_eq_twice v k x
  simp_rw [hOrd, mul_assoc, integral_const_mul] at h
  rw [← Finset.mul_sum] at h
  have hL (x : Configuration b) : exchangeFillingOrderedPairs (fun y z ↦ (wL y z).toReal) x =
      2 * (Interaction.bounded v).pairEnergy b x := by
    simpa only [wL, boundedTorusPairWeight, ENNReal.toReal_ofReal (v.periodize_nonneg _ _)]
      using exchangeFillingOrderedPairs_periodize_eq_twice b v x
  change 2 * manyChartBoundedOutputPair v N W +
    (∫ x : Configuration b, exchangeFillingOrderedPairs (fun y z ↦ (wP y z).toReal) x * ‖f x‖ ^ 2) ≤
      ∫ x : Configuration b, exchangeFillingOrderedPairs (fun y z ↦ (wL y z).toReal) x * ‖f x‖ ^ 2 at h
  simp_rw [hL, mul_assoc, integral_const_mul] at h
  unfold manyChartBoundedPlateauPair
  linarith only [h]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
