import BoseEinstein.ExchangeFillingNativeManyChartWeightBound
import BoseEinstein.ExchangeFillingNativeManyChartSymmetricGibbs

/-! The exact simultaneous screen gradient splits into the actual chart pair gradients. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
variable (k : Option C → ℕ) {N : ℕ}

local notation "Labels" => Σ s, Fin (k s)
local notation "InPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "Conf" => InputSpeciesConfigurations L M k
local notation "Coord" => Fin 3 → ℝ
local notation:max "Arm" c:arg => (Fin (k none) ⊕ Fin (k (some c)))

/-- The actual independent input configurations in their prescribed global label order. -/
def embedInputSpeciesAt (L M : SideLength) (k : Option C → ℕ)
    (E : (Σ s, Fin (k s)) ≃ Fin N) (z : InputSpeciesConfigurations L M k) (a : Fin N) :
    ExchangeFillingManyChartInputPoint C L M :=
  embedInputSpecies L M k z (E.symm a)

omit [Fintype C] [DecidableEq C] in
@[simp] theorem embedInputSpeciesAt_apply (E : Labels ≃ Fin N) (z : Conf) (a : Labels) :
    embedInputSpeciesAt L M k E z (E a) = insertSpecies L M a.1 (z a.1 a.2) := by
  unfold embedInputSpeciesAt
  rw [E.symm_apply_apply]
  rfl

/-- The two canonical choices of the native chart pair screen. -/
def manyChartPairScreen (ζ : C → Coord → ℝ) (r : ℝ) (screenAux : Bool) (c : C) (y : Torus M) : InPoint → ℝ
  | .inl x => exchangeFillingCrossTorusPairTest L M (F.physicalOrigin c) (F.auxiliaryOrigin c) r (ζ c) x y
  | .inr (d, x) => if screenAux ∧ d = c then exchangeTorusPairTest M r
      (localExchangeAngle M (F.auxiliaryOrigin c) (ζ c)) x y else 0

/-- The generic joint screen used by both actual canonical constructions. -/
def manyChartScreenAngle (ζ : C → Coord → ℝ) (r : ℝ) (screenAux : Bool) {I : Type*}
    [Fintype I] [DecidableEq I] (b : I) (x : I → InPoint) : ℝ :=
  match x b with
  | .inl _ => 0
  | .inr (c, y) => exchangeScreenAngle Finset.univ
    (fun i ↦ if i = b then 0 else F.manyChartPairScreen ζ r screenAux c y (x i))

omit [Fintype C] in
theorem upperScreenAngle_eq_manyChartScreenAngle (K r : ℝ) :
    F.upperScreenAngle (ι := Fin N) K r =
      F.manyChartScreenAngle (fun _ ↦ canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4)) r true := by
  funext a x
  rcases h : x a with y | ⟨c, y⟩
  · simp [upperScreenAngle, manyChartScreenAngle, h]
  · simp only [upperScreenAngle, manyChartScreenAngle, h]
    congr 1
    funext i
    rcases h' : x i with z | ⟨d, z⟩ <;> simp [upperPairScreen, manyChartPairScreen]

omit [Fintype C] in
theorem lowerScreenAngle_eq_manyChartScreenAngle (H K r : ℝ) :
    F.lowerScreenAngle (ι := Fin N) H K r =
      F.manyChartScreenAngle (fun _ ↦ canonicalExchangeLowerScreen H K) r false := by
  funext a x
  rcases h : x a with y | ⟨c, y⟩
  · simp [lowerScreenAngle, manyChartScreenAngle, h]
  · simp only [lowerScreenAngle, manyChartScreenAngle, h]
    congr 1
    funext i
    rcases h' : x i with z | ⟨d, z⟩ <;> simp [lowerPairScreen, manyChartPairScreen]

private def shiftConfiguration (L M : SideLength) (k : Option C → ℕ)
    (a : Σ s, Fin (k s)) (j : Fin 3) (t : ℝ) (z : InputSpeciesConfigurations L M k) :
    InputSpeciesConfigurations L M k :=
  Function.update z a.1 (Function.update (z a.1) a.2
    (z a.1 a.2 + exchangeTorusShift (inputSpeciesSide L M a.1) j t))

omit [Fintype C] in
private theorem embedInputSpeciesAt_shift (E : Labels ≃ Fin N) (a : Labels)
    (j : Fin 3) (t : ℝ) (z : Conf) :
    inputShiftAt (E a) j t (embedInputSpeciesAt L M k E z) =
      embedInputSpeciesAt L M k E (shiftConfiguration L M k a j t z) := by
  funext b
  obtain ⟨s, i⟩ := a
  obtain ⟨⟨d, l⟩, rfl⟩ := E.surjective b
  by_cases hs : d = s
  · subst d
    by_cases hi : l = i
    · subst l
      rw [inputShiftAt, Function.update_self, embedInputSpeciesAt_apply, embedInputSpeciesAt_apply]
      dsimp only [shiftConfiguration]
      rw [Function.update_self, Function.update_self]
      cases s <;> rfl
    · have hne : E ⟨s, l⟩ ≠ E ⟨s, i⟩ := fun he ↦ hi ((Sigma.mk.inj_iff.mp (E.injective he)).2.eq)
      rw [inputShiftAt, Function.update_of_ne hne, embedInputSpeciesAt_apply, embedInputSpeciesAt_apply]
      dsimp only [shiftConfiguration]
      rw [Function.update_self, Function.update_of_ne hi]
  · have hne : E ⟨d, l⟩ ≠ E ⟨s, i⟩ := fun he ↦ hs (congrArg Sigma.fst (E.injective he))
    rw [inputShiftAt, Function.update_of_ne hne, embedInputSpeciesAt_apply, embedInputSpeciesAt_apply]
    dsimp only [shiftConfiguration]
    rw [Function.update_of_ne hs]

local notation "Two" => Torus L ⊕ Torus M

private def chartConfig (L M : SideLength) (k : Option C → ℕ) (c : C)
    (z : InputSpeciesConfigurations L M k) : Fin (k none) ⊕ Fin (k (some c)) → Torus L ⊕ Torus M :=
  exchangeFillingNativeLabelInput ⟨k none, z none⟩ ⟨k (some c), z (some c)⟩

omit [Fintype C] in
private theorem chartConfig_shift_physical (c : C) (a : Fin (k none)) (j : Fin 3) (t : ℝ) (z : Conf) :
    chartConfig L M k c (shiftConfiguration L M k ⟨none, a⟩ j t z) =
      exchangeFillingInputShiftAt (.inl a) j t (chartConfig L M k c z) := by
  funext b
  rcases b with b | b
  · by_cases h : b = a
    · subst b
      rw [exchangeFillingInputShiftAt, Function.update_self]
      change Sum.inl ((Function.update z none (Function.update (z none) a _) none) a) = _
      rw [Function.update_self, Function.update_self]
      rfl
    · rw [exchangeFillingInputShiftAt, Function.update_of_ne (fun e ↦ h (Sum.inl.inj e))]
      change Sum.inl ((Function.update z none (Function.update (z none) a _) none) b) = _
      rw [Function.update_self, Function.update_of_ne h]
      rfl
  · rw [exchangeFillingInputShiftAt, Function.update_of_ne (Sum.inr_ne_inl : Sum.inr b ≠ Sum.inl a)]
    change Sum.inr ((Function.update z none (Function.update (z none) a
      (z none a + exchangeTorusShift (inputSpeciesSide L M none) j t)) (some c)) b) = _
    rw [Function.update_of_ne (Option.some_ne_none c)]
    rfl

omit [Fintype C] in
private theorem chartConfig_shift_auxiliary (c : C) (a : Fin (k (some c))) (j : Fin 3) (t : ℝ) (z : Conf) :
    chartConfig L M k c (shiftConfiguration L M k ⟨some c, a⟩ j t z) =
      exchangeFillingInputShiftAt (.inr a) j t (chartConfig L M k c z) := by
  funext b
  rcases b with b | b
  · rw [exchangeFillingInputShiftAt, Function.update_of_ne (Sum.inl_ne_inr : Sum.inl b ≠ Sum.inr a)]
    change Sum.inl ((Function.update z (some c) (Function.update (z (some c)) a
      (z (some c) a + exchangeTorusShift (inputSpeciesSide L M (some c)) j t)) none) b) = _
    rw [Function.update_of_ne (fun h ↦ (Option.some_ne_none c) h.symm)]
    rfl
  · by_cases h : b = a
    · subst b
      rw [exchangeFillingInputShiftAt, Function.update_self]
      change Sum.inr ((Function.update z (some c) (Function.update (z (some c)) a _) (some c)) a) = _
      rw [Function.update_self, Function.update_self]
      rfl
    · rw [exchangeFillingInputShiftAt, Function.update_of_ne (fun e ↦ h (Sum.inr.inj e))]
      change Sum.inr ((Function.update z (some c) (Function.update (z (some c)) a _) (some c)) b) = _
      rw [Function.update_self, Function.update_of_ne h]
      rfl

omit [Fintype C] in
private theorem chartConfig_shift_other (c d : C) (hcd : c ≠ d) (a : Fin (k (some d)))
    (j : Fin 3) (t : ℝ) (z : Conf) :
    chartConfig L M k c (shiftConfiguration L M k ⟨some d, a⟩ j t z) = chartConfig L M k c z := by
  funext b
  rcases b with b | b
  · change Sum.inl ((Function.update z (some d) (Function.update (z (some d)) a
      (z (some d) a + exchangeTorusShift (inputSpeciesSide L M (some d)) j t)) none) b) = _
    rw [Function.update_of_ne (fun h ↦ (Option.some_ne_none d) h.symm)]
    rfl
  · change Sum.inr ((Function.update z (some d) (Function.update (z (some d)) a
      (z (some d) a + exchangeTorusShift (inputSpeciesSide L M (some d)) j t)) (some c)) b) = _
    rw [Function.update_of_ne (fun e ↦ hcd (Option.some.inj e))]
    rfl

omit [Fintype C] in
private theorem manyChartScreenAngle_embed_physical (E : Labels ≃ Fin N) (ζ : C → Coord → ℝ)
    (r : ℝ) (b : Bool) (z : Conf) (a : Fin (k none)) :
    F.manyChartScreenAngle ζ r b (E ⟨none, a⟩) (embedInputSpeciesAt L M k E z) = 0 := by
  rw [manyChartScreenAngle, embedInputSpeciesAt_apply]
  rfl

set_option maxHeartbeats 1200000 in
private theorem manyChartScreenAngle_embed_auxiliary (E : Labels ≃ Fin N) (ζ : C → Coord → ℝ)
    (r : ℝ) (b : Bool) (z : Conf) (c : C) (a : Fin (k (some c))) :
    F.manyChartScreenAngle ζ r b (E ⟨some c, a⟩) (embedInputSpeciesAt L M k E z) =
      exchangeFillingNativeScreenAngle (F.physicalOrigin c) (F.auxiliaryOrigin c) (ζ c) r b
        (.inr a) (chartConfig L M k c z) := by
  classical
  let H (i : Fin N) :=
    1 - (if i = E ⟨some c, a⟩ then 0 else
      F.manyChartPairScreen ζ r b c (z (some c) a) (embedInputSpeciesAt L M k E z i)) ^ 2
  let G (i : Arm c) :=
    1 - (if i = .inr a then 0 else
      exchangeFillingNativePairScreen (F.physicalOrigin c) (F.auxiliaryOrigin c) (ζ c) r b (z (some c) a)
        (chartConfig L M k c z i)) ^ 2
  have hMain : (∏ i, H i) = ∏ i, G i := by
    rw [← Equiv.prod_comp E H, Fintype.prod_sigma, Fintype.prod_option, Fintype.prod_sum_type]
    have hP (i : Fin (k none)) : H (E ⟨none, i⟩) = G (.inl i) := by
      simp [H, G, insertSpecies, chartConfig, exchangeFillingNativeLabelInput,
        manyChartPairScreen, exchangeFillingNativePairScreen]
    have hA (i : Fin (k (some c))) : H (E ⟨some c, i⟩) = G (.inr i) := by
      by_cases hi : i = a
      · subst i
        simp [H, G]
      · simp [H, G, hi, insertSpecies, chartConfig, exchangeFillingNativeLabelInput,
          manyChartPairScreen, exchangeFillingNativePairScreen]
    simp_rw [hP]
    rw [Finset.prod_eq_single c]
    · exact congrArg ((∏ i, G (.inl i)) * ·) (Finset.prod_congr rfl (fun i _ ↦ hA i))
    · intro d _ hd
      apply Finset.prod_eq_one
      intro i _
      have hne : E ⟨some d, i⟩ ≠ E ⟨some c, a⟩ := fun he ↦
        hd (Option.some.inj (congrArg Sigma.fst (E.injective he)))
      simp [H, hne, insertSpecies, manyChartPairScreen, hd]
    · simp
  rw [manyChartScreenAngle, embedInputSpeciesAt_apply]
  exact congrArg (fun P : ℝ ↦ (Real.pi / 2) * (1 - P)) hMain

/-- The full sum of the squared Cartesian directional derivatives of all screen angles. -/
def manyChartScreenGradient (θ : Fin N → (Fin N → InPoint) → ℝ) (x : Fin N → InPoint) : ℝ :=
  ∑ q : Fin N × Fin 3, ∑ a, inputDirectionalDerivative q.1 q.2 (θ a) x ^ 2

private def chartDerivative (ζ : C → Coord → ℝ) (r : ℝ) (b : Bool) (c : C) (z : Conf)
    (a : Arm c) (j : Fin 3) (i : Arm c) : ℝ :=
  exchangeFillingInputDirectionalDerivative i j
    (exchangeFillingNativeScreenAngle (F.physicalOrigin c) (F.auxiliaryOrigin c) (ζ c) r b a)
    (chartConfig L M k c z)

omit [Fintype C] in
private theorem chartDerivative_physicalTarget (ζ : C → Coord → ℝ) (r : ℝ) (b : Bool) (c : C)
    (z : Conf) (a : Fin (k none)) (j : Fin 3) (i : Arm c) :
    F.chartDerivative k ζ r b c z (.inl a) j i = 0 := by
  unfold chartDerivative exchangeFillingInputDirectionalDerivative
  have hpath : (fun t ↦ exchangeFillingNativeScreenAngle (F.physicalOrigin c) (F.auxiliaryOrigin c) (ζ c) r b
      (Sum.inl a) (exchangeFillingInputShiftAt i j t (chartConfig L M k c z))) = fun _ ↦ 0 := by
    funext t
    cases i with
    | inl i => rw [← chartConfig_shift_physical]; rfl
    | inr i => rw [← chartConfig_shift_auxiliary]; rfl
  rw [hpath, deriv_const]

omit [Fintype C] in
private theorem chartDerivative_sum (ζ : C → Coord → ℝ) (r : ℝ) (b : Bool) (c : C) (z : Conf) :
    (∑ a : Fin (k (some c)), ∑ j : Fin 3, ∑ i : Arm c,
      F.chartDerivative k ζ r b c z (.inr a) j i ^ 2) =
      if b then exchangeFillingNativeFullScreenGradient (F.physicalOrigin c) (F.auxiliaryOrigin c)
        r (ζ c) ⟨k none, z none⟩ ⟨k (some c), z (some c)⟩
      else exchangeFillingNativeCrossScreenGradient (F.physicalOrigin c) (F.auxiliaryOrigin c)
        r (ζ c) ⟨k none, z none⟩ ⟨k (some c), z (some c)⟩ := by
  calc
    _ = ∑ a : Arm c, ∑ j : Fin 3, ∑ i : Arm c, F.chartDerivative k ζ r b c z a j i ^ 2 := by
      rw [Fintype.sum_sum_type]
      simp only [chartDerivative_physicalTarget, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, zero_add]
    _ = ∑ a : Arm c, ∑ q : Fin 3 × Arm c, F.chartDerivative k ζ r b c z a q.1 q.2 ^ 2 := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ q : Fin 3 × Arm c, ∑ a : Arm c, F.chartDerivative k ζ r b c z a q.1 q.2 ^ 2 := Finset.sum_comm
    _ = _ := by
      cases b
      · exact exchangeFillingNativeInputScreenGradient_eq (F.physicalOrigin c) (F.auxiliaryOrigin c)
          r (ζ c) ⟨k none, z none⟩ ⟨k (some c), z (some c)⟩
      · exact exchangeFillingNativeInputFullScreenGradient_eq (F.physicalOrigin c) (F.auxiliaryOrigin c)
          r (ζ c) ⟨k none, z none⟩ ⟨k (some c), z (some c)⟩

set_option maxHeartbeats 1000000 in
/-- On the actual native input, each auxiliary angle uses precisely its own chart's screen.
The kinetic charges for the charts therefore add even though the physical labels are shared. -/
theorem manyChartScreenGradient_embedInputSpeciesAt (E : Labels ≃ Fin N) (ζ : C → Coord → ℝ)
    (r : ℝ) (b : Bool) (z : Conf) :
    manyChartScreenGradient (F.manyChartScreenAngle ζ r b) (embedInputSpeciesAt L M k E z) =
      ∑ c, if b then exchangeFillingNativeFullScreenGradient (F.physicalOrigin c) (F.auxiliaryOrigin c)
        r (ζ c) ⟨k none, z none⟩ ⟨k (some c), z (some c)⟩
      else exchangeFillingNativeCrossScreenGradient (F.physicalOrigin c) (F.auxiliaryOrigin c)
        r (ζ c) ⟨k none, z none⟩ ⟨k (some c), z (some c)⟩ := by
  classical
  let D (a : Fin N) (j : Fin 3) (i : Fin N) :=
    inputDirectionalDerivative i j (F.manyChartScreenAngle ζ r b a) (embedInputSpeciesAt L M k E z)
  have hP (a : Fin (k none)) (j : Fin 3) (i : Labels) : D (E ⟨none, a⟩) j (E i) = 0 := by
    unfold D inputDirectionalDerivative
    have hpath : (fun t ↦ F.manyChartScreenAngle ζ r b (E ⟨none, a⟩)
        (inputShiftAt (E i) j t (embedInputSpeciesAt L M k E z))) = fun _ ↦ 0 := by
      funext t
      rw [embedInputSpeciesAt_shift, manyChartScreenAngle_embed_physical]
    rw [hpath, deriv_const]
  have hAP (c : C) (a : Fin (k (some c))) (j : Fin 3) (i : Fin (k none)) :
      D (E ⟨some c, a⟩) j (E ⟨none, i⟩) = F.chartDerivative k ζ r b c z (.inr a) j (.inl i) := by
    unfold D inputDirectionalDerivative chartDerivative exchangeFillingInputDirectionalDerivative
    congr 1
    funext t
    rw [embedInputSpeciesAt_shift, manyChartScreenAngle_embed_auxiliary, chartConfig_shift_physical]
  have hAA (c : C) (a : Fin (k (some c))) (j : Fin 3) (i : Fin (k (some c))) :
      D (E ⟨some c, a⟩) j (E ⟨some c, i⟩) = F.chartDerivative k ζ r b c z (.inr a) j (.inr i) := by
    unfold D inputDirectionalDerivative chartDerivative exchangeFillingInputDirectionalDerivative
    congr 1
    funext t
    rw [embedInputSpeciesAt_shift, manyChartScreenAngle_embed_auxiliary, chartConfig_shift_auxiliary]
  have hAO (c d : C) (hd : d ≠ c) (a : Fin (k (some c))) (j : Fin 3) (i : Fin (k (some d))) :
      D (E ⟨some c, a⟩) j (E ⟨some d, i⟩) = 0 := by
    unfold D inputDirectionalDerivative
    have hpath : (fun t ↦ F.manyChartScreenAngle ζ r b (E ⟨some c, a⟩)
        (inputShiftAt (E ⟨some d, i⟩) j t (embedInputSpeciesAt L M k E z))) =
        fun _ ↦ exchangeFillingNativeScreenAngle (F.physicalOrigin c) (F.auxiliaryOrigin c) (ζ c) r b
          (.inr a) (chartConfig L M k c z) := by
      funext t
      rw [embedInputSpeciesAt_shift, manyChartScreenAngle_embed_auxiliary, chartConfig_shift_other k c d (Ne.symm hd)]
    rw [hpath, deriv_const]
  have hInner (c : C) (a : Fin (k (some c))) (j : Fin 3) :
      (∑ i : Labels, D (E ⟨some c, a⟩) j (E i) ^ 2) =
        ∑ i : Arm c, F.chartDerivative k ζ r b c z (.inr a) j i ^ 2 := by
    rw [Fintype.sum_sigma, Fintype.sum_option, Fintype.sum_sum_type]
    simp_rw [hAP]
    rw [Finset.sum_eq_single c]
    · simp_rw [hAA]
    · intro d _ hd
      simp only [hAO c d hd, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
    · simp
  calc
    _ = ∑ q : Fin N × Fin 3, ∑ a : Fin N, D a q.2 q.1 ^ 2 := rfl
    _ = ∑ a : Fin N, ∑ q : Fin N × Fin 3, D a q.2 q.1 ^ 2 := Finset.sum_comm
    _ = ∑ a : Fin N, ∑ j : Fin 3, ∑ i : Fin N, D a j i ^ 2 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ = ∑ a : Labels, ∑ j : Fin 3, ∑ i : Labels, D (E a) j (E i) ^ 2 := by
      rw [← Equiv.sum_comp E]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro j _
      exact (Equiv.sum_comp E _).symm
    _ = ∑ c, ∑ a : Fin (k (some c)), ∑ j : Fin 3, ∑ i : Arm c,
        F.chartDerivative k ζ r b c z (.inr a) j i ^ 2 := by
      rw [Fintype.sum_sigma, Fintype.sum_option]
      simp only [hP, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, zero_add, hInner]
    _ = _ := Finset.sum_congr rfl (fun c _ ↦ F.chartDerivative_sum k ζ r b c z)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
