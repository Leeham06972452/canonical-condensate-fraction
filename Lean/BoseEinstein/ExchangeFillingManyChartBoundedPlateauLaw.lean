import BoseEinstein.ExchangeFillingManyChartBoundedPlateauGeometry
import BoseEinstein.ExchangeCoarseUpperNativePlateauReadout

/-! Exact pair-energy conservation on the switched upper plateau. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

open private boundedTorusPairWeight from BoseEinstein.ExchangeFillingNativeManyChartInteractions
open private plateauCoordinatePair plateauCoordinatePair_nonneg measurable_plateauCoordinatePair
  toReal_inputPlateauWeight_eq_coordinates toReal_outputPlateauWeight_eq_coordinates
  from BoseEinstein.ExchangeFillingManyChartBoundedPlateauGeometry
open private measurable_upperInputPlateauPosition from BoseEinstein.ExchangeFillingNativeManyChartPlateauPositions
open private ofReal_integral_exchange_count from BoseEinstein.ExchangeCoarseUpperNativePlateauReadout

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) {m : ℕ}

local notation "J" => Fin (m + 1)
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "ν" => Measure.pi (fun _ : J ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : J ↦ pointVolume C L M)
local notation "Coord" => Fin 3 → ℝ

omit [Fintype C] in
private theorem measurable_upperOutputPlateauPosition (c : C) {A : Set Coord} (hA : MeasurableSet A) :
    Measurable (F.upperOutputPlateauPosition c A) := by
  let lift := localExchangeLift M (F.auxiliaryOrigin c)
  have hLift := (measurePreserving_localExchangeLift M (F.auxiliaryOrigin c)).measurable.comp
    (measurable_snd.comp measurable_snd : Measurable (fun t : C × Bool × Torus M ↦ t.2.2))
  have hTag : MeasurableSet {x : C × Bool × Torus M | x.1 = c ∧ x.2.1 = false ∧ lift x.2.2 ∈ A} :=
    (measurable_fst (measurableSet_singleton c)).inter
      (((measurable_fst.comp measurable_snd) (measurableSet_singleton false)).inter (hLift hA))
  exact Measurable.sumElim measurable_const (Measurable.ite hTag (measurable_inr.comp hLift) measurable_const)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2450000 in
/-- On the exact simultaneous wave, the pair energy of the live auxiliary
plateaus is the original physical pair energy in the corresponding plateaus. -/
theorem integral_canonicalUpper_joint_boundedPlateau {K : ℝ} {o : Torus M}
    (hK : 0 < K) (hL : 5 * K ≤ L.val) (hM : 5 * K ≤ M.val)
    (hF : F.IsCanonicalUpper K) (hOrig : ∀ c, F.auxiliaryOrigin c = o)
    (v : BoundedRepulsion) (hRange : v.range < 3 * K / 2)
    (θ : J → (J → InputPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a t, x a = Sum.inl t → θ a x = 0)
    (u : Lp ℂ 2 ν) (U : (J → InputPoint) → ℂ) (hU : Measurable U) (hRep : u =ᵐ[ν] U) :
    (∫ z, nativeOrderedLivePairEnergy (fun _ _ : Torus L ↦ 0) (upperPlateauPairWeight v M o K) z *
      ‖F.jointValue θ U z‖ ^ 2 ∂μ) = ∫ z, nativeOrderedLivePairEnergy
      (plateauPairWeight (F.upperPhysicalPlateau K) (boundedTorusPairWeight v L)) (fun _ _ : Torus M ↦ 0)
      (tagRoute false ∘ z) * ‖u z‖ ^ 2 ∂ν := by
  let A := localExchangeInset (5 * K) (3 * K / 2)
  let fi (z : InputPoint) (c : C) := F.upperInputPlateauPosition c A z
  let fo (z : Point) (c : C) := F.upperOutputPlateauPosition c A z
  let G (z : J → C → Unit ⊕ Coord) := exchangeFillingOrderedPairs
    (fun x y ↦ ∑ c, plateauCoordinatePair v (x c) (y c)) z
  have hA : MeasurableSet A := measurableSet_localExchangeInset _ _
  have hA' : A ⊆ localExchangeInset (5 * K) (3 * K / 2) := Subset.rfl
  have hfi : Measurable fi := Measurable.of_eval (fun c ↦ measurable_upperInputPlateauPosition F c hA)
  have hfo : Measurable fo := Measurable.of_eval (fun c ↦ measurable_upperOutputPlateauPosition F c hA)
  have hG : Measurable G := by
    unfold G exchangeFillingOrderedPairs
    apply Finset.measurable_fun_sum
    intro i _
    apply Finset.measurable_fun_sum
    intro j _
    by_cases hij : i = j
    · simp [hij]
    simp only [hij, ite_false]
    apply Finset.measurable_fun_sum
    intro c _
    have hEval (l : J) : Measurable (fun a : J → C → Unit ⊕ Coord ↦ a l c) :=
      (measurable_pi_apply c).comp (measurable_pi_apply l)
    exact (measurable_plateauCoordinatePair v).comp ((hEval i).prodMk (hEval j))
  have hG₀ (z : J → C → Unit ⊕ Coord) : 0 ≤ G z := by
    unfold G exchangeFillingOrderedPairs
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    by_cases hij : i = j
    · rw [ite_eq_left hij]
    · rw [ite_eq_right hij]
      exact Finset.sum_nonneg (fun c _ ↦ plateauCoordinatePair_nonneg v _ _)
  obtain ⟨D, hD⟩ := v.bounded
  have hD₀ : 0 ≤ D := (v.nonnegative 0).trans (hD 0)
  have hB (x y : Unit ⊕ Coord) : plateauCoordinatePair v x y ≤ D := by
    rcases x with (_ | x) <;> rcases y with (_ | y) <;> first | exact hD₀ | exact hD _
  have hGB (z : J → C → Unit ⊕ Coord) : G z ≤ ∑ _ : J, ∑ _ : J, ∑ _ : C, D := by
    unfold G exchangeFillingOrderedPairs
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i = j
    · rw [ite_eq_left hij]
      exact Finset.sum_nonneg (fun _ _ ↦ hD₀)
    · rw [ite_eq_right hij]
      exact Finset.sum_le_sum (fun c _ ↦ hB _ _)
  have hFin : ∀ z : J → InputPoint, nativeOrderedLivePairEnergy
      (plateauPairWeight (F.upperPhysicalPlateau K) (boundedTorusPairWeight v L)) (fun _ _ : Torus M ↦ 0)
      (tagRoute false ∘ z) = G (fi ∘ z) := by
    intro z
    unfold nativeOrderedLivePairEnergy G exchangeFillingOrderedPairs
    simp only [Function.comp_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · simp [hij]
    rw [ite_eq_right hij, ite_eq_right hij]
    have h := toReal_inputPlateauWeight_eq_coordinates F v hK hL hRange (z i) (z j)
    convert h using 1
    rcases z i with (_ | ⟨_, _⟩) <;> rcases z j with (_ | ⟨_, _⟩) <;>
      simp [livePairWeight, inputPhysicalPairWeight, physicalPairWeight, tagRoute]
  have hFout : ∀ z : J → Point, nativeOrderedLivePairEnergy (fun _ _ : Torus L ↦ 0)
      (upperPlateauPairWeight v M o K) z = G (fo ∘ z) := by
    intro z
    simp only [nativeOrderedLivePairEnergy, G, exchangeFillingOrderedPairs, Function.comp_apply,
      toReal_outputPlateauWeight_eq_coordinates F v hOrig hK hM hRange, fo, A]
  simp_rw [hFin, hFout]
  have hU₁ : Measurable (fun z : J → InputPoint ↦ fi ∘ z) :=
    Measurable.of_eval (fun j : J ↦ hfi.comp (measurable_pi_apply j))
  have hU₂ : Measurable (fun z : J → Point ↦ fo ∘ z) :=
    Measurable.of_eval (fun j : J ↦ hfo.comp (measurable_pi_apply j))
  have hJoint := F.jointIsometry_ae θ hθ hPhysical u U hU hRep
  have hEq := F.lintegral_jointValue_feature fi fo hfi
    (fun y k hy ↦ funext (fun c ↦ F.upperPlateauPosition_transition hK hF c hA' y k hy))
    θ hθ hPhysical U hU G hG hG₀
  have hEq' := hEq.trans ((lintegral_congr_ae (hRep.mono (fun z hz ↦
    congrArg (fun t : ℂ ↦ ENNReal.ofReal (‖t‖ ^ 2) * ENNReal.ofReal (G (fi ∘ z))) hz))).symm)
  apply (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (fun z ↦ mul_nonneg (hG₀ (fo ∘ z)) (sq_nonneg _)))
    (integral_nonneg (fun z ↦ mul_nonneg (hG₀ (fi ∘ z)) (sq_nonneg _)))).mp
  rw [ofReal_integral_exchange_count _ hJoint (fun z ↦ G (fo ∘ z)) (hG.comp hU₂)
    (fun z ↦ hG₀ (fo ∘ z)) (fun z ↦ hGB (fo ∘ z)),
    ofReal_integral_exchange_count u (Filter.Eventually.of_forall (fun _ ↦ rfl)) (fun z ↦ G (fi ∘ z)) (hG.comp hU₁)
    (fun z ↦ hG₀ (fi ∘ z)) (fun z ↦ hGB (fi ∘ z))]
  exact hEq'

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
