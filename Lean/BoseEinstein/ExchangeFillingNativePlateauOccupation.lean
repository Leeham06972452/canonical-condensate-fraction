import BoseEinstein.ExchangeFillingNativeGlobalPlateauTrace
import BoseEinstein.ExchangeFillingAssignmentPositionTests
import BoseEinstein.ExchangeFillingReblockedPositionTests
import BoseEinstein.ExchangeFillingNativeOccupationWave

/-! The simultaneous native plateau readout in the auxiliary occupation coordinates. -/

namespace BoseEinstein
open MeasureTheory Filter Set
open scoped ENNReal Classical

open private exchangeFibresFin exchangeFibresFin_species exchangeJoinSector_apply_equiv
  from BoseEinstein.ExchangeFillingFockReblockingWave
open private measurable_exchangeAssignmentInjection from BoseEinstein.ExchangeFillingSpeciesDisintegrationWave
open private measurePreserving_exchangeFillingNativeOfTagged_pi from BoseEinstein.ExchangeFillingNativeOccupationWave

noncomputable section

variable {ι C : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (o : Torus L) (p : Torus M)

local instance NativePlateauOccupationOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations (Option Bool) n) := Fintype.ofFinite _
local notation "Species" => exchangeFillingOutputTorus L M
local notation "SpeciesVolume" => exchangeFillingOutputSpeciesVolume L M
local notation "OutputVolume" => Measure.pi fun _ : ι ↦
  exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M) (volume : Measure (Torus M))
local notation "InputVolume" => Measure.pi fun _ : ι ↦ localExchangeSumVolume L M

/-- In the grouped coordinates, the retained auxiliary component alone reads the subcells. -/
def exchangeFillingOccupationAuxiliaryPlateauTest
    (Q : C → Set (Fin 3 → ℝ)) (test : (C → ℕ) → ℝ)
    (k : ExchangeOccupations (Option Bool) (Fintype.card ι)) (x : ExchangeSectorPositions Species k.val) : ℝ :=
  test (fun c ↦ ∑ i : Fin (k.val (some true)), if localExchangeLift M p (x (some true) i) ∈ Q c then 1 else 0)

set_option maxHeartbeats 2750000 in
theorem exchangeFillingNative_reblock_auxiliaryPlateauTest_expectation
    (Q : C → Set (Fin 3 → ℝ)) (test : (C → ℕ) → ℝ) (V : Lp ℂ 2 OutputVolume)
    (hSym : ∀ σ : Equiv.Perm ι, ∀ᵐ x ∂OutputVolume, V (x ∘ σ) = V x)
    (hMeas : Measurable (exchangeNativePlateauOutputTest (L := L) (ι := ι) p Q test))
    {D : ℝ} (h₀ : ∀ x : ι → ExchangeFillingChartPoint L M M, 0 ≤ exchangeNativePlateauOutputTest p Q test x)
    (hD : ∀ x : ι → ExchangeFillingChartPoint L M M, exchangeNativePlateauOutputTest p Q test x ≤ D) :
    let W := exchangeFillingNativeTagging L M V
    let hW := exchangeFillingNativeTagging_preserves_symmetry L M V hSym
    let A := exchangeFillingAssignmentIsometry SpeciesVolume W
    let hA := exchangeFillingAssignmentIsometry_mem_bosonic SpeciesVolume W hW
    let R := exchangeBosonicReblock SpeciesVolume ⟨A, hA⟩
    (∑ k : ExchangeOccupations (Option Bool) (Fintype.card ι),
      ∫ x, exchangeFillingOccupationAuxiliaryPlateauTest (L := L) p Q test k x * ‖(R k).val x‖ ^ 2
        ∂exchangeSectorMeasure SpeciesVolume k.val) =
      ∫ x, exchangeNativePlateauOutputTest p Q test x * ‖V x‖ ^ 2 ∂OutputVolume := by
  intro W hW A hA R
  let F (x : ι → Σ s, Species s) := fun i ↦ exchangeFillingNativeOfTagged L M (x i)
  let c := exchangeNativePlateauOutputTest (L := L) (ι := ι) p Q test ∘ F
  let cA (a : ι → Option Bool) (x : ExchangeAssignmentPositions Species a) := c (exchangeAssignmentInjection a x)
  let cR := exchangeFillingOccupationAuxiliaryPlateauTest (L := L) (ι := ι) p Q test
  have hm := measurePreserving_exchangeFillingNativeOfTagged_pi (ι := ι) L M
  have hc : Measurable c := hMeas.comp hm.measurable
  have hcA (a : ι → Option Bool) : Measurable (cA a) := hc.comp (measurable_exchangeAssignmentInjection a)
  have hRel (a b : ι → Option Bool) (σ : Equiv.Perm ι) (hσ : b ∘ σ = a) (x : ExchangeAssignmentPositions Species b) :
      cA a (exchangeRelabelPositions a b σ hσ x) = cA b x := by
    have hTag (i : ι) : exchangeAssignmentInjection a (exchangeRelabelPositions a b σ hσ x) i =
        exchangeAssignmentInjection b x (σ i) := by
      apply Sigma.ext (congrFun hσ i).symm
      change HEq (exchangeRelabelPositions a b σ hσ x i) (x (σ i))
      rw [exchangeRelabelPositions, eqRec_eq_cast]
      exact cast_heq _ _
    unfold cA c
    simp only [Function.comp_apply, exchangeNativePlateauOutputTest, F]
    apply congrArg test
    funext cell
    simp_rw [hTag]
    exact Equiv.sum_comp σ (fun i ↦ exchangeNativePlateauAuxiliaryFeature (L := L) p Q
      (exchangeFillingNativeOfTagged L M (exchangeAssignmentInjection b x i)) cell)
  have hGroup (a : ι → Option Bool) (k : ExchangeOccupations (Option Bool) (Fintype.card ι))
      (ha : exchangeOccupation a = k) (x : ExchangeSectorPositions Species k.val) :
      cA a (exchangeJoinSector a k ha x) = cR k x := by
    let e := exchangeFibresFin a k ha
    have hTag (j : Σ s, Fin (k.val s)) :
        exchangeAssignmentInjection a (exchangeJoinSector a k ha x) (e j) = ⟨j.1, x j.1 j.2⟩ := by
      apply Sigma.ext (exchangeFibresFin_species a k ha j)
      change HEq (exchangeJoinSector a k ha x (e j)) (x j.1 j.2)
      rw [exchangeJoinSector_apply_equiv, eqRec_eq_cast]
      exact cast_heq _ _
    unfold cA c cR
    simp only [Function.comp_apply, exchangeNativePlateauOutputTest, F, exchangeFillingOccupationAuxiliaryPlateauTest]
    apply congrArg test
    funext cell
    calc
      _ = ∑ j : Σ s, Fin (k.val s), exchangeNativePlateauAuxiliaryFeature (L := L) p Q
          (exchangeFillingNativeOfTagged L M ⟨j.1, x j.1 j.2⟩) cell := by
        rw [← Equiv.sum_comp e]
        simp_rw [hTag]
      _ = _ := by
        rw [Fintype.sum_sigma, Fintype.sum_option, Fintype.sum_bool]
        simp only [exchangeFillingNativeOfTagged, exchangeNativePlateauAuxiliaryFeature, Finset.sum_const_zero, zero_add, add_zero]
  have hRead := exchangeBosonicReblock_positionTest_expectation SpeciesVolume ⟨A, hA⟩ cA hcA cR hRel hGroup
  have hARead := exchangeFillingAssignmentIsometry_positionTest_expectation SpeciesVolume W c hc (fun x ↦ h₀ (F x))
    (fun x ↦ hD (F x))
  refine hRead.trans (hARead.trans ?_)
  have hW := Lp.coeFn_compMeasurePreserving V hm
  change W =ᵐ[_] (fun x ↦ V (F x)) at hW
  calc
    _ = ∫ x, c x * ‖V (F x)‖ ^ 2 ∂(Measure.pi fun _ : ι ↦ exchangeSpeciesSumMeasure SpeciesVolume) := by
      apply integral_congr_ae
      filter_upwards [hW] with x hx
      rw [hx]
    _ = _ := by
      let g (x : ι → ExchangeFillingChartPoint L M M) := exchangeNativePlateauOutputTest p Q test x * ‖V x‖ ^ 2
      have hg : Measurable g := hMeas.mul ((Lp.stronglyMeasurable V).measurable.norm.pow_const 2)
      have hMeasure := congrArg (fun ν : Measure (ι → ExchangeFillingChartPoint L M M) ↦ ∫ x, g x ∂ν) hm.map_eq
      exact (integral_map hm.measurable.aemeasurable hg.aestronglyMeasurable).symm.trans hMeasure

set_option maxHeartbeats 2900000 in
/-- Physical plateau tests pass through native screening and rotation to the actual
auxiliary occupation components, with the complete orbit normalization. -/
theorem exchangeFillingNativeOccupation_plateau_expectation
    {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (θ : ι → (ι → Torus L ⊕ Torus M) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (hEqv : ∀ (σ : Equiv.Perm ι) x a, θ a (x ∘ σ) = θ (σ a) x)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ) (hSupport : Function.support φ ⊆ localHalfOpenCube 0 H)
    (Q : C → Set (Fin 3 → ℝ)) (hPlateau : ∀ c z, z ∈ Q c → φ z = Real.pi / 2)
    (test : (C → ℕ) → ℝ) (order : List ι) (hOrder : order.Nodup) (hAll : ∀ i, i ∈ order)
    (hPerm : ∀ σ : Equiv.Perm ι, (order.map σ).Perm order)
    (hIn : MemLp (fun x ↦ (exchangeNativePlateauInputTest o Q test x : ℂ)) ∞ InputVolume)
    (hOut : Measurable (exchangeNativePlateauOutputTest (L := L) (ι := ι) p Q test))
    {D : ℝ} (h₀ : ∀ x : ι → ExchangeFillingChartPoint L M M, 0 ≤ exchangeNativePlateauOutputTest p Q test x)
    (hD : ∀ x : ι → ExchangeFillingChartPoint L M M, exchangeNativePlateauOutputTest p Q test x ≤ D)
    (u : Lp ℂ 2 InputVolume) (hSym : ∀ σ : Equiv.Perm ι, ∀ᵐ x ∂InputVolume, u (x ∘ σ) = u x) :
    let R := exchangeFillingNativeOccupation L M o p hL hM θ hθ hPhysical hEqv φ hφ hSupport order hPerm u hSym
    (∑ k : ExchangeOccupations (Option Bool) (Fintype.card ι),
      ∫ x, exchangeFillingOccupationAuxiliaryPlateauTest (L := L) p Q test k x * ‖(R k).val x‖ ^ 2
        ∂exchangeSectorMeasure SpeciesVolume k.val) =
      ∫ x, exchangeNativePlateauInputTest o Q test x * ‖u x‖ ^ 2 ∂InputVolume := by
  intro R
  let V := exchangeFillingNativeJointRotation o p hL hM θ hθ hPhysical φ hφ hSupport order u
  have hV := exchangeFillingNativeJointRotation_preserves_symmetry o p hL hM θ hθ hPhysical hEqv
    φ hφ hSupport order hPerm u hSym
  have hOutLp : MemLp (fun x ↦ (exchangeNativePlateauOutputTest p Q test x : ℂ)) ∞ OutputVolume := by
    apply memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp hOut).aestronglyMeasurable D
    refine Eventually.of_forall fun x ↦ ?_
    change ‖(exchangeNativePlateauOutputTest p Q test x : ℂ)‖ ≤ D
    rw [Complex.norm_real, Real.norm_of_nonneg (h₀ x)]
    exact hD x
  have hOccup := exchangeFillingNative_reblock_auxiliaryPlateauTest_expectation p Q test V hV hOut h₀ hD
  exact hOccup.trans (exchangeFillingNativeJointRotation_plateau_expectation o p hL hM θ hθ hPhysical φ hφ
    hSupport Q hPlateau test order hOrder hAll hIn hOutLp u)

end
end BoseEinstein
