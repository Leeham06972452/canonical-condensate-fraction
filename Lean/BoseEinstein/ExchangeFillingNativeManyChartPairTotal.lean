import BoseEinstein.ExchangeFillingNativeManyChartOccupationPairs
import BoseEinstein.ExchangeFillingNativeManyChartInteractions
import BoseEinstein.ExchangeFillingNativeUpperPairEnergy

/-! Summed bounded interaction balance in the true simultaneous lower occupation state. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

open private boundedTorusPairWeight measurable_boundedTorusPairWeight from BoseEinstein.ExchangeFillingNativeManyChartInteractions
open private integral_exchangeFilling_weighted_norm_sq_ofReal from BoseEinstein.ExchangeFillingNativeUpperPairEnergy

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) {m : ℕ}

local notation "S" => Option (C × Bool)
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "Idx" => Fin (m + 1)
local notation "ν" => Measure.pi (fun _ : Idx ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : Idx ↦ pointVolume C L M)
local notation "Occ" => ExchangeOccupations S (Fintype.card Idx)
local notation "SpeciesVolume" => outputSpeciesVolume L M (C := C)

local instance manyChartPairTotalFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
/-- Summing the genuine lower bounded pair contraction gives the exact
interaction inequality on the actual physical and auxiliary occupation blocks. -/
theorem integral_lowerOccupations_orderedInteraction_le {H K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalLower H K) (v : BoundedRepulsion) (hd : v.range ≤ K / 2) (hdr : v.range ≤ 2 * r)
    (u : Lp ℂ 2 ν) (U : (Idx → InputPoint) → ℂ) (hU : Measurable U) (hRep : u =ᵐ[ν] U)
    (hSym : ∀ (σ : Equiv.Perm Idx) x, U (x ∘ σ) = U x) (n : ℕ)
    (hNum : ∀ x, localExchangePhysicalCount (inputPhysicalTag ∘ x) ≠ n → U x = 0) :
    let wL := boundedTorusPairWeight v L
    let wM := boundedTorusPairWeight v M
    let O := F.lowerOccupations H K r u U hU hRep hSym
    (∑ k : Occ, ∫ x, occupationOrderedLivePairEnergy wL wM k x * ‖(O k).val x‖ ^ 2
        ∂exchangeSectorMeasure SpeciesVolume k.val) ≤
      ∫ x, nativeOrderedLivePairEnergy wL wM (tagRoute false ∘ x) * ‖u x‖ ^ 2 ∂ν := by
  intro wL wM O
  let θ := F.lowerScreenAngle (ι := Idx) H K r
  have hθ (a : Idx) : Measurable (θ a) := F.measurable_lowerScreenAngle H K r a
  let V := F.jointIsometry θ hθ (F.lowerScreenAngle_physical_zero H K r) u
  have hJ := F.jointIsometry_ae θ hθ (F.lowerScreenAngle_physical_zero H K r) u U hU hRep
  let W := livePairWeight (C := C) wL wM
  obtain ⟨D₁, h₁, hL⟩ := v.periodize_bounded L
  obtain ⟨D₂, h₂, hM⟩ := v.periodize_bounded M
  let D := max D₁ D₂
  have hD : 0 ≤ D := h₁.trans (le_max_left _ _)
  have hWL (x y : Torus L) : (wL x y).toReal ≤ D := by
    rw [show (wL x y).toReal = v.periodize L (x - y) from ENNReal.toReal_ofReal (v.periodize_nonneg _ _)]
    exact (hL _).trans (le_max_left _ _)
  have hWM (x y : Torus M) : (wM x y).toReal ≤ D := by
    rw [show (wM x y).toReal = v.periodize M (x - y) from ENNReal.toReal_ofReal (v.periodize_nonneg _ _)]
    exact (hM _).trans (le_max_right _ _)
  have hTrace := F.integral_jointOccupations_orderedLivePairEnergy θ hθ (F.lowerScreenAngle_physical_zero H K r)
    (F.lowerScreenAngle_relabel H K r) u U hU hRep hSym wL wM (measurable_boundedTorusPairWeight v L)
    (measurable_boundedTorusPairWeight v M) hD hWL hWM
  change (∑ k : Occ, ∫ x, occupationOrderedLivePairEnergy wL wM k x * ‖(O k).val x‖ ^ 2
      ∂exchangeSectorMeasure SpeciesVolume k.val) ≤ _
  refine hTrace.trans_le ?_
  have hIntV : (∫ z, nativeOrderedLivePairEnergy wL wM z * ‖V z‖ ^ 2 ∂μ) =
      ∫ z, nativeOrderedLivePairEnergy wL wM z * ‖F.jointValue θ U z‖ ^ 2 ∂μ :=
    integral_congr_ae (hJ.mono fun z hz ↦ by change V z = _ at hz; dsimp only; rw [hz])
  rw [← hIntV]
  have hWT : Measurable (Function.uncurry W) := measurable_livePairWeight wL wM
    (measurable_boundedTorusPairWeight v L) (measurable_boundedTorusPairWeight v M)
  have hWB (x y : Point) : (W x y).toReal ≤ D := by
    rcases x with (x | ⟨c, (_ | _), x⟩) <;> rcases y with (y | ⟨e, (_ | _), y⟩) <;> try exact hD
    · exact hWL x y
    · by_cases h : c = e <;> simp [W, livePairWeight, h, hD, hWM]
  have hWF (x y : Point) : W x y ≠ ⊤ := by
    rcases x with (x | ⟨c, (_ | _), x⟩) <;> rcases y with (y | ⟨e, (_ | _), y⟩) <;>
      try exact ENNReal.zero_ne_top
    · exact ENNReal.ofReal_ne_top
    · by_cases h : c = e <;> simp [W, livePairWeight, h, wM, boundedTorusPairWeight]
  have hTag : Measurable (tagRoute false : InputPoint → Point) := Measurable.sumElim measurable_inl
    (measurable_inr.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  let f (a b : Idx) (z : Idx → Point) := if a = b then (0 : ℝ) else (W (z a) (z b)).toReal
  let g (a b : Idx) (x : Idx → InputPoint) := f a b (tagRoute false ∘ x)
  have hf (a b : Idx) : Measurable (f a b) := by
    by_cases h : a = b
    · simp [f, h]
    · simp only [f, h, ite_false]
      have hEval : Measurable (fun z : Idx → Point ↦ (z a, z b)) := (measurable_pi_apply a).prodMk (measurable_pi_apply b)
      exact ENNReal.measurable_toReal.comp (hWT.comp hEval)
  have hg (a b : Idx) : Measurable (g a b) := (hf a b).comp
    (Measurable.of_eval fun i ↦ hTag.comp (measurable_pi_apply i))
  have hf₀ (a b : Idx) (z : Idx → Point) : 0 ≤ f a b z := by unfold f; split <;> positivity
  have hfD (a b : Idx) (z : Idx → Point) : f a b z ≤ D := by unfold f; split <;> first | exact hD | exact hWB _ _
  have hFi (a b : Idx) : Integrable (fun z ↦ f a b z * ‖V z‖ ^ 2) μ :=
    integrable_weighted_norm_sq _ (hf a b) (hf₀ a b) (hfD a b) V
  have hGi (a b : Idx) : Integrable (fun x ↦ g a b x * ‖u x‖ ^ 2) ν :=
    integrable_weighted_norm_sq _ (hg a b) (fun x ↦ hf₀ a b (tagRoute false ∘ x))
      (fun x ↦ hfD a b (tagRoute false ∘ x)) u
  have hPair (a b : Idx) : (∫ z, f a b z * ‖V z‖ ^ 2 ∂μ) ≤ ∫ x, g a b x * ‖u x‖ ^ 2 ∂ν := by
    by_cases hEq : a = b
    · simp [f, g, hEq]
    have hLe := F.lintegral_canonicalLower_joint_boundedPair_le hK hr hF v hd hdr hEq (List.finRange (m + 1))
      (List.nodup_finRange _) (List.mem_finRange a) (List.mem_finRange b) U hU n hNum
    have hG₀ : 0 ≤ ∫ x, g a b x * ‖u x‖ ^ 2 ∂ν :=
      integral_nonneg fun x ↦ mul_nonneg (hf₀ a b (tagRoute false ∘ x)) (sq_nonneg _)
    apply (ENNReal.ofReal_le_ofReal_iff hG₀).mp
    rw [integral_exchangeFilling_weighted_norm_sq_ofReal _ (hf a b) (hf₀ a b) (hfD a b) V,
      integral_exchangeFilling_weighted_norm_sq_ofReal _ (hg a b) (fun x ↦ hf₀ a b (tagRoute false ∘ x))
        (fun x ↦ hfD a b (tagRoute false ∘ x)) u]
    have hOut (z : Idx → Point) : ENNReal.ofReal (f a b z) = W (z a) (z b) := by
      simpa only [f, hEq, ite_false] using ENNReal.ofReal_toReal (hWF (z a) (z b))
    have hIn (x : Idx → InputPoint) : ENNReal.ofReal (g a b x) = inputLivePairWeight wL wM (x a) (x b) :=
      hOut (tagRoute false ∘ x)
    simp_rw [hOut, hIn]
    have hKV : (∫⁻ z, ENNReal.ofReal (‖V z‖ ^ 2) * W (z a) (z b) ∂μ) =
        ∫⁻ z, ENNReal.ofReal (‖F.jointValue θ U z‖ ^ 2) * W (z a) (z b) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hJ] with z hz
      rw [show V z = _ from hz]
    have hKU : (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) * inputLivePairWeight wL wM (x a) (x b) ∂ν) =
        ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * inputLivePairWeight wL wM (x a) (x b) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hRep] with x hx
      rw [hx]
    rw [hKV, hKU]
    exact hLe
  change (∫ z, (∑ a, ∑ b, f a b z) * ‖V z‖ ^ 2 ∂μ) ≤ ∫ x, (∑ a, ∑ b, g a b x) * ‖u x‖ ^ 2 ∂ν
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun a _ ↦ integrable_finsetSum _ (fun b _ ↦ hFi a b)),
    integral_finsetSum _ (fun a _ ↦ integrable_finsetSum _ (fun b _ ↦ hGi a b))]
  apply Finset.sum_le_sum
  intro a _
  rw [integral_finsetSum _ (fun b _ ↦ hFi a b), integral_finsetSum _ (fun b _ ↦ hGi a b)]
  exact Finset.sum_le_sum fun b _ ↦ hPair a b

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
