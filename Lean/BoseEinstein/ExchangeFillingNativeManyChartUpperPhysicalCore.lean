import BoseEinstein.ExchangeFillingNativeManyChartInteractions
import BoseEinstein.ExchangeFillingNativeManyChartOccupationSupport
import BoseEinstein.ExchangeFillingManyChartSymmetricInputStrictCore

/-! Strict physical Dirichlet support of the actual upper multichart exchange. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private measurable_physicalPairWeight from BoseEinstein.ExchangeFillingNativeManyChartUpperPairs
open private measurable_hardCoreTorusPairWeight hardCoreTorusPairWeight_near
  from BoseEinstein.ExchangeFillingNativeManyChartInteractions

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) {m : ℕ}

local notation "S" => Option (C × Bool)
local notation "SpeciesVolume" => outputSpeciesVolume L M (C := C)
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "Label" => Fin (m + 1)
local notation "ν" => Measure.pi (fun _ : Label ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : Label ↦ pointVolume C L M)
local notation "Occ" => ExchangeOccupations S (Fintype.card Label)

set_option maxHeartbeats 1800000 in
/-- A forbidden physical output pair has zero amplitude on the actual upper
exchange. Its measured charge is exactly the original physical charge
times the two stay probabilities, hence vanishes on the original core. -/
theorem ae_upperJoint_physicalStrictCore {K r d : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalUpper K) (hRange : 3 * r ≤ K / 4) (hdr : d ≤ 2 * r)
    (U : (Label → InputPoint) → ℂ) (hU : Measurable U)
    (hCore : ∀ᵐ z ∂ν, U z = 0 ∨ ∀ i j : Label, i ≠ j →
      ∀ x y : Torus L, z i = .inl x → z j = .inl y → d < torusDistance L x y) :
    ∀ᵐ z ∂μ, F.jointValue (F.upperScreenAngle K r) U z = 0 ∨ ∀ i j : Label, i ≠ j →
      ∀ x y : Torus L, z i = .inl x → z j = .inl y → d < torusDistance L x y := by
  let θ := F.upperScreenAngle K r (ι := Label)
  let W := F.jointValue θ U
  let w := hardCoreTorusPairWeight d L
  have hw := measurable_hardCoreTorusPairWeight d L
  have hW := F.measurable_jointValue θ (F.measurable_upperScreenAngle K r) U hU
  have hPair (i j : Label) : ∀ᵐ z ∂μ, i ≠ j → ∀ x y : Torus L, z i = .inl x → z j = .inl y →
      torusDistance L x y ≤ d → W z = 0 := by
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ h ↦ (h hij).elim)
    let Q (z : Label → Point) := ENNReal.ofReal (‖W z‖ ^ 2) * physicalPairWeight w (z i) (z j)
    have hEq := F.lintegral_canonicalUpper_joint_inputPhysicalPair_eq_stay hK hr hF hRange hdr hij
      (List.finRange _) (List.nodup_finRange _) (List.mem_finRange i) (List.mem_finRange j) U hU w hw
      (hardCoreTorusPairWeight_near d L)
    have hZero : (∫⁻ z, Q z ∂μ) = 0 := by
      refine hEq.trans ((lintegral_congr_ae ?_).trans lintegral_zero)
      filter_upwards [hCore] with z hz
      rcases hz with hz | hz
      · simp [hz]
      · rcases hi : z i with x | x <;> rcases hj : z j with y | y
        · simp [inputPhysicalPairWeight, physicalStayPairWeight, physicalPairWeight, tagRoute, w,
            hardCoreTorusPairWeight, (hz i j hij x y hi hj).not_ge]
        · simp [inputPhysicalPairWeight, physicalPairWeight, tagRoute]
        · simp [inputPhysicalPairWeight, physicalPairWeight, tagRoute]
        · simp [inputPhysicalPairWeight, physicalPairWeight, tagRoute]
    have hEval : Measurable (fun z : Label → Point ↦ (z i, z j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    have hQ : Measurable Q := (ENNReal.measurable_ofReal.comp (hW.norm.pow_const 2)).mul
      ((measurable_physicalPairWeight w hw).comp hEval)
    filter_upwards [(lintegral_eq_zero_iff hQ).mp hZero] with z hz _ x y hx hy hNear
    change ENNReal.ofReal (‖W z‖ ^ 2) * physicalPairWeight w (z i) (z j) = 0 at hz
    rw [hx, hy] at hz
    have hZ : ENNReal.ofReal (‖W z‖ ^ 2) = 0 := by
      simpa [physicalPairWeight, w, hardCoreTorusPairWeight, hNear] using hz
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hZ) (sq_nonneg _)))
  filter_upwards [ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (hPair i))] with z hz
  by_cases h : W z = 0
  · exact Or.inl h
  · exact Or.inr (fun i j hij x y hx hy ↦ lt_of_not_ge (fun hNear ↦ h (hz i j hij x y hx hy hNear)))

set_option maxHeartbeats 1800000 in
/-- The actual normalized upper occupation block has the strict original
hard-sphere support in its retained physical coordinates. -/
theorem ae_upperOccupations_physicalStrictCore {K r d : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalUpper K) (hRange : 3 * r ≤ K / 4) (hdr : d ≤ 2 * r)
    (u : Lp ℂ 2 ν) (U : (Label → InputPoint) → ℂ) (hU : Measurable U)
    (hRep : u =ᵐ[ν] U) (hSym : ∀ (σ : Equiv.Perm Label) x, U (x ∘ σ) = U x)
    (hCore : ∀ᵐ z ∂ν, U z = 0 ∨ ∀ i j : Label, i ≠ j →
      ∀ x y : Torus L, z i = .inl x → z j = .inl y → d < torusDistance L x y) (k : Occ) :
    let W := F.upperOccupations K r u U hU hRep hSym k
    ∀ᵐ x ∂exchangeSectorMeasure SpeciesVolume k.val, W.val x = 0 ∨
      x none ∈ hardSphereDomain ⟨k.val none, L⟩ d := by
  intro W
  let θ := F.upperScreenAngle K r (ι := Label)
  have hRead := F.jointOccupations_ae_nativeValue θ (F.measurable_upperScreenAngle K r)
    (F.upperScreenAngle_physical_zero K r) (F.upperScreenAngle_relabel K r) u U hU hRep hSym k
  have hJoint := F.ae_upperJoint_physicalStrictCore hK hr hF hRange hdr U hU hCore
  have hPull := (quasiMeasurePreserving_occupationNativePositions k).ae hJoint
  filter_upwards [hRead, hPull] with x hx hP
  rcases hP with hP | hP
  · left
    rw [show W.val x = _ from hx, hP, mul_zero]
  · right
    apply (mem_hardSphereDomain_iff_ne ⟨k.val none, L⟩ d _).2
    intro i j hij
    obtain ⟨e, he⟩ := occupationNativePositions_apply_species k x
    exact hP (e ⟨none, i⟩) (e ⟨none, j⟩) (fun h ↦ hij ((Sigma.mk.inj_iff.mp (e.injective h)).2.eq))
      (x none i) (x none j) (he none i) (he none j)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
