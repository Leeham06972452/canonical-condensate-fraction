import BoseEinstein.WarmTransportCommonEdgeTarget
import BoseEinstein.WarmTransportUniformUnaryEnvelope
import BoseEinstein.MarkedLastAnnihilation

/-! The physical paired unary has an inverse-volume lower bound at a
permitted point, using the unit mass of an undisturbed heat factor. -/
namespace BoseEinstein

open Filter MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private integral_freeTorusHeatKernel_toReal from BoseEinstein.MarkedLastAnnihilation

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000

theorem deletionTerminalPairedSummand_normalized_ge_of_mass
    (L : SideLength) (K : Fin 2 → Torus L → ℝ≥0∞) (hK : ∀ d, Measurable (K d))
    (A : Set (Torus L)) (hA : MeasurableSet A)
    {r C c : ℝ} (hr : 0 < r) (hC : 0 < C) (hc : 0 < c)
    (hUpper : ∀ d x, K d x ≤ ENNReal.ofReal (C / r ^ 3))
    (hMass : (∫ x, (K 0 x).toReal) ≤ 1)
    (hPositive : 0 < ∫ x, deletionTerminalPairedSummand L A K x)
    (x : Torus L) (hx : x ∈ A)
    (hLower : ∀ d, ENNReal.ofReal (c / r ^ 3) ≤ K d x) :
    (c ^ 2 / C) / r ^ 3 ≤ deletionNormalizedDensity volume (deletionTerminalPairedSummand L A K) x := by
  let F := deletionTerminalPairedSummand L A K
  have hK₀ (d : Fin 2) (y : Torus L) : 0 ≤ (K d y).toReal := ENNReal.toReal_nonneg
  have hFin (d : Fin 2) (y : Torus L) : K d y ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hUpper d y)
  have hKCap (d : Fin 2) (y : Torus L) : (K d y).toReal ≤ C / r ^ 3 := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hUpper d y)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hKInt (d : Fin 2) : Integrable (fun y ↦ (K d y).toReal) volume :=
    (integrable_const (C / r ^ 3)).mono' (hK d).ennreal_toReal.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hK₀ d y)]; exact hKCap d y)
  have hF₀ (y : Torus L) : 0 ≤ F y :=
    indicator_nonneg (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) y
  have hFMeas : Measurable F :=
    (Finset.measurable_prod Finset.univ (fun d _ ↦ (hK d).ennreal_toReal)).indicator hA
  have hMono (y : Torus L) : F y ≤ (C / r ^ 3) * (K 0 y).toReal := by
    have h := indicator_le_self' (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) y
      (s := A) (f := fun y ↦ ∏ d : Fin 2, (K d y).toReal)
    refine h.trans ?_
    change (∏ d : Fin 2, (K d y).toReal) ≤ _
    rw [Fin.prod_univ_two, mul_comm]
    exact mul_le_mul_of_nonneg_right (hKCap 1 y) (hK₀ 0 y)
  have hCmpInt := (hKInt 0).const_mul (C / r ^ 3)
  have hFInt : Integrable F volume := hCmpInt.mono' hFMeas.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hF₀ y)]; exact hMono y)
  have hCap : ∫ y, F y ≤ C / r ^ 3 := by
    have h := integral_mono hFInt hCmpInt hMono
    rw [integral_const_mul] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hMass (by positivity)).trans_eq (mul_one _))
  have hFloor : (c / r ^ 3) ^ 2 ≤ F x := by
    change _ ≤ A.indicator (fun y ↦ ∏ d, (K d y).toReal) x
    rw [indicator_of_mem hx, ← show (∏ _ : Fin 2, c / r ^ 3) = (c / r ^ 3) ^ 2 by
      rw [Fin.prod_univ_two, pow_two]]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun d _ ↦
      (ENNReal.toReal_ofReal (show 0 ≤ c / r ^ 3 by positivity)).symm.trans_le
        (ENNReal.toReal_mono (hFin d x) (hLower d))
  calc
    _ = (c / r ^ 3) ^ 2 / (C / r ^ 3) := by field_simp
    _ ≤ F x / ∫ y, F y := div_le_div₀ (hF₀ x) hFloor hPositive hCap
    _ = _ := rfl

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "K" => s.warmTransportRootArmKernel t v r reg clearance cap visitors fill
local notation "F" => s.warmRootFixedUnaryWeight t v r reg clearance cap visitors fill

theorem integral_warmTransportRootArmKernel_toReal_le_one (z : Z) (d : Fin 2) :
    (∫ x, (K z d x).toReal) ≤ 1 := by
  let τ := s.armDuration.val
  let H := fun x ↦ freeTorusHeatKernel b.side τ (s.rootRecordAnchor t d z) x
  have hInt := integrable_freeTorusHeatKernel_toReal b.side s.armDuration.property (s.rootRecordAnchor t d z)
  have hDom (x : X) : (K z d x).toReal ≤ (H x).toReal :=
    ENNReal.toReal_mono (freeTorusHeatKernel_ne_top b.side s.armDuration.property _ _)
      (s.warmTransportRootArmKernel_le_free t v r reg clearance cap visitors fill z d x)
  have hKI : Integrable (fun x ↦ (K z d x).toReal) volume :=
    hInt.mono' (s.measurable_warmTerminalRootArmKernel_at t v r reg clearance cap visitors fill z d).ennreal_toReal.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hDom x)
  exact (integral_mono hKI hInt hDom).trans_eq
    (integral_freeTorusHeatKernel_toReal b.side s.armDuration.property (s.rootRecordAnchor t d z))

/-- A direct Gaussian lower at a fixed-clearance point gives the uniform
pointwise inverse-volume lower for the normalized actual unary. -/
theorem exists_warmRootFixedUnaryLower {a b₀ η : ℝ} (ha : 0 < a) (hb₀ : 0 < b₀) (hη : 0 < η) :
    ∃ c > 0, let τ := s.armDuration.val
      0 < r → a * r ^ 2 ≤ τ → τ ≤ b₀ * r ^ 2 → τ ≤ b.side.val ^ 2 →
      ∀ (z : Z) (fixed : Finset s.Active) (x : X),
      (0 < ∫ y, F fixed z y) →
      x ∈ deletionRetainedFixedAllowed b.side fixed (s.openRootDeletionCenter t z) clearance →
      (∀ d, torusDistance b.side (s.rootRecordAnchor t d z) x ≤ 4 * r ∧
        ENNReal.ofReal η * deletionArmDirectGaussian τ (torusLocalPosition b.side (s.rootRecordAnchor t d z) x) ≤ K z d x) →
      c / r ^ 3 ≤ deletionNormalizedDensity volume (F fixed z) x := by
  obtain ⟨c, C, hc, hC, hScale⟩ := exists_deletionArmKernel_scale_bounds ha hb₀ hη
  refine ⟨c ^ 2 / C, by positivity, ?_⟩
  intro τ hr hTime hTime' hSide z fixed x hPos hx hLow
  have hKB (d : Fin 2) := hScale b.side hr hTime hTime' hSide (s.rootRecordAnchor t d z) {x} (K z d)
    (s.warmTransportRootArmKernel_le_free t v r reg clearance cap visitors fill z d)
    (fun y hy _ ↦ by
      rw [mem_singleton_iff.mp hy]
      let w := torusLocalPosition b.side (s.rootRecordAnchor t d z) x
      refine ⟨w, ?_, (hLow d).2⟩
      have hNorm := norm_torusLocalPosition b.side (s.rootRecordAnchor t d z) x
      change ‖w‖ = _ at hNorm
      rw [EuclideanSpace.norm_eq] at hNorm
      simp only [Real.norm_eq_abs, sq_abs] at hNorm
      rw [← hNorm, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))])
  let A := deletionRetainedFixedAllowed b.side fixed (s.openRootDeletionCenter t z) clearance
  have hEq : F fixed z = deletionTerminalPairedSummand b.side A (K z) := by
    funext y
    change A.indicator (fun q ↦ (K z 0 q * K z 1 q).toReal) y =
      A.indicator (fun q ↦ ∏ d, (K z d q).toReal) y
    apply congrArg (fun u : X → ℝ ↦ A.indicator u y)
    funext q
    rw [Fin.prod_univ_two, ENNReal.toReal_mul]
  rw [hEq] at hPos ⊢
  exact deletionTerminalPairedSummand_normalized_ge_of_mass b.side (K z)
    (s.measurable_warmTerminalRootArmKernel_at t v r reg clearance cap visitors fill z)
    A (measurableSet_deletionRetainedFixedAllowed b.side fixed _ _) hr hC hc
    (fun d ↦ (hKB d).1) (s.integral_warmTransportRootArmKernel_toReal_le_one t v r reg clearance cap visitors fill z 0)
    hPos x hx (fun d ↦ (hKB d).2 x (mem_singleton x) (hLow d).1)

end OpenArmWholePeriodStitch
end
end BoseEinstein
