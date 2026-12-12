import BoseEinstein.WarmTransportEndpointFlatnessGaussian
import BoseEinstein.WarmTransportDeletionDensityBranch

/-! Uniform inverse-volume envelopes for the actual paired warm endpoint unary. -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option maxHeartbeats 1300000 in
/-- An admissible set of volume comparable to a fine site supplies the
normalizer of the actual paired endpoint density. -/
theorem deletionTerminalPairedSummand_normalized_le
    (L : SideLength) (K : Fin 2 → Torus L → ℝ≥0∞) (hK : ∀ d, Measurable (K d))
    (A G : Set (Torus L)) (hA : MeasurableSet A) (hG : MeasurableSet G) (hGA : G ⊆ A)
    {r C c v₀ : ℝ} (hr : 0 < r) (hC : 0 < C) (hc : 0 < c) (hv₀ : 0 < v₀)
    (hVol : v₀ * r ^ 3 ≤ (volume : Measure (Torus L)).real G)
    (hUpper : ∀ d x, K d x ≤ ENNReal.ofReal (C / r ^ 3))
    (hLower : ∀ d x, x ∈ G → ENNReal.ofReal (c / r ^ 3) ≤ K d x) :
    let f := deletionTerminalPairedSummand L A K
    Integrable f volume ∧ 0 < ∫ x, f x ∧
      ∀ x, deletionNormalizedDensity volume f x ≤ (C ^ 2 / (v₀ * c ^ 2)) / r ^ 3 := by
  intro f
  have hF₀ (x : Torus L) : 0 ≤ f x := indicator_nonneg (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) x
  have hMeas : Measurable f := (Finset.measurable_prod Finset.univ (fun d _ ↦ (hK d).ennreal_toReal)).indicator hA
  have hFinite (d : Fin 2) (x : Torus L) : K d x ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hUpper d x)
  have hProd (M : ℝ) : (∏ _ : Fin 2, M) = M ^ 2 := by rw [Fin.prod_univ_two, pow_two]
  have hTop (x : Torus L) : f x ≤ (C / r ^ 3) ^ 2 := by
    have h := indicator_le_self' (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) x
      (s := A) (f := fun x ↦ ∏ d : Fin 2, (K d x).toReal)
    refine h.trans ?_
    rw [← hProd (C / r ^ 3)]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun d _ ↦ ?_
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hUpper d x)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hf : Integrable f volume := (integrable_const ((C / r ^ 3) ^ 2)).mono' hMeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (hF₀ x)).symm ▸ hTop x)
  have hBottom (x : Torus L) (hx : x ∈ G) : (c / r ^ 3) ^ 2 ≤ f x := by
    change _ ≤ A.indicator (fun x ↦ ∏ d, (K d x).toReal) x
    rw [indicator_of_mem (hGA hx), ← hProd (c / r ^ 3)]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun d _ ↦
      (ENNReal.toReal_ofReal (show 0 ≤ c / r ^ 3 by positivity)).symm.trans_le
        (ENNReal.toReal_mono (hFinite d x) (hLower d x hx))
  have hMass : v₀ * c ^ 2 / r ^ 3 ≤ ∫ x, f x := by
    calc
      _ = (v₀ * r ^ 3) * (c / r ^ 3) ^ 2 := by field_simp
      _ ≤ (volume : Measure (Torus L)).real G * (c / r ^ 3) ^ 2 := mul_le_mul_of_nonneg_right hVol (by positivity)
      _ = ∫ _ : Torus L in G, (c / r ^ 3) ^ 2 := by simp [smul_eq_mul]
      _ ≤ ∫ x in G, f x := setIntegral_mono_on (integrable_const _).integrableOn hf.integrableOn hG hBottom
      _ ≤ ∫ x, f x := setIntegral_le_integral hf (Filter.Eventually.of_forall hF₀)
  refine ⟨hf, (by positivity : 0 < v₀ * c ^ 2 / r ^ 3).trans_le hMass, ?_⟩
  intro x
  change f x / (∫ y, f y) ≤ _
  calc
    _ ≤ (C / r ^ 3) ^ 2 / (v₀ * c ^ 2 / r ^ 3) := div_le_div₀ (by positivity) (hTop x) (by positivity) hMass
    _ = _ := by field_simp

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "X" => Torus b.side
local notation "τ" => s.armDuration.val
local notation "anchor" => s.rootRecordAnchor t
local notation "K" => s.warmTransportRootArmKernel t v r reg clearance cap visitors fill
local notation "F" => s.warmRootFixedUnaryWeight t v r reg clearance cap visitors fill

set_option maxHeartbeats 1300000 in
/-- The normalized physical two-arm unary inherits a common inverse-site
bound from the heat scale and its positive fraction of the direct winding. -/
theorem exists_warmRootFixedUnaryEnvelope {a b₀ η v₀ : ℝ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hη : 0 < η) (hv₀ : 0 < v₀) :
    ∃ M > 0, 0 < r → a * r ^ 2 ≤ τ → τ ≤ b₀ * r ^ 2 → τ ≤ b.side.val ^ 2 →
      ∀ (z : Z) (fixed : Finset s.Active) (G : Set X), MeasurableSet G →
        G ⊆ deletionRetainedFixedAllowed b.side fixed (s.openRootDeletionCenter t z) clearance →
        v₀ * r ^ 3 ≤ (volume : Measure X).real G →
        (∀ d x, x ∈ G → torusDistance b.side (anchor d z) x ≤ 4 * r ∧
          ENNReal.ofReal η * deletionArmDirectGaussian τ (torusLocalPosition b.side (anchor d z) x) ≤ K z d x) →
        Integrable (F fixed z) volume ∧ 0 < ∫ x, F fixed z x ∧
          ∀ x, deletionNormalizedDensity volume (F fixed z) x ≤ M / r ^ 3 := by
  obtain ⟨c, C, hc, hC, hScale⟩ := exists_deletionArmKernel_scale_bounds ha hb₀ hη
  refine ⟨C ^ 2 / (v₀ * c ^ 2), by positivity, ?_⟩
  intro hr hTime hTime' hSide z fixed G hG hA hVol hLow
  have hKB (d : Fin 2) := hScale b.side hr hTime hTime' hSide (anchor d z) G (K z d)
    (s.warmTransportRootArmKernel_le_free t v r reg clearance cap visitors fill z d)
    (fun x hx _ ↦ by
      let a := torusLocalPosition b.side (anchor d z) x
      refine ⟨a, ?_, (hLow d x hx).2⟩
      have hNorm := norm_torusLocalPosition b.side (anchor d z) x
      change ‖a‖ = _ at hNorm
      rw [EuclideanSpace.norm_eq] at hNorm
      simp only [Real.norm_eq_abs, sq_abs] at hNorm
      rw [← hNorm, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))])
  let A := deletionRetainedFixedAllowed b.side fixed (s.openRootDeletionCenter t z) clearance
  have hEq : F fixed z = deletionTerminalPairedSummand b.side A (K z) := by
    funext x
    change A.indicator (fun y ↦ (K z 0 y * K z 1 y).toReal) x = A.indicator (fun y ↦ ∏ d, (K z d y).toReal) x
    apply congrArg (fun f : X → ℝ ↦ A.indicator f x)
    funext y
    rw [Fin.prod_univ_two, ENNReal.toReal_mul]
  rw [hEq]
  exact deletionTerminalPairedSummand_normalized_le b.side (K z)
    (s.measurable_warmTerminalRootArmKernel_at t v r reg clearance cap visitors fill z) A G
    (measurableSet_deletionRetainedFixedAllowed b.side fixed _ _) hG hA hr hC hc hv₀ hVol
    (fun d ↦ (hKB d).1) (fun d x hx ↦ (hKB d).2 x hx (hLow d x hx).1)

end OpenArmWholePeriodStitch
end
end BoseEinstein
