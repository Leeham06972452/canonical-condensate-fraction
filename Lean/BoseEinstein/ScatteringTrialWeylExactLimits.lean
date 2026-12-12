import BoseEinstein.ScatteringTrialWeylGlobalLimit
import BoseEinstein.ScatteringTrialHardSphereSmoothCosts

/-!
# Global hard-sphere and bounded cutoff limits

Uniform bounds on the smoothed radial derivatives permit summation of
the exact limiting form-column energies using the third number moment
of the displaced thermal position process.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology ENNReal
open private eventually_hardSphereTrialApprox_periodicGradient_bound from BoseEinstein.ScatteringTrialHardSphereSmoothCosts

noncomputable section

variable {L : SideLength} {β m D : ℝ}

private theorem exists_cubic_energyEnvelope (hβ : 0 < β) (hm : 0 < m)
    (v : Interaction) (f : ℕ → ScatteringTrialProfile L) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hGradient : ∀ᶠ k in atTop, ∀ x, (f k).pairGradient x ≤ A)
    (hPotential : ∀ x, v.scatteringTrialPairPotential L x ≤ B)
    (hFits : ∀ w, v = .bounded w → w.range < L.val / 2)
    (hNumber : (∫⁻ x : CoherentPositionConfiguration (Torus L), ENNReal.ofReal ((x.1 : ℝ) ^ 3)
      ∂weylDisplacedThermalPosition L hβ hm D) ≠ ⊤) :
    ∃ F : CoherentPositionConfiguration (Torus L) → ℝ, Measurable F ∧ (∀ x, 0 ≤ F x) ∧
      (∫⁻ x, ENNReal.ofReal (F x) ∂weylDisplacedThermalPosition L hβ hm D) ≠ ⊤ ∧
      ∀ᶠ k in atTop, ∀ (x : CoherentPositionConfiguration (Torus L)), (f k).localEnergyCost v 1 x.1 x.2 ≤ F x := by
  let C := 2 * A ^ 2 + B / 2
  let q (x : CoherentPositionConfiguration (Torus L)) := (x.1 : ℝ) ^ 3
  let F (x : CoherentPositionConfiguration (Torus L)) := C * q x
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hMeas : Measurable q := measurable_coherentPosition_of_sectors (fun n ↦ by
    change Measurable (fun _ : Fin n → Torus L ↦ (n : ℝ) ^ 3)
    exact measurable_const)
  refine ⟨F, hMeas.const_mul C, (fun x ↦ mul_nonneg hC (pow_nonneg (Nat.cast_nonneg x.1) _)), ?_, ?_⟩
  · dsimp only [F]
    simp_rw [ENNReal.ofReal_mul hC]
    rw [lintegral_const_mul _ hMeas.ennreal_ofReal]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNumber
  · filter_upwards [hGradient] with k hk x
    exact (f k).localEnergyCost_le_count_cubed v hA hB hk hPotential hFits x.1 x.2

set_option maxHeartbeats 1500000 in
/-- All hard-sphere trial columns at the exact physical cutoff are form
vectors, and their energy trace is the limit of the smooth energy traces. -/
theorem exists_hardSphereScatteringWeyl_energyTrace_limit (hβ : 0 < β) (hm : 0 < m)
    (a : {t : ℝ // 0 < t}) {R : ℝ} (haR : a.val < R) (hR : R < L.val / 2)
    (hNumber : (∫⁻ x : CoherentPositionConfiguration (Torus L), ENNReal.ofReal ((x.1 : ℝ) ^ 3)
      ∂weylDisplacedThermalPosition L hβ hm D) ≠ ⊤) :
    let f := hardSphereScatteringTrialApproxProfile L a.property haR hR
    let hAdmiss := hardSphereScatteringTrialApproxProfile_admissible_exact L a haR hR
    ∃ u : (p : ℕ × (ℕ × ExcitedOccupation)) → hilbertFormDomain ⟨p.1, L⟩ (.hardSphere a),
      (∀ p, ((formEmbedding ⟨p.1, L⟩ (.hardSphere a) (u p)).val : Configuration ⟨p.1, L⟩ → ℂ) =ᵐ[volume]
        fun X ↦ scatteringTrialFactor (scatteringTrialPeriodicPair L (hardSphereScatteringProfile a.val R)) X •
          (weylScatteringReferenceColumn L β m D p.1 p.2).val X) ∧
      Tendsto (fun k ↦ ∑' p, weylScatteringFilteredColumnEnergy (f k) (.hardSphere a) (hAdmiss k) β m D p) atTop
        (𝓝 (∑' p, quadraticEnergy ⟨p.1, L⟩ (.hardSphere a) (hilbertJetEquiv ⟨p.1, L⟩ (u p).val))) := by
  intro f hAdmiss
  let A := 2 * ((a.val / a.val ^ 2) / (1 - a.val / R))
  have hDen : 0 < 1 - a.val / R := sub_pos.2 ((div_lt_one (a.property.trans haR)).2 haR)
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (div_nonneg (div_nonneg a.property.le (sq_nonneg _)) hDen.le)
  have hGradient : ∀ᶠ k in atTop, ∀ x, (f k).pairGradient x ≤ A := by
    filter_upwards [eventually_hardSphereTrialApprox_periodicGradient_bound L a.property haR hR] with k hk x
    change scatteringTrialPeriodicGradient L (hardSphereTrialRadialApprox a.val R k) x ≤ A
    exact (le_abs_self _).trans (hk x)
  obtain ⟨F, hF, hF₀, hFin, hBound⟩ := exists_cubic_energyEnvelope hβ hm (.hardSphere a) f hA
    (B := 0) le_rfl hGradient (fun _ ↦ le_rfl) (fun _ h ↦ nomatch h) hNumber
  exact exists_weylScatteringFilteredColumnEnergy_limit hβ hm (.hardSphere a) f hAdmiss
    (fun _ X ↦ scatteringTrialFactor (scatteringTrialPeriodicPair L (hardSphereScatteringProfile a.val R)) X)
    (exists_hardSphereScatteringTrialApprox_exact_occupationForm_limit L a haR hR) hF hF₀ hFin hBound

set_option maxHeartbeats 1500000 in
/-- The bounded repulsion has the same global form-trace convergence,
with its own exact normalized regular-solution cutoff. -/
theorem exists_boundedScatteringWeyl_energyTrace_limit (hβ : 0 < β) (hm : 0 < m)
    (w : BoundedRepulsion) {C R : ℝ} (hV : ∀ t, w.radialValue t ∈ Icc (0 : ℝ) C)
    (hwR : w.range ≤ R) (hR : R < L.val / 2)
    (hNumber : (∫⁻ x : CoherentPositionConfiguration (Torus L), ENNReal.ofReal ((x.1 : ℝ) ^ 3)
      ∂weylDisplacedThermalPosition L hβ hm D) ≠ ⊤) :
    let f := boundedScatteringTrialApproxProfile L w.measurable_radialValue hV (w.range_pos.trans_le hwR) hR
    ∃ u : (p : ℕ × (ℕ × ExcitedOccupation)) → hilbertFormDomain ⟨p.1, L⟩ (.bounded w),
      (∀ p, ((formEmbedding ⟨p.1, L⟩ (.bounded w) (u p)).val : Configuration ⟨p.1, L⟩ → ℂ) =ᵐ[volume]
        fun X ↦ scatteringTrialFactor (scatteringTrialPeriodicPair L (boundedScatteringRadialCutoff w.radialValue R)) X •
          (weylScatteringReferenceColumn L β m D p.1 p.2).val X) ∧
      Tendsto (fun k ↦ ∑' p, weylScatteringFilteredColumnEnergy (f k) (.bounded w) trivial β m D p) atTop
        (𝓝 (∑' p, quadraticEnergy ⟨p.1, L⟩ (.bounded w) (hilbertJetEquiv ⟨p.1, L⟩ (u p).val))) := by
  intro f
  let hPos := w.range_pos.trans_le hwR
  obtain ⟨A, hA, hGrad⟩ := exists_boundedScatteringTrialRadialApprox_deriv_bound w.measurable_radialValue hV hPos
  obtain ⟨B, hB, hPotential⟩ := w.periodize_bounded L
  have hGradient : ∀ᶠ k in atTop, ∀ x, (f k).pairGradient x ≤ A := Eventually.of_forall fun k x ↦ by
    change scatteringTrialPeriodicGradient L (boundedScatteringTrialRadialApprox w.measurable_radialValue hV hPos k) x ≤ A
    rw [boundedScatteringTrialApprox_periodicGradient L w.measurable_radialValue hV hPos hR]
    exact (le_abs_self _).trans (hGrad k _)
  have hFits (w' : BoundedRepulsion) (he : Interaction.bounded w = .bounded w') : w'.range < L.val / 2 := by
    cases he
    exact hwR.trans_lt hR
  obtain ⟨F, hF, hF₀, hFin, hBound⟩ := exists_cubic_energyEnvelope hβ hm (.bounded w) f hA hB hGradient hPotential hFits hNumber
  exact exists_weylScatteringFilteredColumnEnergy_limit hβ hm (.bounded w) f (fun _ ↦ trivial)
    (fun _ X ↦ scatteringTrialFactor (scatteringTrialPeriodicPair L (boundedScatteringRadialCutoff w.radialValue R)) X)
    (exists_boundedScatteringTrialApprox_occupationForm_limit L w hV hwR hR) hF hF₀ hFin hBound

end
end BoseEinstein
