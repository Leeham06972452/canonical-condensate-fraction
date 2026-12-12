import BoseEinstein.ExchangeFillingNativeManyChartCanonicalKinetic

/-! Integrating a pointwise cap on the full native upper exchange kinetic charge. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter Set MeasureTheory
open scoped Classical ENNReal BigOperators Topology

open private kineticWeight_toReal_le from BoseEinstein.ExchangeFillingNativeManyChartForm

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) {m : ℕ}

local notation "Q" => Fin (m + 1) × Fin 3
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "ν" => Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : Fin (m + 1) ↦ pointVolume C L M)

set_option maxHeartbeats 1300000 in
/-- A uniform cap on the full Cartesian density gives the same cap on the
actual normalized pure input expectation of the kinetic charge. -/
theorem sum_integral_upperKineticWeight_le {K r D : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K)
    (hr : 0 < r) (hrL : 6 * r < L.val) (hrM : 6 * r < M.val)
    (u : Lp ℂ 2 ν) (hNorm : ‖u‖ = 1) (hD : 0 ≤ D)
    (hBound : ∀ᵐ x ∂ν, ∑ q : Q, (F.kineticWeight (F.upperScreenAngle K r) q x).toReal ≤ D) :
    (∑ q : Q, ∫ x, (F.kineticWeight (F.upperScreenAngle K r) q x).toReal * ‖u x‖ ^ 2 ∂ν) ≤ D := by
  let θ := F.upperScreenAngle K r (ι := Fin (m + 1))
  let w (q : Q) (x : Fin (m + 1) → InPoint) := (F.kineticWeight θ q x).toReal
  have hθ := F.measurable_upperScreenAngle K r (ι := Fin (m + 1))
  have hDiff (q : Q) (a : Fin (m + 1)) := F.inputDirectionallyDifferentiable_upperScreenAngle hK hF hr hrL hrM q.1 a q.2
  obtain ⟨B, hB, hBnd⟩ := F.exists_kineticWeight_upperScreenAngle_bound (m := m) hK hF hr hrL hrM
  have hMeas (q : Q) : Measurable (w q) := (F.measurable_kineticWeight θ hθ q (hDiff q)).ennreal_toReal
  have hInt (q : Q) : Integrable (fun x ↦ w q x * ‖u x‖ ^ 2) ν :=
    integrable_weighted_norm_sq (w q) (hMeas q) (fun _ ↦ ENNReal.toReal_nonneg) (kineticWeight_toReal_le F θ q (hB q) (hBnd q)) u
  have hIntD := integrable_weighted_norm_sq (fun _ : Fin (m + 1) → InPoint ↦ D) measurable_const (fun _ ↦ hD) (fun _ ↦ le_rfl) u
  change (∑ q : Q, ∫ x, w q x * ‖u x‖ ^ 2 ∂ν) ≤ D
  rw [← integral_finsetSum _ (fun q _ ↦ hInt q)]
  calc
    _ ≤ ∫ x, D * ‖u x‖ ^ 2 ∂ν := integral_mono_ae (integrable_finsetSum _ (fun q _ ↦ hInt q)) hIntD (by
      filter_upwards [hBound] with x hx
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hx (sq_nonneg _))
    _ = D := by rw [integral_const_mul, integral_lp_norm_sq, hNorm, one_pow, mul_one]

set_option maxHeartbeats 1600000 in
/-- The genuine native upper Gibbs form jet inherits the pointwise full
kinetic weight cap without alteration of the original input kinetic. -/
theorem exists_upperSymmetricProduct_totalOutputKinetic_le (k : Option C → ℕ)
    (E : (Σ s, Fin (k s)) ≃ Fin (m + 1)) {K r D : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K)
    (hr : 0 < r) (hrL : 6 * r < L.val) (hrM : 6 * r < M.val)
    {v : Option C → Interaction} (u : ∀ s, Jet (inputSpeciesBox L M k s))
    (hu : ∀ s, u s ∈ formDomain (inputSpeciesBox L M k s) (v s)) (hNorm : ∀ s, ‖(u s).1‖ = 1)
    (A : Set ((Fin (m + 1) → Point) → ℂ))
    (hA : ∀ f : ∀ s, SmoothTest (inputSpeciesBox L M k s) (v s),
      F.jointValue (F.upperScreenAngle K r) (symmetricProductValueAt L M k E f) ∈ A)
    (hD : 0 ≤ D) (hBound : ∀ᵐ x ∂ν, ∑ q : Q, (F.kineticWeight (F.upperScreenAngle K r) q x).toReal ≤ D) :
    let θ := F.upperScreenAngle K r (ι := Fin (m + 1))
    let hθ := F.measurable_upperScreenAngle K r (ι := Fin (m + 1))
    let hPhysical : ∀ (x : Fin (m + 1) → InPoint) a y, x a = Sum.inl y → θ a x = 0 :=
      fun x a y hy ↦ by
        change F.upperScreenAngle K r a x = 0
        rw [upperScreenAngle, hy]
    ∃ e : Q → Lp ℂ 2 μ, (F.jointIsometry θ hθ hPhysical (symmetricProductJetAt L M k E u).1, e) ∈
      closure (outputDirectionalJets A) ∧
      (∑ q, ‖e q‖ ^ 2) ≤ (∑ s, ∑ q : Direction (inputSpeciesBox L M k s), ‖(u s).2 q‖ ^ 2) + D := by
  intro θ hθ hPhysical
  obtain ⟨e, hJet, hEq⟩ := F.exists_upperSymmetricProduct_totalOutputKinetic k E hK hF hr hrL hrM u hu hNorm A hA
  have hUnit : ‖(symmetricProductJetAt L M k E u).1‖ = 1 := by
    rw [norm_symmetricProductJetAt_wave L M k E u (fun s ↦ (hu s).2)]
    simp [hNorm]
  exact ⟨e, hJet, hEq.le.trans (add_le_add le_rfl
    (F.sum_integral_upperKineticWeight_le hK hF hr hrL hrM (symmetricProductJetAt L M k E u).1 hUnit hD hBound))⟩

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
