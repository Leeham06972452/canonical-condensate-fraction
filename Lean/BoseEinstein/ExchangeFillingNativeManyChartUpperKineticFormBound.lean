import BoseEinstein.ExchangeFillingNativeManyChartUpperKineticBudget

/-! Uniform form finiteness bound before disintegration into physical occupation arms. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter Set MeasureTheory
open scoped Classical ENNReal BigOperators Topology

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InPoint" => ExchangeFillingManyChartInputPoint C L M

set_option maxHeartbeats 1600000 in
/-- The actual upper screen and rotation carry every normalized physical
product form state into a joint derivative form with a uniform quadratic
bound on the excess kinetic. -/
theorem exists_upperSymmetricProduct_totalOutputKinetic_le_countSquared {K r : ℝ}
    (hK : 0 < K) (hF : F.IsCanonicalUpper K) (hr : 0 < r) (hrL : 6 * r < L.val) (hrM : 6 * r < M.val)
    (hSmall : 3 * r ≤ K / 16) :
    ∃ D > (0 : ℝ), ∀ {m : ℕ} (k : Option C → ℕ) (E : (Σ s, Fin (k s)) ≃ Fin (m + 1))
      {v : Option C → Interaction} (u : ∀ s, Jet (inputSpeciesBox L M k s))
      (hu : ∀ s, u s ∈ formDomain (inputSpeciesBox L M k s) (v s)) (hNorm : ∀ s, ‖(u s).1‖ = 1)
      (A : Set ((Fin (m + 1) → Point) → ℂ))
      (hA : ∀ f : ∀ s, SmoothTest (inputSpeciesBox L M k s) (v s),
        F.jointValue (F.upperScreenAngle K r) (symmetricProductValueAt L M k E f) ∈ A),
      let θ := F.upperScreenAngle K r (ι := Fin (m + 1))
      let hθ := F.measurable_upperScreenAngle K r (ι := Fin (m + 1))
      let hPhysical : ∀ (x : Fin (m + 1) → InPoint) a y, x a = Sum.inl y → θ a x = 0 :=
        fun x a y hy ↦ by
          change F.upperScreenAngle K r a x = 0
          rw [upperScreenAngle, hy]
      ∃ e : Fin (m + 1) × Fin 3 → Lp ℂ 2 (Measure.pi (fun _ : Fin (m + 1) ↦ pointVolume C L M)),
        (F.jointIsometry θ hθ hPhysical (symmetricProductJetAt L M k E u).1, e) ∈ closure (outputDirectionalJets A) ∧
        (∑ q, ‖e q‖ ^ 2) ≤ (∑ s, ∑ q : Direction (inputSpeciesBox L M k s), ‖(u s).2 q‖ ^ 2) + D * ((m + 1 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨D, hD, hCost⟩ := F.exists_sum_integral_upperKineticWeight_le_countSquared hK hF hr hrL hrM hSmall
  refine ⟨D, hD, fun {m} k E {_} u hu hNorm A hA ↦ ?_⟩
  obtain ⟨e, hJet, hEq⟩ := F.exists_upperSymmetricProduct_totalOutputKinetic k E hK hF hr hrL hrM u hu hNorm A hA
  exact ⟨e, hJet, hEq.le.trans (add_le_add le_rfl (hCost k E u (fun s ↦ (hu s).2) hNorm))⟩

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
