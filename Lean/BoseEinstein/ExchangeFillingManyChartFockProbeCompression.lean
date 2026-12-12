import BoseEinstein.ExchangeFillingManyChartFockProbe

/-! Fixed-number action of the actual reduced Fock probe. -/
namespace BoseEinstein

open MeasureTheory
open scoped InnerProductSpace
noncomputable section

/-- Compressing the Fock probe to a block of a different particle number
gives zero, while agreement of numbers gives the actual position coefficient. -/
theorem inner_exchangeFillingSectorObservable_probe {L : SideLength} (n m : ℕ)
    (u : ConfigurationL2 ⟨n, L⟩) (x : BosonicL2 ⟨m, L⟩) :
    ⟪x, exchangeFillingSectorObservable L m (exchangeFillingFockSectorProbe n u) x⟫_ℂ =
      (‖⟪u, ((lp.single 2 m x : PeriodicBosonicFock L) n).val⟫_ℂ‖ ^ 2 : ℝ) := by
  let A := exchangeFillingFockSectorProbe n u
  let z : PeriodicBosonicFock L := lp.single 2 m x
  change ⟪x, (A z) m⟫_ℂ = _
  rw [← lp.inner_single_left m x (A z)]
  exact inner_exchangeFillingFockSectorProbe n u z

theorem inner_exchangeFillingSectorObservable_probe_same {L : SideLength} (n : ℕ)
    (u : ConfigurationL2 ⟨n, L⟩) (x : BosonicL2 ⟨n, L⟩) :
    ⟪x, exchangeFillingSectorObservable L n (exchangeFillingFockSectorProbe n u) x⟫_ℂ =
      (‖⟪u, x.val⟫_ℂ‖ ^ 2 : ℝ) := by
  rw [inner_exchangeFillingSectorObservable_probe, lp.single_apply_self]

theorem inner_exchangeFillingSectorObservable_probe_other {L : SideLength} {n m : ℕ} (h : n ≠ m)
    (u : ConfigurationL2 ⟨n, L⟩) (x : BosonicL2 ⟨m, L⟩) :
    ⟪x, exchangeFillingSectorObservable L m (exchangeFillingFockSectorProbe n u) x⟫_ℂ = 0 := by
  rw [inner_exchangeFillingSectorObservable_probe, lp.single_apply_ne _ _ _ h]
  change ((‖⟪u, (0 : ConfigurationL2 ⟨n, L⟩)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = 0
  simp

end
end BoseEinstein
