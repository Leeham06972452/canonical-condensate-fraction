import BoseEinstein.CanonicalTerminalNeumannWeylConvergence

/-! # Terminal occupation transfer from the compact sharp-cut states -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology
open private finite_cutNeumannCell finite_cutNeumannOutside from BoseEinstein.CanonicalTerminalNeumannColumns

noncomputable section

private theorem localHalfOpenCube_ae_eq_terminalCube (l : ℝ) :
    localHalfOpenCube 0 l =ᵐ[(volume : Measure (Fin 3 → ℝ))] cartesianTerminalCube l := by
  let μ := (volume : Measure (Fin 3 → ℝ))
  let Q := localHalfOpenCube 0 l
  let R := cartesianTerminalCube l
  have hQ : MeasurableSet Q := measurableSet_localHalfOpenCube 0 l
  have hR : MeasurableSet R := measurableSet_cartesianTerminalCube l
  have h : μ.restrict Q = μ.restrict R := by
    change (Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ))).restrict Q =
      (Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ))).restrict R
    simp only [Q, R, localHalfOpenCube, cartesianTerminalCube, Pi.zero_apply, zero_add, Measure.restrict_pi_pi]
    exact congrArg Measure.pi (funext fun _ ↦ Measure.restrict_congr_set Ico_ae_eq_Ioc)
  change Q =ᵐ[μ] R
  rw [ae_eq_set]
  constructor
  · rw [← μ.restrict_eq_self sdiff_subset, h, Measure.restrict_apply (hQ.diff hR), sdiff_inter_self, measure_empty]
  · rw [← μ.restrict_eq_self sdiff_subset, ← h, Measure.restrict_apply (hR.diff hQ), sdiff_inter_self, measure_empty]

/-- Changing the terminal cube endpoint convention leaves the actual
phase-zero Gibbs occupation law unchanged. -/
theorem canonicalTerminalNumberLaw_halfOpen_eq_terminalCube (b : Box) (v : Interaction)
    (T : Temperature) (l : ℝ) :
    canonicalTerminalNumberLaw b v T (localTorusPositionLift b.side ⁻¹' localHalfOpenCube 0 l) =
      canonicalTerminalNumberLaw b v T (localTorusPositionLift b.side ⁻¹' cartesianTerminalCube l) := by
  classical
  let Q := localTorusPositionLift b.side ⁻¹' localHalfOpenCube 0 l
  let R := localTorusPositionLift b.side ⁻¹' cartesianTerminalCube l
  have hQR : Q =ᵐ[(volume : Measure (Torus b.side))] R :=
    (measurePreserving_localTorusPositionLift b.side).quasiMeasurePreserving.ae
      (ae_restrict_of_ae (localHalfOpenCube_ae_eq_terminalCube l))
  have hCoord (j : Fin b.particles) : ∀ᵐ X ∂(volume : Measure (Configuration b)), (X j ∈ Q) = (X j ∈ R) :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin b.particles ↦ (volume : Measure (Torus b.side))) j).ae hQR
  have hN : (localNumber Q : Configuration b → ℕ) =ᵐ[volume] localNumber R := by
    filter_upwards [ae_all_iff.mpr hCoord] with X hX
    unfold localNumber
    congr 1
    apply Finset.filter_congr
    intro j _
    exact iff_of_eq (hX j)
  exact Measure.map_congr (hN.filter_mono (withDensity_absolutelyContinuous _ _).ae_le)

/-- Trace-norm convergence on the Neumann cube gives convergence of the
manuscript's terminal-cube occupation atoms with their original boundary convention. -/
theorem tendsto_canonicalTerminalNumberLaw_terminalCube_of_neumann_state
    {α : Type*} {ι : Filter α} {l : ℝ} (hl : 0 < l)
    (b : α → Box) (v : α → Interaction) (T : α → Temperature)
    (hSub : ∀ a, localHalfOpenCube 0 l ⊆ localHalfOpenCube 0 (b a).side.val)
    {J : (a : α) → Finset (Fin (b a).particles) → Type*}
    (B : ∀ a S, HilbertBasis (J a S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b a) S (localHalfOpenCube 0 l))))
    (hZ : ∀ a, 0 < interactionPartitionFunction (b a) (v a) (T a))
    (ω : LocalExpectation (CartesianCutFock (localHalfOpenCube 0 l)))
    (hState : Tendsto (fun a ↦ canonicalCartesianCutExpectation (b a)
      (measurableSet_localHalfOpenCube 0 l) (hSub a) (B a) (v a) (T a)) ι (𝓝 ω)) (k : ℕ) :
    Tendsto (fun a ↦ (canonicalTerminalNumberLaw (b a) (v a) (T a)
      (localTorusPositionLift (b a).side ⁻¹' cartesianTerminalCube l)).real {k}) ι
      (𝓝 ((ω (cartesianCutNumberProjection (localHalfOpenCube 0 l) k)).re)) := by
  have h := tendsto_canonicalTerminalNumberLaw_fixed_of_state (measurableSet_localHalfOpenCube 0 l) b v T hZ hSub
    (fun a S ↦ physicalCutNeumannBasis (b a) S 0 hl) B ω hState k
  exact h.congr' (.of_forall fun a ↦ congrArg (fun μ : Measure ℕ ↦ μ.real {k})
    (canonicalTerminalNumberLaw_halfOpen_eq_terminalCube (b a) (v a) (T a) l))

end
end BoseEinstein
