import BoseEinstein.DeletionTransportEndpointIntensity
import BoseEinstein.DeletionTransportRetainedCaps
import BoseEinstein.DeletionTransportTerminalExclusions

/-! Local exclusion estimates for deleting or resampling retained warm positions. -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped Classical ENNReal

noncomputable section

namespace DeletionTransportSurvivorGeometry

variable {I A X P V : Type*} [DecidableEq I] [DecidableEq P] [DecidableEq V]
  {C : OpenArmFreezeContext I A X P V} {S : Finset I} {d : I → OpenArmFreezeRecord A X}
  {L : SideLength} {r : ℝ} (G : DeletionTransportSurvivorGeometry C S d L r)

open private card_le_anchorCap from BoseEinstein.DeletionTransportRetainedCaps

/-- The cap holds for every surviving subset and every replacement of its
positions within the original incoming anchor support. -/
theorem card_near_resampledCenters_le (surviving : Finset I)
    (hSurviving : surviving ⊆ C.terminalSurvivors S d) (u : I → Torus L)
    (hSupport : ∀ j ∈ surviving, torusDistance L (G.anchor j) (u j) ≤ 6 * r)
    (hr : 0 < r) {i : I} (hi : i ∈ C.terminalSurvivors S d) :
    (surviving.filter fun j ↦ torusDistance L (G.anchor i) (u j) ≤ 7 * r).card ≤ C.anchorCap := by
  apply card_le_anchorCap G (Function.Embedding.refl I) _ hi
  intro j hj
  obtain ⟨hjSurv, hjNear⟩ := Finset.mem_filter.mp hj
  have hTriangle := torusDistance_triangle L (G.anchor i) (u j) (G.anchor j)
  rw [torusDistance_comm L (u j) (G.anchor j)] at hTriangle
  refine ⟨hSurviving hjSurv, ?_⟩
  change torusDistance L (G.anchor i) (G.anchor j) ≤ 50 * r
  linarith only [hjNear, hSupport j hjSurv, hTriangle, hr]

/-- The local forbidden volume is controlled by the visitor cap for fixed
cuts and the incoming anchor cap for surviving cuts. Both caps are uniform
over deletion and over supported changes of the surviving positions. -/
theorem card_near_frozen_resampledCenters_le (frozen : DeletionTransportFrozenCenters G)
    (surviving : Finset I) (hSurviving : surviving ⊆ C.terminalSurvivors S d)
    (u : I → Torus L) (hSupport : ∀ j ∈ surviving, torusDistance L (G.anchor j) (u j) ≤ 6 * r)
    (hr : 0 < r) {i : I} (hi : i ∈ C.terminalSurvivors S d) :
    ((frozen.vertices.disjSum surviving).filter fun j ↦
      torusDistance L (G.anchor i) (Sum.elim G.vertexPosition u j) ≤ 7 * r).card ≤
      2 * C.visitorCap + C.anchorCap := by
  let fixed := frozen.vertices.filter fun j ↦ torusDistance L (G.anchor i) (G.vertexPosition j) ≤ 7 * r
  let free := surviving.filter fun j ↦ torusDistance L (G.anchor i) (u j) ≤ 7 * r
  let visitors := (C.terminalPieces S d).filter (C.visits (d i G.incoming).1)
  have hFixed : fixed.card ≤ 2 * C.visitorCap := by
    calc
      _ ≤ (visitors.biUnion frozen.pieceEnds).card := by
        apply Finset.card_le_card
        intro j hj
        obtain ⟨hjFixed, hjNear⟩ := Finset.mem_filter.mp hj
        obtain ⟨p, hp, hjp⟩ := Finset.mem_biUnion.mp (frozen.covered hjFixed)
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp,
          frozen.visits_of_close i hi p hp j hjp (by linarith only [hjNear, hr])⟩, hjp⟩
      _ ≤ ∑ p ∈ visitors, (frozen.pieceEnds p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ visitors, 2 := Finset.sum_le_sum fun p hp ↦
        frozen.card_pieceEnds_le p (Finset.mem_filter.mp hp).1
      _ = 2 * visitors.card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left 2 (C.terminalVisitorCap_of_mem_terminalSurvivors S d hi G.incoming)
  have hFree : free.card ≤ C.anchorCap := G.card_near_resampledCenters_le surviving hSurviving u hSupport hr hi
  have hUnion : ((frozen.vertices.disjSum surviving).filter fun j ↦
      torusDistance L (G.anchor i) (Sum.elim G.vertexPosition u j) ≤ 7 * r) = fixed.disjSum free := by
    ext j
    cases j <;> simp [fixed, free]
  rw [hUnion, Finset.card_disjSum]
  exact Nat.add_le_add hFixed hFree

/-- The uniform probability on a terminal cube avoids the union of fixed
and surviving exclusion balls up to the local cubic loss divided by its volume. -/
theorem terminalEndpointMeasure_frozen_resampledAllowed_ge (frozen : DeletionTransportFrozenCenters G)
    (surviving : Finset I) (hSurviving : surviving ⊆ C.terminalSurvivors S d)
    (u : I → Torus L) (hSupport : ∀ j ∈ surviving, torusDistance L (G.anchor j) (u j) ≤ 6 * r)
    (hr : 0 < r) {i : I} (hi : i ∈ C.terminalSurvivors S d) {Q : Set (Torus L)}
    (hQ : (volume : Measure (Torus L)) Q ≠ 0) {s : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hCell : ∀ x ∈ Q, torusDistance L (G.anchor i) x ≤ 6 * r) :
    1 - ((2 * C.visitorCap + C.anchorCap : ℕ) : ℝ) * (4 * Real.pi * s ^ 3) /
        (volume : Measure (Torus L)).real Q ≤
      (terminalEndpointMeasure volume Q (deletionRetainedFixedAllowed L (frozen.vertices.disjSum surviving)
        (Sum.elim G.vertexPosition u) s)).toReal :=
  deletionTerminalEndpointMeasure_allowed_ge L _ _ (G.anchor i) hQ hs hsr hCell
    (G.card_near_frozen_resampledCenters_le frozen surviving hSurviving u hSupport hr hi)

/-- If the fixed cuts have already been included in the normalized unary,
conditioning also on the surviving cuts changes a terminal hit probability
by at most the unary height times the local exclusion volume. -/
theorem terminalEndpointResampledMass_sub_le (surviving : Finset I)
    (hSurviving : surviving ⊆ C.terminalSurvivors S d) (u : I → Torus L)
    (hSupport : ∀ j ∈ surviving, torusDistance L (G.anchor j) (u j) ≤ 6 * r)
    (hr : 0 < r) {i : I} (hi : i ∈ C.terminalSurvivors S d) (Q : Set (Torus L))
    {s M : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hM₀ : 0 ≤ M)
    {f : Torus L → ℝ} (hf : Integrable f volume) (hf₀ : ∀ᵐ x ∂(volume : Measure (Torus L)), 0 ≤ f x)
    (hf₁ : (∫ x, f x) = 1) (hM : ∀ᵐ x ∂(volume : Measure (Torus L)), f x ≤ M)
    (hUnarySupport : ∀ x, f x ≠ 0 → torusDistance L (G.anchor i) x ≤ 6 * r)
    (hSmall : M * ((C.anchorCap : ℝ) * (4 * Real.pi * s ^ 3)) < 1) :
    |(∫ x in Q, deletionNormalizedDensity volume
      ((deletionRetainedFixedAllowed L surviving u s).indicator f) x) - ∫ x in Q, f x| ≤
        M * ((C.anchorCap : ℝ) * (4 * Real.pi * s ^ 3)) := by
  let near := surviving.filter fun j ↦ torusDistance L (G.anchor i) (u j) ≤ 7 * r
  have hNear := G.card_near_resampledCenters_le surviving hSurviving u hSupport hr hi
  have hMask : (deletionRetainedFixedAllowed L surviving u s).indicator f =
      (deletionRetainedFixedAllowed L near u s).indicator f := by
    funext x
    by_cases hZero : f x = 0
    · simp [indicator_apply, hZero]
    · have hAllowed := mem_deletionRetainedFixedAllowed_iff_local L surviving u hsr (hUnarySupport x hZero)
      simp only [indicator_apply, hAllowed, near]
  have hCost : M * ((near.card : ℝ) * (4 * Real.pi * s ^ 3)) ≤
      M * ((C.anchorCap : ℝ) * (4 * Real.pi * s ^ 3)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNear) (by positivity)) hM₀
  rw [hMask]
  exact (deletionEndpointSiteMass_sub_le near (fun j ↦ deletionTorusExclusionBall L (u j) s) Q
    hf hf₀ hf₁ (fun j _ ↦ measurableSet_deletionTorusExclusionBall L (u j) s)
    (fun j _ ↦ volume_deletionTorusExclusionBall_le L (u j) hs) hM₀ hM
    (hCost.trans_lt hSmall)).trans hCost

end DeletionTransportSurvivorGeometry
end
end BoseEinstein
