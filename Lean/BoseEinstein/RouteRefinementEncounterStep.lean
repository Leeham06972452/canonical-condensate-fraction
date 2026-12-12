import BoseEinstein.RouteRefinementLawEncounter

/-! # The exponential encounter bound for one sampled refinement -/

namespace BoseEinstein.GoodSiteRouting.EncounterRefinement

open Finset

variable {n b m k : ℕ} (D : EncounterRefinement n b m k)

/-- The conditional exponential moment of the sum over neighboring parent
pairs is bounded by a terminal cost plus an `O(1/b)` coefficient on the
parent encounter count. -/
theorem encounter_sum_exp_le {z : ℝ} (hz : 0 ≤ z)
    (hzB : (319 : ℝ) * z * (10233 * (b : ℝ)) ≤ 1) :
    (∑ ω : D.Sample, routeDrawMass ω *
      Real.exp (z * ∑ ij ∈ D.parentPairs, (D.encounter ij ω : ℝ))) ≤
      Real.exp (z * (54 * (10233 * (b : ℝ))) +
        Real.exp 1 * (12279600 / (b : ℝ)) * z * D.parentPairs.card) := by
  classical
  let terminal (ij : ParentPair m k) := ij.1 = 0 ∨ ij.1 = Fin.last m
  let T := D.parentPairs.filter terminal
  let U := D.parentPairs.filter fun ij ↦ ¬ terminal ij
  let Y (ij : ParentPair m k) (ω : D.Sample) : ℝ := D.encounter ij ω
  have hT : T.card ≤ 54 := by
    have hSub : T ⊆ (D.parentPairs.filter fun ij ↦ ij.1 = 0) ∪
        (D.parentPairs.filter fun ij ↦ ij.1 = Fin.last m) := by
      intro ij hij
      obtain ⟨hPair, hEdge⟩ := mem_filter.mp hij
      exact mem_union.mpr (hEdge.imp (fun h ↦ mem_filter.mpr ⟨hPair, h⟩)
        (fun h ↦ mem_filter.mpr ⟨hPair, h⟩))
    exact (card_le_card hSub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (D.first_degree 0) (D.first_degree (Fin.last m))))
  have hTerminal (ω : D.Sample) : (∑ ij ∈ T, Y ij ω) ≤ 54 * (10233 * (b : ℝ)) := by
    calc
      _ ≤ ∑ _ij ∈ T, 10233 * (b : ℝ) := sum_le_sum fun ij _ ↦ by
        dsimp only [Y]
        exact_mod_cast D.encounter_le ij ω
      _ = (T.card : ℝ) * (10233 * (b : ℝ)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (by positivity)
  obtain ⟨color, hColor⟩ := routeEncounter_pair_coloring D.parentPairs D.first_degree D.second_degree
  let C (c : Fin 319) := U.filter fun ij ↦ color ij = c
  have hFiber (f : ParentPair m k → ℝ) : (∑ c, ∑ ij ∈ C c, f ij) = ∑ ij ∈ U, f ij :=
    sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _) f
  have hCard : (∑ c, ((C c).card : ℝ)) ≤ D.parentPairs.card := by
    have hExact : U.card = ∑ c, (C c).card :=
      card_eq_sum_card_fiberwise (f := color) (fun _ _ ↦ mem_univ _)
    have hLe := (card_filter_le D.parentPairs fun ij ↦ ¬ terminal ij)
    rw [← Nat.cast_sum, ← hExact]
    exact_mod_cast hLe
  have hSplit (ω : D.Sample) : (∑ ij ∈ D.parentPairs, Y ij ω) =
      (∑ ij ∈ T, Y ij ω) + ∑ c, ∑ ij ∈ C c, Y ij ω := by
    rw [hFiber]
    exact (sum_filter_add_sum_filter_not D.parentPairs terminal (fun ij ↦ Y ij ω)).symm
  have (d : Index m k) : Nonempty (D.Draw d) := by
    cases d with
    | inl d => exact D.first.draw_nonempty D.hb d
    | inr d => exact D.second.draw_nonempty D.hb d
  let p (d : Index m k) (_ : D.Draw d) : ℝ := (Fintype.card (D.Draw d) : ℝ)⁻¹
  have hp (d : Index m k) : ∑ x, p d x = 1 := by
    have hPos : 0 < (Fintype.card (D.Draw d) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    simp only [p, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hPos.ne']
  have hFactor (c : Fin 319) :
      (∑ ω : D.Sample, routeDrawMass ω * Real.exp ((319 : ℝ) * z * ∑ ij ∈ C c, Y ij ω)) =
        ∏ ij ∈ C c, ∑ ω : D.Sample, routeDrawMass ω * Real.exp ((319 : ℝ) * z * Y ij ω) := by
    simp_rw [mul_sum, Real.exp_sum]
    exact routeDraw_factor (C c) (routeEncounterDraws m k) p hp
      (fun ij ω ↦ Real.exp ((319 : ℝ) * z * Y ij ω))
      (fun ij ω ω' h ↦ by rw [show Y ij ω = Y ij ω' from congrArg Nat.cast (D.encounter_congr ij ω ω' h)])
      (fun ij hi ij' hi' hne ↦ hColor ij (mem_filter.mp (mem_filter.mp hi).1).1
        ij' (mem_filter.mp (mem_filter.mp hi').1).1 hne ((mem_filter.mp hi).2.trans (mem_filter.mp hi').2.symm))
  have hY (c : Fin 319) (ij : ParentPair m k) (_ : ij ∈ C c) (ω : D.Sample) :
      0 ≤ Y ij ω ∧ Y ij ω ≤ (10233 * (b : ℝ)) :=
    ⟨Nat.cast_nonneg _, by dsimp only [Y]; exact_mod_cast D.encounter_le ij ω⟩
  have hMean (c : Fin 319) (ij : ParentPair m k) (hi : ij ∈ C c) :
      (∑ ω : D.Sample, routeDrawMass ω * Y ij ω) ≤ 12279600 / (b : ℝ) := by
    have hOff := not_or.mp (mem_filter.mp (mem_filter.mp hi).1).2
    exact D.encounter_mean_le ij hOff.1 hOff.2
  change (∑ ω : D.Sample, routeDrawMass ω * Real.exp (z * ∑ ij ∈ D.parentPairs, Y ij ω)) ≤ _
  simp_rw [hSplit]
  have hCostNonneg : 0 ≤ Real.exp 1 * (12279600 / (b : ℝ)) * z := by positivity
  exact (routeEncounter_step (q := 319) (by decide) routeDrawMass routeDrawMass_nonneg sum_routeDrawMass
    C Y (fun ω ↦ ∑ ij ∈ T, Y ij ω) hz hzB hTerminal hY hMean hFactor).trans
    (Real.exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonneg_left hCard hCostNonneg) _))

end BoseEinstein.GoodSiteRouting.EncounterRefinement
