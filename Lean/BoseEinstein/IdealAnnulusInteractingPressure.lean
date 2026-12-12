import BoseEinstein.IdealAnnulusGridTrace
import BoseEinstein.IdealAnnulusCanonicalTail

/-!
# Leading interacting log-partition lower bound

At every finite positive limiting scaled inverse temperature in the
critical and condensed regimes, packed physical Dirichlet trials match
the ideal logarithmic pressure to leading order.
-/

namespace BoseEinstein

open Filter Set
open scoped BigOperators Topology

noncomputable section

private def occupiedCellSize (N n : ℕ) : Fin (N / n) ⊕ Unit → ℕ :=
  Sum.elim (fun _ ↦ n) (fun _ ↦ N % n)

private def occupiedCellLabels (N n : ℕ) : Fin N ≃ Σ j, Fin (occupiedCellSize N n j) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_sigma (α := fun j ↦ Fin (occupiedCellSize N n j))]
    simp only [Fintype.card_fin]
    simp only [Fintype.sum_sum_type, occupiedCellSize, Sum.elim_inl,
      Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_unit, nsmul_eq_mul]
    rw [mul_comm, add_comm]
    simpa using (Nat.mod_add_div N n).symm)

private theorem dirichletCellLowerWeight_pos (b : Box) (β r R : ℝ) :
    0 < dirichletCellLowerWeight b β r R := by
  unfold dirichletCellLowerWeight cappedIdealPartition
  refine mul_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ?_)
  exact ⟨⟨fun _ ↦ 0, by simp⟩, Finset.mem_univ _⟩

private def cellGroundOccupation (n : ℕ) : Occupation n :=
  CappedModeCounts.fillMode (A := ∅) (N := n) ⟨fun _ ↦ 0, by simp⟩ (fun _ ↦ 1)

private theorem positive_cellGroundOccupation (n : ℕ) (k : Mode) (hk : k ∈ (cellGroundOccupation n).counts.support)
    (j : Fin 3) : 0 < k j := by
  have h := CappedModeCounts.fillMode_support_subset (fun _ ↦ 1)
    (⟨fun _ ↦ 0, by simp⟩ : CappedModeCounts (∅ : Finset Mode) n) hk
  have heq := (Finset.mem_insert.1 h).resolve_right (Finset.notMem_empty _)
  rw [heq]
  exact Int.zero_lt_one

private def occupiedCellTrialIndex (Ω : Type) {N n : ℕ} : Fin (N / n) ⊕ Unit → Type :=
  Sum.elim (fun _ ↦ Ω) (fun _ ↦ Unit)

private instance {Ω : Type} [Fintype Ω] {N n : ℕ} (j : Fin (N / n) ⊕ Unit) :
    Fintype (occupiedCellTrialIndex Ω (N := N) (n := n) j) :=
  match j with
  | .inl _ => inferInstanceAs (Fintype Ω)
  | .inr _ => inferInstanceAs (Fintype Unit)

private def occupiedCellOccupation {Ω : Type} {N n : ℕ}
    (full : Ω → Occupation n) (remainder : Occupation (N % n)) :
    (j : Fin (N / n) ⊕ Unit) → occupiedCellTrialIndex Ω (N := N) (n := n) j → Occupation (occupiedCellSize N n j)
  | .inl _ => full
  | .inr _ => fun _ ↦ remainder

private theorem tendsto_diluteContactRadius {ι : Type*} {l : Filter ι}
    {ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i) (hlim : Tendsto ρ l (𝓝 0))
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun i ↦ R * (densityLength (ρ i))⁻¹) l (𝓝[>] 0) := by
  have hi : Tendsto (fun i ↦ (densityLength (ρ i))⁻¹) l (𝓝 0) := by
    simpa only [Function.comp_def, densityLength_inv (hρ _), Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using
      (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hlim
  refine tendsto_inf.2 ⟨by simpa only [mul_zero] using hi.const_mul R, tendsto_principal.2 ?_⟩
  exact Eventually.of_forall fun i ↦ mul_pos hR (inv_pos.2 (densityLength_pos (hρ i)))

/-- In the critical and condensed regimes, the interacting canonical
logarithmic partition function has the massless ideal lower bound at
leading order in the successive dilute and thermodynamic filters. -/
theorem eventually_interactingLogPartition_ge_idealPressure {ι : Type*} {l : Filter ι}
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ l (𝓝 0))
    (T : ι → Temperature) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hβ : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) l (𝓝 β₀))
    (hCritical : zetaThreeHalves * β₀ ^ (-(3 / 2 : ℝ)) ≤ 1) :
    ∀ η > (0 : ℝ), ∀ᶠ i in l, ∀ᶠ b in thermodynamic (ρ i),
      idealContinuumLogPressure (scaledInverseTemperature (ρ i) (T i)) ≤
        Real.log (interactionPartitionFunction b v (T i)) / (scaledBox (hρ i) b).volume + η := by
  classical
  intro η hη
  let β (i : ι) := scaledInverseTemperature (ρ i) (T i)
  let R := confinementRange v + 1
  have hR : 0 < R := add_pos (confinementRange_pos v) zero_lt_one
  let r (i : ι) := R * (densityLength (ρ i))⁻¹
  have hr := tendsto_diluteContactRadius hρ hρ₀ hR
  obtain ⟨a, u, _, hDense, hGround, hIdeal⟩ := exists_dirichletCellLowerWeight_near_idealPressure hβ₀ hCritical
    (show 0 < η / 4 by positivity)
  let N := a.particles
  have hCap : a.side.val ^ 3 < (N : ℝ) := by
    simpa only [Box.density, Box.volume, one_mul, N] using (lt_div_iff₀ a.volume_pos).1 hDense
  have hN : 0 < N := Nat.cast_pos.1 ((pow_pos a.side.property 3).trans hCap)
  let Ω := CappedModeCounts (dirichletAnnulusModes a.side u u⁻¹) N
  let n (c : Ω) := c.fillMode (fun _ ↦ 1)
  have hn (c : Ω) (k : Mode) (hk : k ∈ (n c).counts.support) (j : Fin 3) : 0 < k j := by
    rcases Finset.mem_insert.1 (CappedModeCounts.fillMode_support_subset _ c hk) with hk | hk
    · rw [hk]
      exact Int.zero_lt_one
    · exact ((mem_dirichletAnnulusModes a.side u u⁻¹ k).1 hk).2.2 j
  let Z₀ := dirichletCellLowerWeight a β₀ u u⁻¹
  have hZ₀ : 0 < Z₀ := dirichletCellLowerWeight_pos a β₀ u u⁻¹
  let w := Z₀ * Real.exp (-((N : ℝ) * (η / 4)))
  have hw : 0 < w := mul_pos hZ₀ (Real.exp_pos _)
  have hw0 : w < Z₀ :=
    mul_lt_of_lt_one_right hZ₀ (Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos (Nat.cast_pos.2 hN) (by positivity))))
  have hwlog : Real.log w / (N : ℝ) = Real.log Z₀ / (N : ℝ) - η / 4 := by
    rw [show w = Z₀ * Real.exp (-((N : ℝ) * (η / 4))) from rfl, Real.log_mul hZ₀.ne' (Real.exp_pos _).ne',
      Real.log_exp, add_div, neg_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hN.ne')]
    rfl
  obtain ⟨ε, hε, hW⟩ := eventually_separatedDirichletOccupation_weightSum_ge a.side n hn hβ hr (sub_pos.2 hw0)
  let F (i : ι) (c : Ω) := separatedDirichletOccupation a.side (n c) ε (r i)
  let W (i : ι) := ∑ c, dirichletTrialWeight (β i) (cellWaveSquaredNorm (F i c)) (cellWaveKineticEnergy (F i c))
  have hIdealSum : Z₀ ≤ ∑ c, dirichletTrialWeight β₀ 1 (dirichletOccupationKineticEnergy a.side (n c)) := by
    have h := dirichletCellLowerWeight_le_filled_sum a hβ₀.le u u⁻¹
    change Z₀ ≤ ∑ c : Ω, Real.exp (-(β₀ * rescaledKineticCoefficient *
      dirichletOccupationKineticEnergy a.side (n c))) at h
    simpa only [dirichletTrialWeight, rescaledKineticCoefficient, one_mul, div_eq_mul_inv, inv_one, mul_one] using h
  have hFull : ∀ᶠ i in l, (∀ c, 0 < cellWaveSquaredNorm (F i c)) ∧ w ≤ W i := by
    filter_upwards [hW] with i hi
    exact ⟨hi.1, by change _ ≤ ∑ c, _; linarith only [hi.2, hIdealSum]⟩
  have hRemain (q : Fin N) : ∃ δ > (0 : ℝ), ∀ᶠ i in l,
      0 < cellWaveSquaredNorm (separatedDirichletOccupation a.side (cellGroundOccupation q.val) δ (r i)) := by
    obtain ⟨δ, hδ, hlim⟩ := eventually_separatedDirichletOccupation_weightSum_ge (Ω := Unit)
      a.side (fun _ ↦ cellGroundOccupation q.val) (fun _ ↦ positive_cellGroundOccupation q.val)
      hβ hr one_pos
    exact ⟨δ, hδ, hlim.mono fun i hi ↦ hi.1 ()⟩
  choose δ hδ hRemain' using hRemain
  let G (i : ι) (q : Fin N) := separatedDirichletOccupation a.side (cellGroundOccupation q.val) (δ q) (r i)
  let U (i : ι) (q : Fin N) := dirichletTrialWeight (β i) (cellWaveSquaredNorm (G i q)) (cellWaveKineticEnergy (G i q))
  have hULim : ∀ᶠ i in l, ∀ q, 0 < cellWaveSquaredNorm (G i q) := Filter.eventually_all.2 hRemain'
  have hGrid := eventually_grid_fits_diluteDirichletCells hρ hρ₀ a.side hN hCap R hR.le
  have hp : Tendsto (fun i ↦ idealContinuumLogPressure (β i)) l (𝓝 (idealContinuumLogPressure β₀)) :=
    (((Real.continuousAt_rpow_const β₀ (-(3 / 2 : ℝ)) (Or.inl hβ₀.ne')).tendsto.comp hβ).mul_const _)
  have hpUpper := (tendsto_order.1 hp).2 _ (lt_add_of_pos_right (idealContinuumLogPressure β₀)
    (show 0 < η / 4 by positivity))
  filter_upwards [hFull, hULim, hGrid, hpUpper] with i hi hUi hGridi hpi
  have rpos : 0 < r i := mul_pos hR (inv_pos.2 (densityLength_pos (hρ i)))
  have hri : confinementRange v < densityLength (ρ i) * r i := by
    dsimp only [r, R]
    rw [mul_comm (confinementRange v + 1), ← mul_assoc, mul_inv_cancel₀ (densityLength_pos (hρ i)).ne', one_mul]
    exact lt_add_of_pos_right _ zero_lt_one
  have hU (q : Fin N) : 0 < U i q := mul_pos (hUi q) (Real.exp_pos _)
  let D := ∑ q : Fin N, |Real.log (U i q)|
  have hRemainder (q : Fin N) : Real.exp (-D) ≤ U i q := by
    have hl : |Real.log (U i q)| ≤ D := Finset.single_le_sum (f := fun j ↦ |Real.log (U i j)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ q)
    rw [← Real.exp_log (hU q)]
    apply Real.exp_le_exp.2
    linarith [neg_abs_le (Real.log (U i q))]
  have hWidth : ∀ᶠ b in thermodynamic (ρ i), densityLength (ρ i) * a.side.val ≤ b.side.val / 2 :=
    ((tendsto_atTop.1 (tendsto_side_thermodynamic (ρ i))) (2 * (densityLength (ρ i) * a.side.val))).mono
      fun b hb ↦ by linarith only [hb]
  have hLower : ∀ᶠ b in thermodynamic (ρ i),
      Real.exp (-D) * w ^ (b.particles / N) ≤ interactionPartitionFunction b v (T i) := by
    filter_upwards [hWidth, hGridi] with b hWidthb hGridb
    obtain ⟨m, hm, hStep, hCount⟩ := hGridb
    let q : Fin N := ⟨b.particles % N, Nat.mod_lt _ hN⟩
    let A := Fin (b.particles / N) ⊕ Unit
    let P := occupiedCellSize b.particles N
    let Ξ : A → Type := occupiedCellTrialIndex Ω (N := b.particles) (n := N)
    obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le (α := A) (β := Fin 3 → Fin m) (by simpa only
      [A, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, Fintype.card_fun] using hCount)
    let mOcc (j : A) : Ξ j → Occupation (P j) :=
      occupiedCellOccupation (N := b.particles) n (cellGroundOccupation q.val) j
    let e (j : A) := Sum.elim (fun _ ↦ ε) (fun _ ↦ δ q) j
    have hGridb' : confinementRange v + densityLength (ρ i) * a.side.val < b.side.val / (m : ℝ) := by
      change densityLength (ρ i) * a.side.val + R ≤ _ at hStep
      dsimp only [R] at hStep
      linarith only [hStep]
    have hInj (j : A) : Function.Injective (mOcc j) := by
      cases j with
      | inl j => exact CappedModeCounts.fillMode_injective _ hGround
      | inr j => exact fun x y _ ↦ Subsingleton.elim (α := Unit) x y
    have hPos (j : A) (c : Ξ j) : 0 < cellWaveSquaredNorm
        (separatedDirichletOccupation a.side (mOcc j c) (e j) (r i)) := by
      cases j with
      | inl j => exact hi.1 c
      | inr j => exact hUi q
    have hNorm (j : A) (c : Ξ j) (k : Mode) (hk : k ∈ (mOcc j c).counts.support) (p : Fin 3) : 0 < k p := by
      cases j with
      | inl j => exact hn c k hk p
      | inr j => exact positive_cellGroundOccupation q.val k hk p
    have hZ := interactionPartitionFunction_ge_of_dirichletGrid b v (T i) a.side (hρ i)
      (occupiedCellLabels b.particles N) hm p hGridb' hWidthb mOcc hInj hNorm e
      (fun j ↦ by cases j; exact hε; exact hδ q) rpos hri hPos
    have hEq : (∏ j, ∑ c : Ξ j, dirichletTrialWeight (β i)
        (cellWaveSquaredNorm (separatedDirichletOccupation a.side (mOcc j c) (e j) (r i)))
        (cellWaveKineticEnergy (separatedDirichletOccupation a.side (mOcc j c) (e j) (r i)))) =
        W i ^ (b.particles / N) * U i q := by
      rw [Fintype.prod_sum_type]
      congr 1
      · change (∏ _j : Fin (b.particles / N), W i) = _
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · change (∏ _j : Unit, ∑ _c : Unit, U i q) = _
        simp only [Fintype.prod_unique, Fintype.sum_unique]
    rw [hEq] at hZ
    rw [mul_comm (Real.exp (-D))]
    exact (mul_le_mul (pow_le_pow_left₀ hw.le hi.2 _) (hRemainder q) (Real.exp_pos _).le
      (pow_nonneg (hw.le.trans hi.2) _)).trans hZ
  have hEventually := eventually_logPartition_lower_of_cellProduct (hρ i) v (T i) hN hw D hLower (η / 4) (by positivity)
  filter_upwards [hEventually] with b hb
  change idealContinuumLogPressure β₀ ≤ Real.log Z₀ / (N : ℝ) + η / 4 at hIdeal
  rw [hwlog] at hb
  linarith only [hIdeal, hpi, hb]

/-- The finite-temperature critical and condensed upper-tail estimate
with the massive reference chosen at mass equal to the physical density. -/
theorem lowMomentumUpperTail_of_finiteCondensedLimit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ l (𝓝 0))
    (T : ι → Temperature) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hβ : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) l (𝓝 β₀))
    (hCritical : zetaThreeHalves * β₀ ^ (-(3 / 2 : ℝ)) ≤ 1) :
    ∀ η > (0 : ℝ), ∀ᶠ i in l, ∃ κ : PositiveCutoff,
      ∀ᶠ b in thermodynamic (ρ i), meanUpperTail (canonicalOccupationLaw v) (ρ i) b (T i) κ.val ≤ η :=
  lowMomentumUpperTail_of_logPartitionLowerBound v ρ hρ hρ₀ T ρ hρ hρ₀ hβ₀ hβ
    (eventually_interactingLogPartition_ge_idealPressure v ρ hρ hρ₀ T hβ₀ hβ hCritical)

end
end BoseEinstein
