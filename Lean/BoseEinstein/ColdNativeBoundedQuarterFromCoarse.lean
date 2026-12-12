import BoseEinstein.ColdNativeOrderedPressureFromCoarse
import BoseEinstein.ColdNativeUpperSitePressure
import BoseEinstein.SparseProbeBoundedQuarterCoarseDensity

/-! Positive bounded quarter density on the ordered native subperiod witnesses. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness OAI.HardSphere OAI.HardSphere.Wiener OpenArmFreezeContext
open scoped Classical ENNReal Topology

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

/-- The remaining coarse floor and two measured losses for the bounded
repulsive field on one rounded witness at a subperiod healing clock. -/
def BoundedQuarterSubperiodWitnessBudget (δ ε arm reach : ℝ) (b : Box) (a : BoundedRepulsion)
    (T : Temperature) (K μ : ℝ) {m : ℕ} (S : Finset (Child m)) : Prop :=
  let t := arm * K ^ 2
  let l := T.val⁻¹ / 2 - t
  let R := reach * K
  let radius := torusMeshWidth b.side m
  let inner := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
  let f := inner.indicator (fun _ ↦ (1 : ℝ))
  let w := fun x ↦ (ε / radius ^ 2) * f x
  ∀ (ht : 0 < t) (j : Fin (b.particles + 1)),
    staticFieldMaxSectorRatio b (.bounded a) T f (-(ε / radius ^ 2)) μ =
      staticFieldSectorRatio b (.bounded a) T f (-(ε / radius ^ 2)) μ j →
    let B := b.withParticles j
    ∃ (I : Type) (_ : Fintype I) (home : Child m → I) (D : I → Set (Torus b.side)) (copies : ℕ)
      (pass : (τ σ : Equiv.Perm (Fin B.particles)) → (root : Fin B.particles) →
        Child m → Set (SubperiodFrozenMarkSample B (Frozen root))),
      (∀ k, MeasurableSet (D k)) ∧ Pairwise (fun i j ↦ Disjoint (D i) (D j)) ∧
      (∀ k, (S.filter (fun i ↦ home i = k)).card = copies) ∧
      (∀ τ σ root i, i ∈ S → MeasurableSet (pass τ σ root i)) ∧
      (∀ τ σ root i, i ∈ S → ∀ p ∈ pass τ σ root i,
        p.1.2 ⟨root, by simp⟩ ∈ D (home i) →
        ∀ x ∈ sparseProbeCell B.side i (1 / 4), ∀ d : Fin 2,
          torusDistance B.side (staticProbeRootAnchor B τ σ root p.1.1.1.1 d) x ≤ 4 * R) ∧
      let source : QuarterRetainedOldTest B (m := m) :=
        fun _ _ root i ↦ staticProbeRootProbeIndicator B root (D (home i))
      let base := (S.card : ℝ) * R ^ 3
      let vol := (radius / 4) ^ 3
      ENNReal.ofReal (δ * (Fintype.card I : ℝ) * R ^ 3) ≤
        (∫⁻ x in ⋃ k, D k, canonicalStaticFieldCutOneBodyDensity B (.bounded a) T w (-1) x) ∧
      quarterRetainedRootMean B (.bounded a) T l ht S w
        (fun τ σ root i ↦ (pass τ σ root i)ᶜ.indicator (source τ σ root i)) (fun _ _ _ _ _ ↦ 1) ≤
        ENNReal.ofReal (δ / 4 * base) ∧
      quarterRetainedRootMean B (.bounded a) T l ht S w
        (fun τ σ root i ↦ (pass τ σ root i).indicator (source τ σ root i))
        (fun τ σ root i e ↦ ENNReal.ofReal (boundedQuarterCenteredBathLoss B a t τ σ root i e)) ≤
        ENNReal.ofReal (δ / 4 * base * vol)

set_option maxHeartbeats 2200000 in
/-- In the subperiod regime the physical budget on the actual rounded lists
gives their ordered positive quarter density. The constants are chosen before
the nominal width, dilution, and thermodynamic limits. -/
theorem exists_ordered_boundedQuarterActiveDensity_of_subperiodCoarseBudget
    (a : BoundedRepulsion) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {base : ℕ} (hBase : 0 < base)
    {ζ δ arm reach : ℝ} (hζ : ζ < 1) (hδ : 0 < δ)
    (hArm : 0 < arm) (hArm₁ : arm ≤ 1) (hReach : 0 < reach)
    (hPeriod : ∀ᶠ i in atTop,
      4 * arm ≤ ((Interaction.bounded a).densityDilation (hρ i)).scatteringLength *
        (densityDilationTemperature (hρ i) (T i)).val⁻¹) :
    ∃ ε density : ℝ, 0 < ε ∧ 0 < density ∧
      (EventuallyColdRoundedWitnesses (.bounded a) ρ T hρ base ζ
        (fun b v τ K μ _ S ↦ match v with
          | .bounded w => BoundedQuarterSubperiodWitnessBudget δ ε arm reach b w τ K μ S
          | .hardSphere _ => True) →
      EventuallyColdRoundedWitnesses (.bounded a) ρ T hρ base ζ
        (fun b v τ _ μ _ S ↦ sparseProbeQuarterActiveDensity b v τ S ε μ density)) := by
  let ratio := arm / reach ^ 2
  have hRatio : 0 < ratio := by dsimp only [ratio]; positivity
  obtain ⟨density, ε, hDensity, hε, hInsert⟩ :=
    exists_sparseProbeQuarterActiveDensity_bounded_of_coarseLosses
      (C := 54) (by norm_num) hζ hRatio hRatio hδ
  refine ⟨ε, density, hε, hDensity, ?_⟩
  intro hBudget
  have hHealing := tendsto_densityDilationHealingLength (.bounded a) ρ hρ hρ₀
  unfold EventuallyColdRoundedWitnesses at hBudget ⊢
  filter_upwards [hBudget] with nominal hnBudget
  filter_upwards [hnBudget, hPeriod, hHealing.eventually_ge_atTop ((base : ℝ) * nominal),
    hHealing.eventually_ge_atTop (1 : ℝ)] with i hiBudget hiPeriod hiScale hiK
  have hSide := (tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  filter_upwards [hiBudget, hSide.eventually_gt_atTop (4 * densityDilationHealingLength (.bounded a) (hρ i))]
    with box hbBudget hbSide
  intro b v τ K μ mesh m radius n L V hV hValid
  let a' := a.canonicalDilation (densityDilationScale (hρ i)) (canonicalKineticDilationAmplitude (densityDilationScale (hρ i)))
  have hVeq : v = .bounded a' := rfl
  let u := v.scatteringLength
  have hu : 0 < u := v.scatteringLength_pos
  have huK : u * K ^ 2 = 1 := by
    change u * (Real.sqrt u)⁻¹ ^ 2 = 1
    rw [inv_pow, Real.sq_sqrt hu.le, mul_inv_cancel₀ hu.ne']
  have hK : 0 < K := zero_lt_one.trans_le hiK
  have hMesh : m = n * L := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hm : 0 < m := mesh.siteCount_pos hBase
  have hradius : radius ≤ K := by
    have hRound : radius ∈ Ico nominal ((base : ℝ) * nominal) := by
      change torusMeshWidth b.side mesh.siteCount ∈ Ico nominal ((base : ℝ) * nominal)
      rw [mesh.torusMeshWidth_siteCount hBase]
      exact mesh.fineSide_mem
    exact hRound.2.le.trans hiScale
  let S := subperiodWitnessSites V hValid
  have hGrowth := sparseTorusGrowth_subperiodWitnessSites b.side hm hMesh V hV hValid
  let t := arm * K ^ 2
  let l := τ.val⁻¹ / 2 - t
  let R := reach * K
  have ht : 0 < t := by dsimp only [t]; positivity
  have hTBound : t ≤ K ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hArm₁
  have hTper : 4 * t ≤ τ.val⁻¹ := by
    apply (mul_le_mul_iff_right₀ hu).mp
    calc
      u * (4 * t) = (4 * arm) * (u * K ^ 2) := by dsimp only [t]; ring
      _ = 4 * arm := by rw [huK, mul_one]
      _ ≤ u * τ.val⁻¹ := hiPeriod
  have hl : 0 < l := by dsimp only [l]; linarith only [hTper, ht]
  have hClock : l + t = τ.val⁻¹ / 2 := sub_add_cancel _ _
  have hR : 0 < R := by dsimp only [R]; positivity
  have hTR : ratio * R ^ 2 = t := by
    dsimp only [ratio, R, t]
    field_simp [hReach.ne']
  have hRoom : t + t ≤ b.side.val ^ 2 := by
    have hSide' : 4 * K < b.side.val := hbSide
    have hSquare := pow_le_pow_left₀ (show 0 ≤ 4 * K by positivity) hSide'.le 2
    nlinarith only [hTBound, hSquare, sq_nonneg K]
  let f := (coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)).indicator (fun _ ↦ (1 : ℝ))
  obtain ⟨j, hj⟩ := exists_staticFieldActiveSector b (.bounded a') τ f (-(ε / radius ^ 2)) μ
  have hNative : BoundedQuarterSubperiodWitnessBudget δ ε arm reach b a' τ K μ S := hbBudget mesh V hV hValid
  obtain ⟨I, hI, home, D, copies, pass, hD, hDisj, hCopies, hPass, hNear, hCoarse, hReject, hBath⟩ :=
    hNative ht j hj
  let _ : Fintype I := hI
  rw [hVeq]
  exact hInsert b a' τ hm S hε.le le_rfl hl ht hClock hradius hbSide
    (hTBound.trans (by nlinarith only [sq_nonneg K])) hR hTR.le hTR.ge hRoom hGrowth j hj
    home D hD hDisj copies hCopies pass hPass hNear hCoarse hReject hBath

end
end BoseEinstein
