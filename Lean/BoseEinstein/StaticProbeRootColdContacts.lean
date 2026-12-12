import BoseEinstein.StaticProbeRootDirectField
import BoseEinstein.StaticProbeRootCenteredGeometry

/-! The cold replant has only bath contacts, with its exact one-body field left in the weight. -/

namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener OpenArmFreezeContext
open scoped ENNReal

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

set_option maxHeartbeats 1300000 in
/-- Each short half has at most one movable arm, so the new root has no same-time self-contact factor. -/
theorem staticProbeRoot_mutualFactor_eq_one (b : Box) (v : Interaction) (t : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (d : Fin 2)
    (j : Sym2 (RemainingArm (Frozen root))) (frozen : FrozenArm (Frozen root) → CanonicalSubperiodLift b)
    (live : RemainingArm (Frozen root) → CanonicalSubperiodLift b) :
    canonicalSubperiodLiftedFactor b v t τ σ (Frozen root) d (.inr (.inr j)) frozen live = 1 := by
  let F := Frozen root
  let assign := subperiodCanonicalAssignment τ σ d
  let read (_ : Fin b.particles × Fin 2) (_ : Unit) (s : CanonicalSubperiodLift b) :=
    openArmPinnedSamplePath b.side t s.2
  let P := subperiodArmPieces F d assign read
    (fun _ ↦ (measurable_openArmPinnedSamplePath b.side t).comp measurable_snd.snd)
  change P.factor subperiodArmInterval v t (.inr (.inr j)) ((), frozen) live = 1
  unfold PhysicalPieces.factor
  apply Finset.prod_eq_one
  intro k _
  have hNo : P.comparisonOwner k ≠ .inr (.inr j) := by
    let i₀ := k.1
    let i₁ := k.2.1.val
    have hRoot (i : Fin b.particles) (hi : assign i ∉ F) : assign i = root := by
      by_contra hn
      exact hi (Finset.mem_erase.mpr ⟨hn, Finset.mem_univ _⟩)
    have hOne (h₀ : assign i₀ ∉ F) (h₁ : assign i₁ ∉ F) : False :=
      k.2.1.property.ne (assign.injective ((hRoot i₀ h₀).trans (hRoot i₁ h₁).symm))
    unfold PhysicalPieces.comparisonOwner
    by_cases h₀ : assign i₀ ∈ F <;> by_cases h₁ : assign i₁ ∈ F
    · simp [P, subperiodArmPieces, i₀, i₁, h₀, h₁, openArmCutComparisonOwner]
    · simp [P, subperiodArmPieces, i₀, i₁, h₀, h₁, openArmCutComparisonOwner]
    · simp [P, subperiodArmPieces, i₀, i₁, h₀, h₁, openArmCutComparisonOwner]
    · exact (hOne h₀ h₁).elim
  simp only [hNo, ite_false]

set_option maxHeartbeats 1400000 in
/-- In a hard-sphere half branch, a physical cut factor is an indicator. -/
theorem staticProbeSubperiodLiftedFactor_hardSphere_binary (b : Box) (rad : {a : ℝ // 0 < a}) (t : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles)) (d : Fin 2)
    (j : Unit ⊕ (RemainingArm F ⊕ Sym2 (RemainingArm F)))
    (frozen : FrozenArm F → CanonicalSubperiodLift b) (live : RemainingArm F → CanonicalSubperiodLift b) :
    canonicalSubperiodLiftedFactor b (.hardSphere rad) t τ σ F d j frozen live = 0 ∨
      canonicalSubperiodLiftedFactor b (.hardSphere rad) t τ σ F d j frozen live = 1 := by
  classical
  let read (_ : Fin b.particles × Fin 2) (_ : Unit) (s : CanonicalSubperiodLift b) :=
    openArmPinnedSamplePath b.side t s.2
  let P := subperiodArmPieces F d (subperiodCanonicalAssignment τ σ d) read
    (fun _ ↦ (measurable_openArmPinnedSamplePath b.side t).comp measurable_snd.snd)
  let f (k : OpenArmCutComparison (fun _ : Fin b.particles ↦ Unit)) :=
    if P.comparisonOwner k = j then P.comparison subperiodArmInterval (.hardSphere rad) t k ((), frozen) live else 1
  have hF (k : OpenArmCutComparison (fun _ : Fin b.particles ↦ Unit)) : f k = 0 ∨ f k = 1 := by
    unfold f
    split_ifs
    · simp only [PhysicalPieces.comparison, openArmCanonicalPairWeight]
      by_cases h : (P.path k.1 k.2.2.1 ((), frozen) live, P.path k.2.1.val k.2.2.2 ((), frozen) live) ∈
          (openArmCanonicalContact b.side ((subperiodArmInterval k.1 k.2.2.1).overlap
            (subperiodArmInterval k.2.1.val k.2.2.2)) rad.val)ᶜ
      · exact Or.inr (by rw [indicator_of_mem h]; exact ENNReal.ofReal_one)
      · exact Or.inl (by rw [indicator_of_notMem h]; exact ENNReal.ofReal_zero)
    · exact Or.inr rfl
  have hProd : canonicalSubperiodLiftedFactor b (.hardSphere rad) t τ σ F d j frozen live =
      ∏ k, f k := by
    unfold canonicalSubperiodLiftedFactor PhysicalPieces.factor
    dsimp only [f, P]
    congr!
  rw [hProd]
  by_cases h : ∃ k, f k = 0
  · obtain ⟨k, hk⟩ := h
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ k) hk)
  · exact Or.inr (Finset.prod_eq_one (fun k _ ↦ (hF k).resolve_left (fun hk ↦ h ⟨k, hk⟩)))

/-- The two hard-sphere factors that test the new root against the frozen bath. -/
def staticProbeRootBathWeight (b : Box) (rad : {a : ℝ // 0 < a}) (t : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (frozen : FrozenArm (Frozen root) → CanonicalSubperiodLift b)
    (live : RemainingArm (Frozen root) → CanonicalSubperiodLift b) : ℝ≥0∞ :=
  let own (d : Fin 2) := ∏ j : RemainingArm (Frozen root),
    canonicalSubperiodLiftedFactor b (.hardSphere rad) t τ σ (Frozen root) d (.inr (.inl j)) frozen (fun _ ↦ live j)
  own 0 * own 1

set_option maxHeartbeats 1000000 in
theorem measurable_staticProbeRootBathWeight (b : Box) (rad : {a : ℝ // 0 < a}) (t : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (frozen : FrozenArm (Frozen root) → CanonicalSubperiodLift b) :
    Measurable (staticProbeRootBathWeight b rad t τ σ root frozen) := by
  let F := Frozen root
  have hOwn (d : Fin 2) (j : RemainingArm F) : Measurable (fun a : RemainingArm F → CanonicalSubperiodLift b ↦
      canonicalSubperiodLiftedFactor b (.hardSphere rad) t τ σ F d (.inr (.inl j)) frozen (fun _ ↦ a j)) := by
    let Q (a : RemainingArm F → CanonicalSubperiodLift b) :
        (FrozenArm F → CanonicalSubperiodLift b) × (RemainingArm F → CanonicalSubperiodLift b) :=
      (frozen, fun _ ↦ a j)
    have hQ : Measurable Q := measurable_const.prodMk (Measurable.of_eval fun _ ↦ measurable_pi_apply j)
    let W (p : (FrozenArm F → CanonicalSubperiodLift b) × (RemainingArm F → CanonicalSubperiodLift b)) :=
      canonicalSubperiodLiftedFactor b (.hardSphere rad) t τ σ F d (.inr (.inl j)) p.1 p.2
    have hW : Measurable W := measurable_canonicalSubperiodLiftedFactor b (.hardSphere rad) t τ σ F d (.inr (.inl j))
    change Measurable (W ∘ Q)
    exact hW.comp hQ
  exact (Finset.measurable_prod _ (fun j _ ↦ hOwn 0 j)).mul (Finset.measurable_prod _ (fun j _ ↦ hOwn 1 j))

/-- The replant avoids all hard-sphere contacts with the frozen bath. -/
def staticProbeRootBathClear (b : Box) (rad : {a : ℝ // 0 < a}) (t : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (frozen : FrozenArm (Frozen root) → CanonicalSubperiodLift b) :
    Set (RemainingArm (Frozen root) → CanonicalSubperiodLift b) :=
  {live | staticProbeRootBathWeight b rad t τ σ root frozen live = 1}

theorem measurableSet_staticProbeRootBathClear (b : Box) (rad : {a : ℝ // 0 < a}) (t : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (frozen : FrozenArm (Frozen root) → CanonicalSubperiodLift b) :
    MeasurableSet (staticProbeRootBathClear b rad t τ σ root frozen) :=
  measurableSet_eq_fun (measurable_staticProbeRootBathWeight b rad t τ σ root frozen) measurable_const

set_option maxHeartbeats 1250000 in
/-- Away from bath contacts the short-root interaction drops out exactly. -/
theorem staticProbeLivePathWeight_hardSphere_eq_indicator (b : Box) (rad : {a : ℝ // 0 < a}) (t : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (w : Torus b.side → ℝ)
    (frozen : FrozenArm (Frozen root) → CanonicalSubperiodLift b)
    (live : RemainingArm (Frozen root) → CanonicalSubperiodLift b) :
    staticProbeLivePathWeight b (.hardSphere rad) t τ σ (Frozen root) w frozen live =
      (staticProbeRootBathClear b rad t τ σ root frozen).indicator
        (fun a ↦ ∏ j : RemainingArm (Frozen root),
          wholePeriodFieldWeight (b.withParticles 1) t w (openArmPinnedSamplePath b.side t (a j).2)) live := by
  let F := Frozen root
  let f (d : Fin 2) (j : RemainingArm F) := canonicalSubperiodLiftedFactor b (.hardSphere rad) t τ σ F d
    (.inr (.inl j)) frozen (fun _ ↦ live j)
  have hNoMutual (d : Fin 2) :
      (∏ j : Sym2 (RemainingArm F), canonicalSubperiodLiftedFactor b (.hardSphere rad) t τ σ F d
        (.inr (.inr j)) frozen live) = 1 :=
    Finset.prod_eq_one fun j _ ↦ staticProbeRoot_mutualFactor_eq_one b _ _ τ σ root d j frozen live
  have hOwn (d : Fin 2) : (∏ j, f d j) = 0 ∨ (∏ j, f d j) = 1 := by
    by_cases hz : ∃ j, f d j = 0
    · obtain ⟨j, hj⟩ := hz
      exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ j) hj)
    · exact Or.inr (Finset.prod_eq_one fun j _ ↦
        (staticProbeSubperiodLiftedFactor_hardSphere_binary b rad t τ σ F d (.inr (.inl j)) frozen
          (fun _ ↦ live j)).resolve_left fun hj ↦ hz ⟨j, hj⟩)
  let B := staticProbeRootBathWeight b rad t τ σ root frozen live
  have hB : B = 0 ∨ B = 1 := by
    change (∏ j, f 0 j) * (∏ j, f 1 j) = 0 ∨ (∏ j, f 0 j) * (∏ j, f 1 j) = 1
    rcases hOwn 0 with h₀ | h₀ <;> rcases hOwn 1 with h₁ | h₁ <;> simp only [h₀, h₁, zero_mul, mul_zero, one_mul, true_or, or_true]
  dsimp only [staticProbeLivePathWeight]
  rw [hNoMutual 0, hNoMutual 1, one_mul, mul_one]
  change B * _ = _
  rcases hB with hz | ho
  · have h : live ∉ staticProbeRootBathClear b rad t τ σ root frozen := by
      change B ≠ 1
      rw [hz]
      exact zero_ne_one
    rw [hz, zero_mul, indicator_of_notMem h]
  · have h : live ∈ staticProbeRootBathClear b rad t τ σ root frozen := ho
    rw [ho, one_mul, indicator_of_mem h]

end
end BoseEinstein
