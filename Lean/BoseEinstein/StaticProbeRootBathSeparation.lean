import BoseEinstein.StaticProbeRootColdContacts

/-! Physical equal-time bath separation implies the hard-sphere root-survival test. -/

namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener OpenArmFreezeContext
open scoped ENNReal

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

private theorem subperiodArmInterval_globalTime (b : Box) (i : Fin b.particles) (u : Unit) (s : Time) :
    (subperiodArmInterval i u).globalTime s = s := by
  apply Subtype.ext
  change 0 + (1 - 0) * (s : ℝ) = s
  ring

private theorem not_mem_subperiodArmContact_of_separated (b : Box) (i j : Fin b.particles)
    (k m : Unit) (R : ℝ) (a z : ConfigurationPath 1 b.side)
    (h : ∀ s : Time, R < torusDistance b.side (a s 0) (z s 0)) :
    (a, z) ∉ openArmCanonicalContact b.side
      ((subperiodArmInterval i k).overlap (subperiodArmInterval j m)) R := by
  rintro ⟨n, ⟨u, v⟩, hOverlap, hDist⟩
  have huv : u = v := by
    by_cases hn : n = 0
    · simpa only [OpenArmCutInterval.overlap, hn, ite_true, mem_ofPred_eq,
        subperiodArmInterval_globalTime] using hOverlap
    · simp only [OpenArmCutInterval.overlap, hn, ite_false, mem_empty_iff_false] at hOverlap
  subst v
  exact (not_le_of_gt (h u)) hDist

set_option maxHeartbeats 1800000 in
/-- Checking the newly planted path against every frozen bath arm at the
same physical time certifies its exact hard-sphere survival. -/
theorem staticProbeRootBathClear_of_equalTime_separation (b : Box) (rad : {a : ℝ // 0 < a}) (t : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (frozen : FrozenArm (Frozen root) → CanonicalSubperiodLift b)
    (live : RemainingArm (Frozen root) → CanonicalSubperiodLift b)
    (hSep : ∀ (d : Fin 2) (j : FrozenArm (Frozen root)), j.val.2 = d → ∀ s : Time,
      rad.val < torusDistance b.side
        (openArmPinnedSamplePath b.side t (live (subperiodRootArmEquiv b root d)).2 s 0)
        (openArmPinnedSamplePath b.side t (frozen j).2 s 0)) :
    live ∈ staticProbeRootBathClear b rad t τ σ root frozen := by
  let F := Frozen root
  let θ := subperiodRootArmEquiv b root
  let path (s : CanonicalSubperiodLift b) := openArmPinnedSamplePath b.side t s.2
  have hOwn (d : Fin 2) (u : RemainingArm F) :
      canonicalSubperiodLiftedFactor b (.hardSphere rad) t τ σ F d (.inr (.inl u)) frozen (fun _ ↦ live u) = 1 := by
    let assign := subperiodCanonicalAssignment τ σ d
    let read (_ : Fin b.particles × Fin 2) (_ : Unit) (s : CanonicalSubperiodLift b) := path s
    let P := subperiodArmPieces F d assign read
      (fun _ ↦ (measurable_openArmPinnedSamplePath b.side t).comp measurable_snd.snd)
    change P.factor subperiodArmInterval (.hardSphere rad) t (.inr (.inl u)) ((), frozen) (fun _ ↦ live u) = 1
    unfold PhysicalPieces.factor
    apply Finset.prod_eq_one
    intro q _
    by_cases hq : P.comparisonOwner q = .inr (.inl u)
    · rw [ite_eq_left hq]
      let i₀ := q.1
      let i₁ := q.2.1.val
      let s₀ := q.2.2.1
      let s₁ := q.2.2.2
      have hRoot (i : Fin b.particles) (hi : assign i ∉ F) : assign i = root := by
        by_contra hn
        exact hi (Finset.mem_erase.mpr ⟨hn, Finset.mem_univ _⟩)
      have hOne (h₀ : assign i₀ ∉ F) (h₁ : assign i₁ ∉ F) : False :=
        q.2.1.property.ne (assign.injective ((hRoot i₀ h₀).trans (hRoot i₁ h₁).symm))
      let a := P.path i₀ s₀ ((), frozen) (fun _ ↦ live u)
      let z := P.path i₁ s₁ ((), frozen) (fun _ ↦ live u)
      have hDist (s : Time) : rad.val < torusDistance b.side (a s 0) (z s 0) := by
        unfold PhysicalPieces.comparisonOwner at hq
        by_cases h₀ : assign i₀ ∈ F <;> by_cases h₁ : assign i₁ ∈ F
        · simp [P, subperiodArmPieces, i₀, i₁, h₀, h₁, openArmCutComparisonOwner] at hq
        · have huv : (⟨(assign i₁, d), h₁⟩ : RemainingArm F) = u := by
            simpa [P, subperiodArmPieces, i₀, i₁, h₀, h₁, openArmCutComparisonOwner] using hq
          have hu : u = θ d := huv.symm.trans (Subtype.ext (Prod.ext (hRoot i₁ h₁) rfl))
          have ha : a = path (frozen ⟨(assign i₀, d), h₀⟩) := by
            simp only [a, P, PhysicalPieces.path, subperiodArmPieces, h₀, dite_true, read]
          have hz : z = path (live (θ d)) := by
            simp only [z, P, PhysicalPieces.path, subperiodArmPieces, h₁, dite_false, read, Sum.elim_inr, hu]
          rw [ha, hz, torusDistance_comm]
          exact hSep d ⟨(assign i₀, d), h₀⟩ rfl s
        · have huv : (⟨(assign i₀, d), h₀⟩ : RemainingArm F) = u := by
            simpa [P, subperiodArmPieces, i₀, i₁, h₀, h₁, openArmCutComparisonOwner] using hq
          have hu : u = θ d := huv.symm.trans (Subtype.ext (Prod.ext (hRoot i₀ h₀) rfl))
          have ha : a = path (live (θ d)) := by
            simp only [a, P, PhysicalPieces.path, subperiodArmPieces, h₀, dite_false, read, Sum.elim_inr, hu]
          have hz : z = path (frozen ⟨(assign i₁, d), h₁⟩) := by
            simp only [z, P, PhysicalPieces.path, subperiodArmPieces, h₁, dite_true, read]
          rw [ha, hz]
          exact hSep d ⟨(assign i₁, d), h₁⟩ rfl s
        · exact (hOne h₀ h₁).elim
      have hClear := not_mem_subperiodArmContact_of_separated b i₀ i₁ s₀ s₁ rad.val a z hDist
      change ENNReal.ofReal
        (((openArmCanonicalContact b.side ((subperiodArmInterval i₀ s₀).overlap
          (subperiodArmInterval i₁ s₁)) rad.val)ᶜ.indicator (fun _ ↦ (1 : ℝ))) (a, z)) = 1
      rw [indicator_of_mem hClear, ENNReal.ofReal_one]
    · exact ite_eq_right hq
  change staticProbeRootBathWeight b rad t τ σ root frozen live = 1
  have hProd (d : Fin 2) :
      (∏ u : RemainingArm F, canonicalSubperiodLiftedFactor b (.hardSphere rad) t τ σ F d
        (.inr (.inl u)) frozen (fun _ ↦ live u)) = 1 :=
    Finset.prod_eq_one fun u _ ↦ hOwn d u
  change (∏ u : RemainingArm F, canonicalSubperiodLiftedFactor b (.hardSphere rad) t τ σ F 0
      (.inr (.inl u)) frozen (fun _ ↦ live u)) *
    (∏ u : RemainingArm F, canonicalSubperiodLiftedFactor b (.hardSphere rad) t τ σ F 1
      (.inr (.inl u)) frozen (fun _ ↦ live u)) = 1
  rw [hProd 0, hProd 1, one_mul]

end
end BoseEinstein
