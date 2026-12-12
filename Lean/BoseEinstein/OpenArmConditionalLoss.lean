import BoseEinstein.ArmSelectionBound

/-!
# Loss of passing sites in the open-arm expansion

A passing site can become bad only if a surviving arm from that site
is selected in the positive expansion. Disjoint candidate sets turn
simultaneous site loss into simultaneous inclusion of distinct arms.
-/

namespace BoseEinstein

noncomputable section

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]

open scoped BigOperators

/-- The probability that each tested site loses an arm is at most the
number of candidate tuples times the joint inclusion bound for a tuple. -/
theorem openArm_lossProbability_le {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (W : Finset V → ℝ) (hW : ∀ S, 0 < W S)
    (hStep : ∀ S i, i ∈ S → W S ≤ (3 / 2) * W (S.erase i))
    (candidates : J → Finset V)
    (hDisjoint : Pairwise fun i j ↦ Disjoint (candidates i) (candidates j))
    (K : ℕ) (hCard : ∀ j, (candidates j).card ≤ K) :
    (∑ s : V → Bool, if ∀ j, ∃ i ∈ candidates j, s i = true then
      cuttingLabelProbability (fun _ ↦ q) s * W (selectedArmLabels s) else 0) /
      (∑ s : V → Bool, cuttingLabelProbability (fun _ ↦ q) s * W (selectedArmLabels s)) ≤
      ((K : ℝ) * (3 * q)) ^ Fintype.card J := by
  classical
  let weight (s : V → Bool) :=
    cuttingLabelProbability (fun _ ↦ q) s * W (selectedArmLabels s)
  let Z := ∑ s, weight s
  let Choice := ∀ j, ↥(candidates j)
  let arms (c : Choice) : Finset V := Finset.univ.image (fun j ↦ (c j : V))
  have hWeight (s : V → Bool) : 0 ≤ weight s :=
    mul_nonneg (cuttingLabelProbability_nonneg _ (fun _ ↦ hq₀) (fun _ ↦ by linarith) _)
      (hW _).le
  have hZ : 0 < Z := by
    let s₀ : V → Bool := fun _ ↦ false
    have hPos : 0 < weight s₀ := by
      apply mul_pos _ (hW _)
      apply Finset.prod_pos
      intro i _
      change 0 < 1 - q
      linarith
    exact hPos.trans_le (Finset.single_le_sum (fun s _ ↦ hWeight s) (Finset.mem_univ s₀))
  have hArms (c : Choice) : (arms c).card = Fintype.card J := by
    have hInj : Function.Injective (fun j ↦ (c j : V)) := by
      intro i j hij
      by_contra hne
      change (c i : V) = (c j : V) at hij
      have hmj : (c i : V) ∈ candidates j := by
        rw [hij]
        exact (c j).property
      exact Finset.disjoint_left.mp (hDisjoint hne) (c i).property hmj
    dsimp only [arms]
    rw [Finset.card_image_of_injective _ hInj, Finset.card_univ]
  have hChoice : (Fintype.card Choice : ℝ) ≤ (K : ℝ) ^ Fintype.card J := by
    have hNat : Fintype.card Choice ≤ K ^ Fintype.card J := by
      rw [show Fintype.card Choice = ∏ j, (candidates j).card by simp [Choice, Fintype.card_pi]]
      calc
        _ ≤ ∏ _j : J, K := Finset.prod_le_prod (fun j _ ↦ hCard j)
        _ = _ := by simp
    exact_mod_cast hNat
  let inclusion (c : Choice) (s : V → Bool) :=
    if ∀ i ∈ arms c, s i = true then weight s else 0
  have hInclusionNonneg (c : Choice) (s : V → Bool) : 0 ≤ inclusion c s := by
    unfold inclusion
    split
    · exact hWeight s
    · rfl
  have hCover (s : V → Bool) :
      (if ∀ j, ∃ i ∈ candidates j, s i = true then weight s else 0) ≤
        ∑ c, inclusion c s := by
    split
    next hs =>
      let c : Choice := fun j ↦ ⟨(hs j).choose, (hs j).choose_spec.1⟩
      have hc : ∀ i ∈ arms c, s i = true := by
        intro i hi
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
        exact (hs j).choose_spec.2
      have heq : inclusion c s = weight s := ite_eq_left hc
      rw [← heq]
      exact Finset.single_le_sum (fun a _ ↦ hInclusionNonneg a s) (Finset.mem_univ c)
    next _ =>
      exact Finset.sum_nonneg fun c _ ↦ hInclusionNonneg c s
  have hTerm (c : Choice) : (∑ s, inclusion c s) ≤ (3 * q) ^ Fintype.card J * Z := by
    rw [← hArms c]
    apply (div_le_iff₀ hZ).mp
    exact armSelection_inclusionProbability_le hq₀ hq₁ W hW hStep (arms c)
  apply (div_le_iff₀ hZ).mpr
  change (∑ s : V → Bool, if ∀ j, ∃ i ∈ candidates j, s i = true then weight s else 0) ≤ _
  calc
    _ ≤ ∑ s, ∑ c, inclusion c s := Finset.sum_le_sum (fun s _ ↦ hCover s)
    _ = ∑ c, ∑ s, inclusion c s := Finset.sum_comm
    _ ≤ ∑ _c : Choice, (3 * q) ^ Fintype.card J * Z := Finset.sum_le_sum (fun c _ ↦ hTerm c)
    _ ≤ ((K : ℝ) * (3 * q)) ^ Fintype.card J * Z := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_pow (K : ℝ) (3 * q), mul_assoc]
      exact mul_le_mul_of_nonneg_right hChoice (by positivity)

end
end BoseEinstein
