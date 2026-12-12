import BoseEinstein.OpenArmConditionalCounts
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Total connected activity at an open arm

The activity bound for a single edge family and the degree-based count
give a geometric bound after grouping connected families by the number
of incident arms. The resulting smallness condition is the hypothesis
in the component partition positivity theorem.
-/

namespace BoseEinstein

open scoped BigOperators

noncomputable section

private theorem openArm_geometric_tail_le (z : ℝ) (hz : 0 ≤ z) (hzSmall : z ≤ 1 / 3)
    (M : ℕ) : (∑ j ∈ Finset.Icc 2 M, z ^ j) ≤ 1 / 2 := by
  let range := Finset.Icc 2 M
  let shift (j : ℕ) := j - 2
  have hInj : Set.InjOn shift (↑range : Set ℕ) := by
    intro a ha b hb hab
    have ha₂ := (Finset.mem_Icc.mp (show a ∈ Finset.Icc 2 M from ha)).1
    have hb₂ := (Finset.mem_Icc.mp (show b ∈ Finset.Icc 2 M from hb)).1
    change a - 2 = b - 2 at hab
    omega
  have hz₁ : z < 1 := by linarith
  have hSummable := (summable_geometric_of_lt_one hz hz₁).mul_left (z ^ 2)
  calc
    _ = ∑ j ∈ range.image shift, z ^ 2 * z ^ j := by
      rw [Finset.sum_image hInj]
      apply Finset.sum_congr rfl
      intro j hj
      have hj₂ := (Finset.mem_Icc.mp (show j ∈ Finset.Icc 2 M from hj)).1
      rw [← pow_add]
      congr 1
      dsimp only [shift]
      omega
    _ ≤ ∑' j : ℕ, z ^ 2 * z ^ j := hSummable.sum_le_tsum _ (fun j _ ↦ by positivity)
    _ = z ^ 2 / (1 - z) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hz hz₁, div_eq_mul_inv]
    _ ≤ _ := by
      apply (div_le_iff₀ (sub_pos.mpr hz₁)).mpr
      nlinarith [mul_nonneg hz (sub_nonneg.mpr hzSmall)]

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

set_option maxHeartbeats 1000000 in
/-- Uniform bounds on the individual connected activities and on incident
degree give the small total activity condition used for positivity. -/
theorem openArmComponentWeight_small_of_degree (ends : E → Finset V) (edges : Finset E)
    (hEnds : ∀ e ∈ edges, (ends e).card = 2)
    (Δ : ℕ) (hDegree : ∀ a, (edges.filter fun e ↦ a ∈ ends e).card ≤ Δ)
    (weight : Finset E → ℝ) {q : ℝ} (hq : 0 ≤ q)
    (hqSmall : 2 * (2 : ℝ) ^ (2 * Δ) * q ≤ 1 / 3)
    (hWeight : ∀ F ⊆ edges, |weight F| ≤ q ^ (openArmSupport ends F).card)
    (D : Finset V) (i : V) :
    (∑ S ∈ componentSupports D i,
      |openArmComponentWeight ends edges weight S| * (2 : ℝ) ^ (S.card - 1)) ≤ 1 / 2 := by
  classical
  let C := componentSupports D i
  let partners := openArmConnectedSubsets ends edges
  let Pair := (_ : Finset V) × Finset E
  let P : Finset Pair := C.sigma partners
  let R := Finset.Icc 2 D.card
  let layer (j : ℕ) := P.filter (fun p ↦ p.1.card = j)
  have hC (S : Finset V) : S ∈ C ↔ S ⊆ D ∧ i ∈ S ∧ 2 ≤ S.card := by
    simp [C, componentSupports]
  have hPartner (S : Finset V) (F : Finset E) : F ∈ partners S ↔
      F ⊆ edges ∧ OpenArmConnected ends F ∧ openArmSupport ends F = S := by
    simp [partners, openArmConnectedSubsets]
  have hP (p : Pair) : p ∈ P ↔ (p.1 ⊆ D ∧ i ∈ p.1 ∧ 2 ≤ p.1.card) ∧
      (p.2 ⊆ edges ∧ OpenArmConnected ends p.2 ∧ openArmSupport ends p.2 = p.1) := by
    rw [show p ∈ P ↔ p.1 ∈ C ∧ p.2 ∈ partners p.1 from Finset.mem_sigma,
      hC, hPartner]
  have hRange (p : Pair) (hp : p ∈ P) : p.1.card ∈ R :=
    Finset.mem_Icc.mpr ⟨((hP p).mp hp).1.2.2, Finset.card_le_card ((hP p).mp hp).1.1⟩
  have hPoint (S : Finset V) :
      |openArmComponentWeight ends edges weight S| * (2 : ℝ) ^ (S.card - 1) ≤
        ∑ _F ∈ partners S, (2 * q) ^ S.card := by
    calc
      _ ≤ (∑ F ∈ partners S, |weight F|) * (2 : ℝ) ^ (S.card - 1) :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ F ∈ partners S, |weight F| * (2 : ℝ) ^ (S.card - 1) := Finset.sum_mul ..
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro F hF
        obtain ⟨hFE, _, hSup⟩ := (hPartner S F).mp hF
        have hAbs := hWeight F hFE
        rw [hSup] at hAbs
        calc
          _ ≤ q ^ S.card * (2 : ℝ) ^ (S.card - 1) :=
            mul_le_mul_of_nonneg_right hAbs (by positivity)
          _ ≤ q ^ S.card * (2 : ℝ) ^ S.card :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
              (pow_nonneg hq _)
          _ = _ := by rw [mul_pow, mul_comm]
  have hCard (j : ℕ) : (layer j).card ≤ ((2 : ℕ) ^ (2 * Δ)) ^ j := by
    let edgeFamily (p : Pair) := p.2
    have hInj : Set.InjOn edgeFamily (↑(layer j) : Set Pair) := by
      intro p hp p' hp' hEq
      have hPair := ((hP p).mp ((Finset.mem_filter.mp hp).1)).2.2.2
      have hPair' := ((hP p').mp ((Finset.mem_filter.mp hp').1)).2.2.2
      have hFirst : p.1 = p'.1 := hPair.symm.trans ((congrArg (openArmSupport ends) hEq).trans hPair')
      exact Sigma.ext hFirst (heq_of_eq hEq)
    have hIncluded : (layer j).image edgeFamily ⊆ openArmRootedEdgeFamilies ends edges i j := by
      intro F hF
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hF
      have ⟨hpP, hpj⟩ := Finset.mem_filter.mp hp
      obtain ⟨⟨_, hi, _⟩, ⟨he, hc, hSup⟩⟩ := (hP p).mp hpP
      simp only [edgeFamily, openArmRootedEdgeFamilies, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨he, hc, hSup.symm ▸ hi, hSup.symm ▸ hpj⟩
    calc
      _ = ((layer j).image edgeFamily).card := (Finset.card_image_of_injOn hInj).symm
      _ ≤ (openArmRootedEdgeFamilies ends edges i j).card := Finset.card_le_card hIncluded
      _ ≤ _ := openArmRootedEdgeFamilies_card_le ends edges hEnds Δ hDegree i j
  have hBySize (j : ℕ) :
      (∑ p ∈ layer j, (2 * q) ^ p.1.card) ≤ (2 * (2 : ℝ) ^ (2 * Δ) * q) ^ j := by
    calc
      _ = ∑ _p ∈ layer j, (2 * q) ^ j := Finset.sum_congr rfl (fun p hp ↦ by
        rw [(Finset.mem_filter.mp hp).2])
      _ = ((layer j).card : ℝ) * (2 * q) ^ j := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ (2 * Δ)) ^ j * (2 * q) ^ j :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hCard j) (by positivity)
      _ = _ := by
        rw [← mul_pow]
        congr 1
        ring
  calc
    _ ≤ ∑ S ∈ C, ∑ _F ∈ partners S, (2 * q) ^ S.card :=
      Finset.sum_le_sum fun S _ ↦ hPoint S
    _ = ∑ p ∈ P, (2 * q) ^ p.1.card := by
      symm
      exact Finset.sum_sigma C partners (fun p ↦ (2 * q) ^ p.1.card)
    _ = ∑ j ∈ R, ∑ p ∈ layer j, (2 * q) ^ p.1.card := by
      symm
      exact Finset.sum_fiberwise_of_maps_to hRange _
    _ ≤ ∑ j ∈ R, (2 * (2 : ℝ) ^ (2 * Δ) * q) ^ j :=
      Finset.sum_le_sum fun j _ ↦ hBySize j
    _ ≤ _ := openArm_geometric_tail_le _ (by positivity) hqSmall _

end
end BoseEinstein
