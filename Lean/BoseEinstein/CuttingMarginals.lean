import BoseEinstein.CuttingCollarEntropy

/-!
# Marginal entropy and integrable observables for discrete outcomes
-/

namespace BoseEinstein

noncomputable section

/-- Sum the weights over the outcomes giving a prescribed marginal outcome. -/
def discreteMarginal {A B : Type*} (key : A → B) (p : A → ℝ) (b : B) : ℝ :=
  ∑' a : {a // key a = b}, p a.val

theorem discreteMarginal_nonneg {A B : Type*} (key : A → B) {p : A → ℝ}
    (hp : ∀ a, 0 ≤ p a) (b : B) : 0 ≤ discreteMarginal key p b :=
  tsum_nonneg (fun a ↦ hp a.val)

theorem discreteMarginal_hasSum {A B : Type*} (key : A → B) {p : A → ℝ} {c : ℝ}
    (hP : HasSum p c) : HasSum (discreteMarginal key p) c :=
  hP.tsum_fiberwise key

private theorem discreteMarginal_fiber_mul {A B : Type*} (key : A → B) {p : A → ℝ}
    (hP : Summable p) (g : B → ℝ) (b : B) :
    HasSum (fun a : {a // key a = b} ↦ p a.val * g (key a.val)) (discreteMarginal key p b * g b) := by
  have h := ((hP.subtype {a | key a = b}).hasSum.mul_right (g b))
  exact h.congr_fun (fun a ↦ by rw [a.property]; rfl)

/-- Forward the expectation of an observable that depends only on the marginal outcome. -/
theorem hasSum_discreteMarginal_mul {A B : Type*} (key : A → B) {p : A → ℝ}
    (hP : Summable p) (g : B → ℝ) {c : ℝ} (h : HasSum (fun a ↦ p a * g (key a)) c) :
    HasSum (fun b ↦ discreteMarginal key p b * g b) c := by
  have h' := h.tsum_fiberwise key
  exact h'.congr_fun (fun b ↦ (discreteMarginal_fiber_mul key hP g b).tsum_eq.symm)

set_option maxHeartbeats 700000 in
private theorem hasSum_mul_of_discreteMarginal {A B : Type*} (key : A → B) {p : A → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hP : Summable p) (g : B → ℝ) (hg : ∀ b, 0 ≤ g b)
    {c : ℝ} (h : HasSum (fun b ↦ discreteMarginal key p b * g b) c) :
    HasSum (fun a ↦ p a * g (key a)) c := by
  let F (z : Σ b : B, {a // key a = b}) := p z.2.val * g (key z.2.val)
  have hRow (b : B) : HasSum (fun a ↦ F ⟨b, a⟩) (discreteMarginal key p b * g b) :=
    discreteMarginal_fiber_mul key hP g b
  have hnn (z : Σ b : B, {a // key a = b}) : 0 ≤ F z :=
    mul_nonneg (hp z.2.val) (hg (key z.2.val))
  have hEq : (fun b : B ↦ ∑' a : {a // key a = b}, F ⟨b, a⟩) =
      (fun b ↦ discreteMarginal key p b * g b) := funext (fun b ↦ (hRow b).tsum_eq)
  have hOuter : Summable (fun b : B ↦ ∑' a : {a // key a = b}, F ⟨b, a⟩) := by
    rw [hEq]
    exact h.summable
  have hM : Summable F := (summable_sigma_of_nonneg hnn).2 ⟨fun b ↦ (hRow b).summable, hOuter⟩
  have hF : HasSum F c := h.sigma_of_hasSum hRow hM
  exact (Equiv.sigmaFiberEquiv key).hasSum_iff.mp hF

set_option maxHeartbeats 700000 in
private theorem discreteMarginal_reference_product_summable {A B : Type*} (key : A → B)
    (q : A → ℝ) (hq : ∀ a, 0 ≤ q a) (r : B → ℝ) (hr : ∀ b, 0 ≤ r b) (hR : HasSum r 1)
    (hQ : ∀ b, Summable (fun a : {a // key a = b} ↦ q a.val) ∧ discreteMarginal key q b ≤ 1) :
    Summable (fun a ↦ r (key a) * q a) ∧ (∑' a, r (key a) * q a) ≤ 1 := by
  let F (a : A) := r (key a) * q a
  let G := discreteMarginal key q
  have hRow (b : B) : HasSum (fun a : {a // key a = b} ↦ F a.val) (r b * G b) := by
    refine ((hQ b).1.hasSum.mul_left (r b)).congr_fun ?_
    intro a
    change r (key a.val) * q a.val = r b * q a.val
    rw [a.property]
  have hBG (b : B) : 0 ≤ r b * G b := mul_nonneg (hr b) (discreteMarginal_nonneg key hq b)
  have hLe (b : B) : r b * G b ≤ r b := mul_le_of_le_one_right (hr b) (hQ b).2
  have hS := hR.summable.of_nonneg_of_le hBG hLe
  let K (z : Σ b : B, {a // key a = b}) := F z.2.val
  have hn (z : Σ b : B, {a // key a = b}) : 0 ≤ K z :=
    mul_nonneg (hr (key z.2.val)) (hq z.2.val)
  have hEq : (fun b : B ↦ ∑' a : {a // key a = b}, K ⟨b, a⟩) =
      (fun b ↦ r b * G b) := funext (fun b ↦ (hRow b).tsum_eq)
  have hOuter : Summable (fun b : B ↦ ∑' a : {a // key a = b}, K ⟨b, a⟩) := by
    rw [hEq]
    exact hS
  have hK : Summable K := (summable_sigma_of_nonneg hn).2 ⟨fun b ↦ (hRow b).summable, hOuter⟩
  have hKS : HasSum K (∑' b, r b * G b) := hS.hasSum.sigma_of_hasSum hRow hK
  have hF : HasSum F (∑' b, r b * G b) := (Equiv.sigmaFiberEquiv key).hasSum_iff.mp hKS
  refine ⟨hF.summable, ?_⟩
  change (∑' a, F a) ≤ 1
  rw [hF.tsum_eq]
  exact hasSum_le hLe hS.hasSum hR

set_option maxHeartbeats 650000 in
/-- A conditional reference of mass at most one in each fiber bounds the
entropy lost when retaining only the marginal outcome. -/
theorem entropy_le_discreteMarginal_entropy_add_reference {A B : Type*}
    (key : A → B) (p q : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hP : HasSum p 1) (hq : ∀ a, 0 < q a)
    (hQ : ∀ b, Summable (fun a : {a // key a = b} ↦ q a.val) ∧ discreteMarginal key q b ≤ 1)
    (hS : Summable (fun b ↦ Real.negMulLog (discreteMarginal key p b)))
    {c : ℝ} (hC : HasSum (fun a ↦ p a * -Real.log (q a)) c) :
    Summable (fun a ↦ Real.negMulLog (p a)) ∧
      (∑' a, Real.negMulLog (p a)) ≤ (∑' b, Real.negMulLog (discreteMarginal key p b)) + c := by
  let r := discreteMarginal key p
  let R (a : A) := r (key a) * q a
  have hr := discreteMarginal_nonneg key hp
  have hR := discreteMarginal_hasSum key hP
  have hr₁ (b : B) : r b ≤ 1 := le_hasSum hR b (fun b' _ ↦ hr b')
  have hk (b : B) : 0 ≤ -Real.log (r b) := neg_nonneg.mpr (Real.log_nonpos (hr b) (hr₁ b))
  have hE : HasSum (fun a ↦ p a * -Real.log (r (key a))) (∑' b, Real.negMulLog (r b)) := by
    apply hasSum_mul_of_discreteMarginal key hp hP.summable (fun b ↦ -Real.log (r b)) hk
    exact hS.hasSum.congr_fun (fun b ↦ by unfold r Real.negMulLog; ring)
  obtain ⟨hRS, hR₁⟩ := discreteMarginal_reference_product_summable key q (fun a ↦ (hq a).le) r hr hR hQ
  let F (a : A) := p a * -Real.log (r (key a)) + p a * -Real.log (q a) + R a - p a
  have hF : HasSum F ((∑' b, Real.negMulLog (r b)) + c + (∑' a, R a) - 1) :=
    ((hE.add hC).add hRS.hasSum).sub hP
  have hB (a : A) : Real.negMulLog (p a) ≤ F a := by
    by_cases hz : p a = 0
    · simpa only [F, hz, Real.negMulLog_zero, zero_mul, zero_add, sub_zero] using
        mul_nonneg (hr (key a)) (hq a).le
    have hRpos : 0 < r (key a) := by
      have hm : HasSum (fun x : {x // key x = key a} ↦ p x.val) (r (key a)) :=
        (hP.summable.subtype _).hasSum
      exact (lt_of_le_of_ne (hp a) (Ne.symm hz)).trans_le (le_hasSum hm ⟨a, rfl⟩ (fun x _ ↦ hp x.val))
    have h := negMulLog_le_reference (hp a) (mul_pos hRpos (hq a))
    rw [Real.log_mul hRpos.ne' (hq a).ne', neg_add, mul_add] at h
    exact h
  have hn (a : A) : 0 ≤ Real.negMulLog (p a) :=
    Real.negMulLog_nonneg (hp a) (le_hasSum hP a (fun a' _ ↦ hp a'))
  have hS' := hF.summable.of_nonneg_of_le hn hB
  exact ⟨hS', (hasSum_le hB hS'.hasSum hF).trans (by linarith only [hR₁])⟩

end
end BoseEinstein
