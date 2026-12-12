import BoseEinstein.DeletionTransportGibbsOverlapFromSites
import BoseEinstein.DeletionTransportNormalizeExterior

/-! # The finite Gibbs overlap with fixed exterior exclusions -/

namespace BoseEinstein

open MeasureTheory Set

noncomputable section

variable {J K X : Type*} {V : J → Type*} [Fintype J] [DecidableEq J]
  [∀ j, Fintype (V j)] [DecidableEq (Σ j, V j)] [MeasurableSpace X]

/-- The conditional overlap estimate with exterior exclusions. A common
mask at each site removes at most the stated mass from every unary density.
Normalizing those unary weights yields the same overlap integrand. -/
theorem integral_deletionGibbsOverlapIntegrand_le_of_exterior
    (μ : Measure X) [IsFiniteMeasure μ] (u₀ : (j : J) → V j → X)
    (A B C : Finset J) (E : Finset ((Σ j, V j) × (Σ j, V j)))
    (f g₁ g₂ : (j : J) → V j → X → ℝ)
    (s : (j : J) → V j → Finset K) (balls : (j : J) → V j → K → Set X)
    (bad : X → X → Prop) [DecidableRel bad] (hNoLoop : ∀ t ∈ E, t.1 ≠ t.2)
    (hBad : MeasurableSet {p : X × X | bad p.1 p.2}) (hSym : ∀ x y, bad x y ↔ bad y x)
    {M v ε G : ℝ} {d dExt I : ℕ}
    (hf : DeletionGibbsUnaryBounds μ M f) (hg₁ : DeletionGibbsUnaryBounds μ M g₁)
    (hg₂ : DeletionGibbsUnaryBounds μ M g₂)
    (hM₀ : 0 ≤ M) (hv : 0 ≤ v) (hVol : ∀ y, μ.real {x | bad x y} ≤ v)
    (hExtCount : ∀ j a, (s j a).card ≤ dExt)
    (hExtMeas : ∀ j a k, k ∈ s j a → MeasurableSet (balls j a k))
    (hExtVol : ∀ j a k, k ∈ s j a → μ.real (balls j a k) ≤ v)
    (hExtSmall : 0 < 1 - M * ((dExt : ℝ) * v))
    (hD : ∀ a : Σ j, V j, (deletionIncidentEdges E a).card ≤ d)
    (hSmall : 0 < 1 - (M / (1 - M * ((dExt : ℝ) * v))) * ((d : ℝ) * v))
    (hε : (M / (1 - M * ((dExt : ℝ) * v))) * v /
      (1 - (M / (1 - M * ((dExt : ℝ) * v))) * ((d : ℝ) * v)) ≤ ε)
    (hε₁ : ε ≤ 1 / 2) (hG : 1 ≤ G) (hEdgeCount : (deletionCrossBlockEdges E).card ≤ 2 * I)
    (hCommonCount : C.card ≤ I) (hCommon : ∀ j ∈ C, Subsingleton (V j))
    (h₁ : ∀ j ∉ A, g₁ j = f j) (h₂ : ∀ j ∉ B, g₂ j = f j)
    (hC : ∀ j ∈ A ∩ B, j ∉ C → g₁ j = f j ∨ g₂ j = f j)
    (hDom₁ : ∀ j a x, g₁ j a x ≤ G * f j a x) (hDom₂ : ∀ j a x, g₂ j a x ≤ G * f j a x) :
    let H : X → X → ℝ := fun x y ↦ if bad x y then 0 else 1
    let μB := fun j ↦ Measure.pi (fun _ : V j ↦ μ)
    let masked (w : (j : J) → V j → X → ℝ) (j : J) (a : V j) :=
      (⋃ k ∈ s j a, balls j a k)ᶜ.indicator (w j a)
    let F := deletionGibbsWeight E (masked f) H
    let G₁ := deletionGibbsWeight E (masked g₁) H
    let G₂ := deletionGibbsWeight E (masked g₂) H
    (∫ u, deletionGibbsOverlapIntegrand μB A B F G₁ G₂ u ∂Measure.pi μB) ≤
      Real.exp (14 * ε * (I : ℝ)) * (G / (1 - M * ((dExt : ℝ) * v))) ^ C.card := by
  intro H μB masked F G₁ G₂
  let m := 1 - M * ((dExt : ℝ) * v)
  let normalized (w : (j : J) → V j → X → ℝ) (j : J) (a : V j) :=
    deletionNormalizedDensity μ (masked w j a)
  let mass (w : (j : J) → V j → X → ℝ) (j : J) (a : V j) := ∫ x, masked w j a x ∂μ
  have hNorm (w : (j : J) → V j → X → ℝ) (hw : DeletionGibbsUnaryBounds μ M w) :
      DeletionGibbsUnaryBounds μ (M / m) (normalized w) := by
    have h (j : J) (a : V j) :=
      deletionNormalizedExterior_bounds (s j a) (balls j a) (hExtCount j a) (hw.integrable j a)
        (hw.nonneg j a) (hw.normalized j a) (hExtMeas j a) hv (hExtVol j a) hM₀ (hw.upper j a) hExtSmall
    exact ⟨fun j a ↦ measurable_deletionNormalizedExterior (s j a) (balls j a)
      (hw.measurable j a) (hExtMeas j a),
      fun j a ↦ (h j a).2.2.1, fun j a ↦ (h j a).2.1, fun j a ↦ (h j a).2.2.2⟩
  have hTilt (g : (j : J) → V j → X → ℝ) (hg : DeletionGibbsUnaryBounds μ M g)
      (hgDom : ∀ j a x, g j a x ≤ G * f j a x) (j : J) (a : V j) (x : X) :
      normalized g j a x ≤ (G / m) * normalized f j a x :=
    deletionNormalizedExterior_tilt_le (s j a) (balls j a) (hExtCount j a)
      (hf.integrable j a) (hg.integrable j a) (hf.nonneg j a) (hg.nonneg j a)
      (hf.normalized j a) (hg.normalized j a) (hExtMeas j a) hv (hExtVol j a) hM₀
      (hf.upper j a) (hg.upper j a) (zero_le_one.trans hG) (hgDom j a) hExtSmall x
  have hEq (g : (j : J) → V j → X → ℝ) (j : J) (hj : g j = f j) :
      normalized g j = normalized f j := by
    funext a
    change deletionNormalizedDensity μ ((⋃ k ∈ s j a, balls j a k)ᶜ.indicator (g j a)) =
      deletionNormalizedDensity μ ((⋃ k ∈ s j a, balls j a k)ᶜ.indicator (f j a))
    rw [hj]
  have hm₁ : m ≤ 1 := sub_le_self _ (mul_nonneg hM₀ (mul_nonneg (Nat.cast_nonneg _) hv))
  have hG' : 1 ≤ G / m :=
    (le_div_iff₀ hExtSmall).2 (by simpa only [one_mul] using hm₁.trans hG)
  have hOverlap := integral_deletionGibbsOverlapIntegrand_le_of_sites μ u₀ A B C E
    (normalized f) (normalized g₁) (normalized g₂) bad hNoLoop hBad hSym
    (hNorm f hf) (hNorm g₁ hg₁) (hNorm g₂ hg₂) (div_nonneg hM₀ hExtSmall.le)
    hv hVol hD hSmall hε hε₁ hG' hEdgeCount hCommonCount hCommon
    (fun j hj ↦ hEq g₁ j (h₁ j hj)) (fun j hj ↦ hEq g₂ j (h₂ j hj))
    (fun j hj hNot ↦ (hC j hj hNot).imp (hEq g₁ j) (hEq g₂ j))
    (hTilt g₁ hg₁ hDom₁) (hTilt g₂ hg₂ hDom₂)
  have hMass (w : (j : J) → V j → X → ℝ) (hw : DeletionGibbsUnaryBounds μ M w)
      (j : J) (a : V j) : mass w j a ≠ 0 :=
    (hExtSmall.trans_le (deletionExteriorMass_bounds (s j a) (balls j a) (hExtCount j a)
      (hw.integrable j a) (hw.nonneg j a) (hw.normalized j a)
      (hExtMeas j a) hv (hExtVol j a) hM₀ (hw.upper j a)).1).ne'
  have hScale (w : (j : J) → V j → X → ℝ) (hw : DeletionGibbsUnaryBounds μ M w) :
      (fun j a x ↦ mass w j a * normalized w j a x) = masked w := by
    funext j a x
    change mass w j a * (masked w j a x / mass w j a) = masked w j a x
    rw [← mul_div_assoc, mul_comm (mass w j a), mul_div_cancel_right₀ _ (hMass w hw j a)]
  have hRescale (u : (j : J) → V j → X) :
      deletionGibbsOverlapIntegrand μB A B F G₁ G₂ u =
        deletionGibbsOverlapIntegrand μB A B (deletionGibbsWeight E (normalized f) H)
          (deletionGibbsWeight E (normalized g₁) H) (deletionGibbsWeight E (normalized g₂) H) u := by
    have h := deletionGibbsOverlapIntegrand_mul_factors μB A B E (normalized f)
      (normalized g₁) (normalized g₂) H (mass f) (mass g₁) (mass g₂)
      (hMass f hf) (hMass g₁ hg₁) (hMass g₂ hg₂) u
    rw [hScale f hf, hScale g₁ hg₁, hScale g₂ hg₂] at h
    exact h
  simp_rw [hRescale]
  exact hOverlap

end
end BoseEinstein
