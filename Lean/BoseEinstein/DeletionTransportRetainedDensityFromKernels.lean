import BoseEinstein.DeletionTransportArmGaussian
import BoseEinstein.DeletionTransportRetainedGeometry
import BoseEinstein.DeletionTransportRetainedUnary

/-! # The retained position density from arm Gaussian comparisons -/

namespace BoseEinstein

open MeasureTheory GoodSiteRouting
open scoped ENNReal

noncomputable section

variable {I O F : Type*}

/-- The upper heat-kernel comparison is global. The lower comparison uses
one lift on the allowed endpoints near an anchor. -/
structure DeletionArmGaussianComparison (L : SideLength) (t r η : ℝ) (anchor : Torus L)
    (allowed : Set (Torus L)) (k : Torus L → ℝ≥0∞) : Prop where
  upper : ∀ x, k x ≤ freeTorusHeatKernel L t anchor x
  lower : ∀ x ∈ allowed, torusDistance L anchor x ≤ 4 * r →
    ∃ z : Fin 3 → ℝ, (∑ j, z j ^ 2) ≤ (torusDistance L anchor x) ^ 2 ∧
      ENNReal.ofReal η * deletionArmDirectGaussian t z ≤ k x

/-- The density constants can be chosen uniformly over the torus,
retained pairing, and mesh when the time scale and accepted Gaussian
fraction are fixed. The lower bound holds on all allowed positions in
the home cell and in every periodic face neighbor. -/
theorem exists_deletionRetainedDensity_of_kernelComparison
    {a₀ b₀ η : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hη : 0 < η) :
    ∃ G : ℝ, 0 < G ∧
      ∀ (L : SideLength) {m : ℕ}, 0 < m → ∀ (home : Child m) (ain aout : Torus L),
      ain ∈ torusMeshCell L home →
      torusDistance L ain aout ≤ torusMeshWidth L m →
      ∀ t : ℝ, a₀ * torusMeshWidth L m ^ 2 ≤ t → t ≤ b₀ * torusMeshWidth L m ^ 2 →
      t ≤ L.val ^ 2 →
      ∀ (p : I ≃ O) (k : I → Torus L → ℝ≥0∞) (l : O → Torus L → ℝ≥0∞) (a : I),
      Measurable (k a) → Measurable (l (p a)) →
      ∀ (fixed : Finset F) (center : F → Torus L) (s : ℝ), 0 ≤ s → s ≤ torusMeshWidth L m →
      ∀ d : ℕ, (fixed.filter (fun j ↦ torusDistance L ain (center j) ≤
        7 * torusMeshWidth L m)).card ≤ d →
      (d : ℝ) * (4 * Real.pi * s ^ 3) ≤ torusMeshWidth L m ^ 3 / 2 →
      let r := torusMeshWidth L m
      let allowed := deletionRetainedFixedAllowed L fixed center s
      let h := deletionNormalizedDensity volume (openArmPairedUnary p allowed k l a)
      DeletionArmGaussianComparison L t r η ain allowed (k a) →
      DeletionArmGaussianComparison L t r η aout allowed (l (p a)) →
      (∀ x, k a x ≠ 0 → torusDistance L ain x ≤ 6 * r) →
      Measurable h ∧ Integrable h volume ∧ (∫ x, h x) = 1 ∧
        (∀ x, 0 ≤ h x ∧ h x ≤ G / r ^ 3) ∧
        (∀ j : Child m, (home = j ∨ (periodicGrid m).Adj home j) →
          ∀ x ∈ torusMeshCell L j ∩ allowed, G⁻¹ / r ^ 3 ≤ h x) ∧
        (∀ x, h x ≠ 0 → x ∈ allowed ∧ torusDistance L ain x ≤ 6 * r) := by
  obtain ⟨c, C, hc, hC, hKernel⟩ := exists_deletionArmKernel_scale_bounds ha₀ hb₀ hη
  let G := deletionRetainedUnaryDensityConstant c C
  have hG : 0 < G := lt_max_of_lt_left (by positivity : 0 < 2 * C ^ 2 / c ^ 2)
  refine ⟨G, hG, ?_⟩
  intro L m hm home ain aout ha hRetained t hLo hHi hSize p k l a hk hl
    fixed center s hs hsr d hCount hSmall r allowed h hkFrac hlFrac hSupport
  have hr : 0 < r := div_pos L.property (Nat.cast_pos.mpr hm)
  obtain ⟨hkU, hkL⟩ := hKernel L hr hLo hHi hSize ain allowed (k a) hkFrac.upper hkFrac.lower
  obtain ⟨hlU, hlL⟩ := hKernel L hr hLo hHi hSize aout allowed (l (p a)) hlFrac.upper hlFrac.lower
  obtain ⟨_, _, _, hMeas, hInt, hNorm, hNonneg, hUpper, hLower, hSupp⟩ :=
    deletionRetainedPairedUnary_density L hm home ha hRetained p k l a hk hl
      hc hC hkU hlU fixed center hs hkL hlL hSupport hsr hCount hSmall
  refine ⟨hMeas, hInt, hNorm, fun x ↦ ⟨hNonneg x, hUpper x⟩, ?_, hSupp⟩
  intro j hj x hx
  have hNear := retainedAnchors_distance_le_of_mem_home_or_face L hm ha hx.1 hj hRetained
  exact hLower x hx.2 hNear.1 hNear.2

end
end BoseEinstein
