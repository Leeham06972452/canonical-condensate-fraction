import BoseEinstein.CanonicalTerminalRectangleMeasures

/-! # Terminal rectangle comparison with measured profile bounds -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Classical

noncomputable section

set_option maxHeartbeats 850000 in
/-- The transported rectangle bound holds if the endpoint profiles are
controlled on almost every remainder. Restricting to a common conull
measurable set preserves both density measures and every crossed affinity. -/
theorem canonicalTerminalRectangle_ge_of_transportMeasuresAffinity_ae
    {Ω : Type*} [MeasurableSpace Ω] (b : Box) (v : Interaction) (T : Temperature)
    (κ : Measure Ω) [SigmaFinite κ]
    {U V : Set (Torus b.side)} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hU₀ : uniformInsertedRoot b.side U ≠ 0) (hV₀ : uniformInsertedRoot b.side V ≠ 0)
    {f g : Ω × Torus b.side → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ p, 0 ≤ f p) (hg₀ : ∀ p, 0 ≤ g p)
    {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    (hOpen : ∀ x ∈ U, ∀ y ∈ V,
      ENNReal.ofReal ρ * ENNReal.ofReal (∫ ω, Real.sqrt (f (ω, x) * g (ω, y)) ∂κ) ≤
        canonicalOpenCycleKernel b v T x y)
    (P Q Pacc Qacc : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [IsFiniteMeasure Pacc] [IsFiniteMeasure Qacc] (hSubF : Pacc ≤ P) (hSubG : Qacc ≤ Q)
    {a εF εG εT : ℝ} (hεF : 0 ≤ εF) (hεG : 0 ≤ εG) (hεT : 0 ≤ εT)
    (hMassF : a ≤ Pacc.real univ) (hMassG : a ≤ Qacc.real univ) :
    let μ := uniformInsertedRoot b.side
    let μU := terminalEndpointMeasure volume U
    let μV := terminalEndpointMeasure volume V
    let fMass := fun ω ↦ ∫ x, f (ω, x) ∂μU
    let gMass := fun ω ↦ ∫ y, g (ω, y) ∂μV
    (∀ ω, Integrable (fun x ↦ f (ω, x)) μU) →
    (∀ ω, Integrable (fun y ↦ g (ω, y)) μV) →
    Integrable fMass κ → Integrable gMass κ →
    (∀ᵐ ω ∂κ, ∀ x ∈ U, f (ω, x) ≤ D * fMass ω) →
    (∀ᵐ ω ∂κ, ∀ y ∈ V, g (ω, y) ≤ D * gMass ω) →
    SignedMeasure.totalVariation (κ.withDensityᵥ fMass - P.toSignedMeasure) univ ≤ ENNReal.ofReal εF →
    SignedMeasure.totalVariation (κ.withDensityᵥ gMass - Q.toSignedMeasure) univ ≤ ENNReal.ofReal εG →
    (Pacc.toSignedMeasure - Qacc.toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal εT →
    ENNReal.ofReal (ρ * ((a - εT / 2 - εF - εG) / D)) * (μ U * μ V) ≤
      ∫⁻ p in U ×ˢ V, canonicalOpenCycleKernel b v T p.1 p.2 ∂μ.prod μ := by
  intro μ μU μV fMass gMass hfI hgI hfMass hgMass hfProfile hgProfile hErrF hErrG hErrT
  let good (ω : Ω) := (∀ x ∈ U, f (ω, x) ≤ D * fMass ω) ∧ (∀ y ∈ V, g (ω, y) ≤ D * gMass ω)
  have hNull : κ {ω | ¬good ω} = 0 := ae_iff.mp (hfProfile.and hgProfile)
  obtain ⟨N, hSub, hN, hNullN⟩ := exists_measurable_superset_of_null hNull
  let Z : Set (Ω × Torus b.side) := Prod.fst ⁻¹' Nᶜ
  let clip (F : Ω × Torus b.side → ℝ) := Z.indicator F
  let mass (F : Ω × Torus b.side → ℝ) (ν : Measure (Torus b.side)) (ω : Ω) := ∫ x, F (ω, x) ∂ν
  have hClip (F : Ω × Torus b.side → ℝ) (ω : Ω) (x : Torus b.side) :
      clip F (ω, x) = if ω ∉ N then F (ω, x) else 0 := by
    by_cases h : ω ∈ N <;> simp [clip, Z, h]
  have hClipMeas (F : Ω × Torus b.side → ℝ) (hF : Measurable F) : Measurable (clip F) :=
    hF.indicator (measurable_fst hN.compl)
  have hClip₀ (F : Ω × Torus b.side → ℝ) (hF : ∀ p, 0 ≤ F p) (p : Ω × Torus b.side) :
      0 ≤ clip F p := indicator_nonneg (fun p _ ↦ hF p) p
  have hAE : ∀ᵐ ω ∂κ, ω ∉ N := ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hNullN)
  have hAgree (F : Ω × Torus b.side → ℝ) : ∀ᵐ ω ∂κ, ∀ x, clip F (ω, x) = F (ω, x) :=
    hAE.mono fun ω hω x ↦ (hClip F ω x).trans (ite_eq_left hω)
  have hMassEq (F : Ω × Torus b.side → ℝ) (ν : Measure (Torus b.side)) :
      mass (clip F) ν =ᵐ[κ] mass F ν := (hAgree F).mono fun _ hω ↦ integral_congr_ae (ae_of_all _ hω)
  have hSections (F : Ω × Torus b.side → ℝ) (ν : Measure (Torus b.side))
      (hFI : ∀ ω, Integrable (fun x ↦ F (ω, x)) ν) (ω : Ω) : Integrable (fun x ↦ clip F (ω, x)) ν := by
    simp_rw [hClip]
    by_cases h : ω ∈ N
    · simp [h]
    · simpa [h] using hFI ω
  have hProfile (F : Ω × Torus b.side → ℝ) (ν : Measure (Torus b.side)) (W : Set (Torus b.side))
      (hF : ∀ ω ∉ N, ∀ x ∈ W, F (ω, x) ≤ D * mass F ν ω) (ω : Ω) (x : Torus b.side) (hx : x ∈ W) :
      clip F (ω, x) ≤ D * mass (clip F) ν ω := by
    unfold mass at *
    simp_rw [hClip]
    by_cases hω : ω ∈ N
    · simp [hω]
    · simpa only [ite_eq_left hω] using hF ω hω x hx
  have hGood (ω : Ω) (hω : ω ∉ N) : good ω := by
    by_contra h
    exact hω (hSub h)
  have hDensity (F : Ω × Torus b.side → ℝ) (ν : Measure (Torus b.side))
      (hF : Integrable (mass F ν) κ) :
      κ.withDensityᵥ (mass (clip F) ν) = κ.withDensityᵥ (mass F ν) := by
    have he := hMassEq F ν
    ext A hA
    rw [withDensityᵥ_apply (hF.congr he.symm) hA, withDensityᵥ_apply hF hA]
    exact integral_congr_ae (ae_restrict_of_ae he)
  have hOpenClip (x : Torus b.side) (hx : x ∈ U) (y : Torus b.side) (hy : y ∈ V) :
      ENNReal.ofReal ρ * ENNReal.ofReal (∫ ω, Real.sqrt (clip f (ω, x) * clip g (ω, y)) ∂κ) ≤
        canonicalOpenCycleKernel b v T x y := by
    have h := integral_congr_ae ((hAgree f).and (hAgree g) |>.mono fun _ ⟨h₁, h₂⟩ ↦
      congrArg₂ (fun p q : ℝ ↦ Real.sqrt (p * q)) (h₁ x) (h₂ y))
    rw [h]
    exact hOpen x hx y hy
  have h := canonicalTerminalRectangle_ge_of_transportMeasuresAffinity b v T κ hU hV hU₀ hV₀
    (hClipMeas f hf) (hClipMeas g hg) (hClip₀ f hf₀) (hClip₀ g hg₀) hρ hD hOpenClip
    P Q Pacc Qacc hSubF hSubG hεF hεG hεT hMassF hMassG
    (hSections f μU hfI) (hSections g μV hgI) (hfMass.congr (hMassEq f μU).symm)
    (hgMass.congr (hMassEq g μV).symm)
    (hProfile f μU U fun ω hω ↦ (hGood ω hω).1) (hProfile g μV V fun ω hω ↦ (hGood ω hω).2)
  exact h (by rw [hDensity f μU hfMass]; exact hErrF)
    (by rw [hDensity g μV hgMass]; exact hErrG) hErrT

end
end BoseEinstein
