import BoseEinstein.CuttingBulkDifferentiability
import BoseEinstein.LocalFreeEnergySlope
import BoseEinstein.SharpCanonicalChemicalPotentialBulk
import Mathlib.Topology.Sequences

/-!
# Dilute canonical chemical potential

The sharp estimates at the central density and at fixed offsets give
the derivative by convex secants. The adjacent free energies have this
derivative as their inner thermodynamic limit.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

/-- The canonical chemical potential for the step from `N - 1` to `N`. -/
def canonicalAdjacentFreeEnergy (B : Box) (v : Interaction) (T : Temperature) : ℝ :=
  canonicalFreeEnergy B v T - canonicalFreeEnergy (B.withParticles (B.particles - 1)) v T

/-- The packing conditions for the bulk and adjacent thermodynamic limits. -/
def CanonicalPacking (v : Interaction) (D : ℝ) : Prop :=
  match v with
  | .bounded _ => ∃ r : ℝ, confinementRange v < r ∧ 54 * r ^ 3 * D ≤ 1
  | .hardSphere a => 8 * D * (20 * a.val) ^ 3 ≤ 1

theorem CanonicalPacking.exists_bulk_range {v : Interaction} {D : ℝ} (hPacking : CanonicalPacking v D) :
    ∃ r : ℝ, confinementRange v < r ∧ 54 * r ^ 3 * D ≤ 1 := by
  cases v with
  | bounded _ => exact hPacking
  | hardSphere a =>
    have hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1 := hPacking
    refine ⟨2 * a.val, ?_, ?_⟩
    · change a.val < 2 * a.val
      linarith [a.property]
    · rw [show 54 * (2 * a.val) ^ 3 * D = (27 / 4000) * (8 * D * (20 * a.val) ^ 3) by ring]
      linarith

theorem canonicalPacking_bulk_limits (v : Interaction) (T : Temperature) {D : ℝ}
    (hPacking : CanonicalPacking v D) :
    ConvexOn ℝ (Ioo 0 D) (canonicalBulkFreeEnergy v T) ∧
      ∀ d ∈ Ioo 0 D,
        Tendsto (fun B ↦ canonicalSpecificFreeEnergy B v T) (thermodynamic d)
          (𝓝 (canonicalBulkFreeEnergy v T d)) ∧
        HasDerivAt (canonicalBulkFreeEnergy v T) (deriv (canonicalBulkFreeEnergy v T) d) d ∧
        Tendsto (fun B ↦ canonicalAdjacentFreeEnergy B v T) (thermodynamic d)
          (𝓝 (deriv (canonicalBulkFreeEnergy v T) d)) := by
  obtain ⟨r, hr, hPack⟩ := hPacking.exists_bulk_range
  refine ⟨convexOn_canonicalBulkFreeEnergy v T hr hPack, fun d hd ↦ ⟨?_, ?_⟩⟩
  · exact tendsto_canonicalSpecificFreeEnergy v T hr hPack hd
  cases v with
  | bounded w => exact thermodynamic_bounded_bulkFreeEnergy_adjacent w T hr hPack hd
  | hardSphere a => exact thermodynamic_hardSphere_bulkFreeEnergy_adjacent a T hPacking hd

/-- Fixed-offset sharp bulk limits imply the chemical-potential expansion.
The central density can vary with the dilute parameter. -/
theorem tendsto_scaled_canonicalBulkFreeEnergy_deriv_of_fixed_offsets
    {ι : Type*} {l : Filter ι} {v : ι → Interaction} {T : ι → Temperature}
    {u b P d : ι → ℝ} {b₀ d₀ η D : ℝ}
    (hη : 0 < η) (hη₀ : η ≤ d₀) (hηD : d₀ + η ≤ D)
    (hu : ∀ᶠ i in l, 0 < u i) (hb : Tendsto b l (𝓝 b₀)) (hd : Tendsto d l (𝓝 d₀))
    (hPacking : ∀ᶠ i in l, CanonicalPacking (v i) D)
    (hF : ∀ t ∈ Ioo (-η) η, Tendsto
      (fun i ↦ (canonicalBulkFreeEnergy (v i) (T i) (d i + t) + P i) / u i)
      l (𝓝 (localScatteringPolynomial b₀ (d₀ + t)))) :
    Tendsto (fun i ↦ deriv (canonicalBulkFreeEnergy (v i) (T i)) (d i) / u i)
      l (𝓝 (2 * (d₀ + b₀))) := by
  have hMem (t : ℝ) (ht : t ∈ Ioo (-η) η) : ∀ᶠ i in l, d i + t ∈ Ioo 0 D := by
    have ht₀ : 0 < d₀ + t := by linarith [ht.1]
    have htD : d₀ + t < D := by linarith [ht.2]
    exact (hd.add_const t).eventually (Ioo_mem_nhds ht₀ htD)
  have hf := hPacking.mono fun i hi ↦ (canonicalPacking_bulk_limits (v i) (T i) hi).1
  have hD : ∀ᶠ i in l, DifferentiableAt ℝ (canonicalBulkFreeEnergy (v i) (T i)) (d i) := by
    have h0 : (0 : ℝ) ∈ Ioo (-η) η := ⟨neg_neg_of_pos hη, hη⟩
    filter_upwards [hPacking, hMem 0 h0] with i hi hm
    rw [add_zero] at hm
    exact ((canonicalPacking_bulk_limits (v i) (T i) hi).2 (d i) hm).2.1.differentiableAt
  refine tendsto_scaled_deriv_of_localScatteringExpansion (P := P) hη hu hb hd hf hD hMem (fun t ht ↦ ?_)
  have hdt := hd.add_const t
  have hJ : Tendsto (fun i ↦ localScatteringPolynomial (b i) (d i + t))
      l (𝓝 (localScatteringPolynomial b₀ (d₀ + t))) := by
    unfold localScatteringPolynomial
    exact ((hdt.pow 2).const_mul 2).sub ((hdt.sub hb).pow 2)
  simpa only [sub_self] using (hF t ht).sub hJ

/-- The sequential canonical lower estimate and the interpolated bulk
upper estimate at each fixed offset give both sharp bulk expansions. -/
theorem tendsto_scaled_canonical_bulk_and_deriv_of_sequential_bounds
    {v : ℕ → Interaction} {T : ℕ → Temperature} {u b P d K : ℕ → ℝ}
    {b₀ d₀ η D : ℝ} (hη : 0 < η) (hη₀ : η ≤ d₀) (hηD : d₀ + η ≤ D)
    (hu : ∀ᶠ n in atTop, 0 < u n) (hb : Tendsto b atTop (𝓝 b₀)) (hd : Tendsto d atTop (𝓝 d₀))
    (hPacking : ∀ᶠ n in atTop, CanonicalPacking (v n) D)
    (hUpper : ∀ t ∈ Ioo (-η) η, ∀ x > localScatteringPolynomial b₀ (d₀ + t), ∀ᶠ n in atTop,
      (canonicalBulkFreeEnergy (v n) (T n) (d n + t) + P n) / u n < x)
    (hLower : ∀ t ∈ Ioo (-η) η, ∀ B : ℕ → Box, (∀ᶠ n in atTop, K n ≤ (B n).side.val) →
      Tendsto (fun n ↦ (B n).side.val) atTop atTop →
      Tendsto (fun n ↦ (B n).density) atTop (𝓝 (d₀ + t)) →
      (∃ C : ℝ, ∀ᶠ n in atTop, (canonicalSpecificFreeEnergy (B n) (v n) (T n) + P n) / u n ≤ C) →
      ∀ x < localScatteringPolynomial b₀ (d₀ + t), ∀ᶠ n in atTop,
        x < (canonicalSpecificFreeEnergy (B n) (v n) (T n) + P n) / u n) :
    (∀ t ∈ Ioo (-η) η, Tendsto
      (fun n ↦ (canonicalBulkFreeEnergy (v n) (T n) (d n + t) + P n) / u n)
      atTop (𝓝 (localScatteringPolynomial b₀ (d₀ + t)))) ∧
    Tendsto (fun n ↦ deriv (canonicalBulkFreeEnergy (v n) (T n)) (d n) / u n)
      atTop (𝓝 (2 * (d₀ + b₀))) := by
  have hF (t : ℝ) (ht : t ∈ Ioo (-η) η) : Tendsto
      (fun n ↦ (canonicalBulkFreeEnergy (v n) (T n) (d n + t) + P n) / u n)
      atTop (𝓝 (localScatteringPolynomial b₀ (d₀ + t))) := by
    have hMem : ∀ᶠ n in atTop, d n + t ∈ Ioo 0 D := (hd.add_const t).eventually
      (Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
    have hBulk : ∀ᶠ n in atTop, Tendsto
        (fun B ↦ (canonicalSpecificFreeEnergy B (v n) (T n) + P n) / u n) (thermodynamic (d n + t))
        (𝓝 ((canonicalBulkFreeEnergy (v n) (T n) (d n + t) + P n) / u n)) := by
      filter_upwards [hPacking, hMem] with n hn hmn
      have h := ((canonicalPacking_bulk_limits (v n) (T n) hn).2 (d n + t) hmn).1
      exact (h.add_const (P n)).div_const (u n)
    exact tendsto_of_thermodynamic_diagonal_bounds
      (hMem.mono fun _ hn ↦ hn.1.le) (hd.add_const t) hBulk (hUpper t ht) (hLower t ht)
  exact ⟨hF, tendsto_scaled_canonicalBulkFreeEnergy_deriv_of_fixed_offsets
    hη hη₀ hηD hu hb hd hPacking hF⟩

private theorem exists_side_of_compact_thermodynamic_bound
    {S : Set ℝ} (hS : IsCompact S) {A : Box → ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    {ε₀ ε : ℝ} (hε : ε₀ < ε)
    (hAt : ∀ d ∈ S, ∀ᶠ B in thermodynamic d, |A B - g d| < ε₀) :
    ∃ L : ℝ, ∀ B : Box, L ≤ B.side.val → B.density ∈ S → |A B - g B.density| < ε := by
  by_contra! h
  choose B hL hBS hBad using h
  let density (n : ℕ) := (B (n : ℝ)).density
  obtain ⟨d, hd, φ, hφ, hD⟩ := hS.tendsto_subseq (x := density) (fun n ↦ hBS (n : ℝ))
  have hSide : Tendsto (fun n ↦ (B (φ n : ℝ)).side.val) atTop atTop := by
    apply tendsto_atTop.2
    intro L
    exact ((tendsto_atTop.1 (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)) L).mono
      fun n hn ↦ hn.trans (hL (φ n : ℝ))
  have hBox : Tendsto (fun n ↦ B (φ n : ℝ)) atTop (thermodynamic d) :=
    tendsto_inf.2 ⟨tendsto_comap_iff.2 hSide, tendsto_comap_iff.2 hD⟩
  have hG : Tendsto (fun n ↦ g (B (φ n : ℝ)).density) atTop (𝓝 (g d)) :=
    hg.continuousAt.tendsto.comp hD
  have hGε := Metric.tendsto_nhds.1 hG (ε - ε₀) (sub_pos.2 hε)
  obtain ⟨n, hn, hgn⟩ := ((hBox.eventually (hAt d hd)).and hGε).exists
  rw [Real.dist_eq, abs_sub_comm] at hgn
  have hTriangle := abs_sub_le (A (B (φ n : ℝ))) (g d) (g (B (φ n : ℝ)).density)
  linarith only [hBad (φ n : ℝ), hn, hgn, hTriangle]

/-- Sequential convergence of the scaled bulk derivatives gives a uniform
adjacent-sector expansion on the compact density band
`[b + δ, D - δ]`. The side cutoff can depend on the dilute parameter. -/
theorem eventually_uniform_scaled_canonicalAdjacentFreeEnergy
    {v : ℕ → Interaction} {T : ℕ → Temperature} {u b : ℕ → ℝ} {b₀ δ D : ℝ}
    (hδ : 0 < δ) (hb₀ : ∀ᶠ n in atTop, 0 ≤ b n) (hb : Tendsto b atTop (𝓝 b₀))
    (hPacking : ∀ᶠ n in atTop, CanonicalPacking (v n) D)
    (hSeq : ∀ (φ : ℕ → ℕ) (d : ℕ → ℝ) (d₀ : ℝ), Tendsto φ atTop atTop →
      Tendsto d atTop (𝓝 d₀) → d₀ ∈ Icc (b₀ + δ) (D - δ) →
      Tendsto (fun n ↦ deriv (canonicalBulkFreeEnergy (v (φ n)) (T (φ n))) (d n) / u (φ n))
        atTop (𝓝 (2 * (d₀ + b₀)))) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∃ L : ℝ, ∀ B : Box, L ≤ B.side.val →
      B.density ∈ Icc (b n + δ) (D - δ) →
      |canonicalAdjacentFreeEnergy B (v n) (T n) / u n - 2 * (B.density + b n)| < ε := by
  intro ε hε
  let S (n : ℕ) := Icc (b n + δ) (D - δ)
  let μ (n : ℕ) (d : ℝ) := deriv (canonicalBulkFreeEnergy (v n) (T n)) d / u n
  let g (n : ℕ) (d : ℝ) := 2 * (d + b n)
  have hDeriv : ∀ᶠ n in atTop, ∀ d ∈ S n, |μ n d - g n d| < ε / 3 := by
    by_contra h
    have hBad : ∃ᶠ n in atTop, ∃ d ∈ S n, ε / 3 ≤ |μ n d - g n d| := by
      intro hGood
      apply h
      filter_upwards [hGood] with n hn
      intro d hd
      exact lt_of_not_ge (fun hd' ↦ hn ⟨d, hd, hd'⟩)
    obtain ⟨φ, hφ, hφBad⟩ := extraction_of_frequently_atTop hBad
    choose d hd hViolates using hφBad
    have hdK : ∀ᶠ n in atTop, d n ∈ Icc δ (D - δ) := by
      filter_upwards [hφ.tendsto_atTop.eventually hb₀] with n hn
      exact ⟨(le_add_of_nonneg_left hn).trans (hd n).1, (hd n).2⟩
    obtain ⟨d₀, hd₀, ψ, hψ, hdψ⟩ := isCompact_Icc.tendsto_subseq' hdK.frequently
    have hφψ : Tendsto (φ ∘ ψ) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
    have hbφψ := hb.comp hφψ
    have hLo : 0 ≤ d₀ - (b₀ + δ) :=
      isClosed_Ici.mem_of_tendsto (hdψ.sub (hbφψ.add_const δ))
        (Eventually.of_forall (fun n ↦ sub_nonneg.2 (hd (ψ n)).1))
    have hd₀' : d₀ ∈ Icc (b₀ + δ) (D - δ) := ⟨sub_nonneg.1 hLo, hd₀.2⟩
    have hlim := hSeq (φ ∘ ψ) (d ∘ ψ) d₀ hφψ hdψ hd₀'
    have hErr : Tendsto (fun n ↦ μ (φ (ψ n)) (d (ψ n)) - g (φ (ψ n)) (d (ψ n))) atTop (𝓝 0) := by
      simpa only [sub_self, μ, g, Function.comp_apply] using hlim.sub ((hdψ.add hbφψ).const_mul 2)
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 hErr (ε / 3) (by positivity)).exists
    exact (not_lt_of_ge (hViolates (ψ n))) (by simpa only [Real.dist_eq, sub_zero] using hn)
  filter_upwards [hPacking, hb₀, hDeriv] with n hn hbn hdn
  let A (B : Box) := canonicalAdjacentFreeEnergy B (v n) (T n) / u n
  have hAt (d : ℝ) (hd : d ∈ S n) : ∀ᶠ B in thermodynamic d, |A B - g n d| < 2 * ε / 3 := by
    have hd₀ : d ∈ Ioo 0 D := ⟨by linarith [hd.1], by linarith [hd.2]⟩
    have hThermo : Tendsto A (thermodynamic d) (𝓝 (μ n d)) :=
      (((canonicalPacking_bulk_limits (v n) (T n) hn).2 d hd₀).2.2).div_const (u n)
    filter_upwards [Metric.tendsto_nhds.1 hThermo (ε / 3) (by positivity)] with B hB
    rw [Real.dist_eq] at hB
    linarith only [abs_sub_le (A B) (μ n d) (g n d), hB, hdn d hd]
  have hG : Continuous (g n) := (continuous_id.add continuous_const).const_mul 2
  exact exists_side_of_compact_thermodynamic_bound isCompact_Icc hG (by linarith) hAt

/-- Sharp bulk free-energy limits at fixed offsets along every dilute
subsequence give the uniform expansion of the adjacent chemical potential. -/
theorem eventually_uniform_scaled_canonicalAdjacentFreeEnergy_of_fixed_offsets
    {v : ℕ → Interaction} {T : ℕ → Temperature} {u b P : ℕ → ℝ} {b₀ δ D : ℝ}
    (hδ : 0 < δ) (hb₀ : ∀ᶠ n in atTop, 0 ≤ b n) (hb : Tendsto b atTop (𝓝 b₀))
    (hu : ∀ᶠ n in atTop, 0 < u n) (hPacking : ∀ᶠ n in atTop, CanonicalPacking (v n) D)
    (hF : ∀ (φ : ℕ → ℕ) (d : ℕ → ℝ) (d₀ : ℝ), Tendsto φ atTop atTop →
      Tendsto d atTop (𝓝 d₀) → d₀ ∈ Icc (b₀ + δ) (D - δ) →
      ∀ t ∈ Ioo (-(δ / 2)) (δ / 2), Tendsto
        (fun n ↦ (canonicalBulkFreeEnergy (v (φ n)) (T (φ n)) (d n + t) + P (φ n)) / u (φ n))
        atTop (𝓝 (localScatteringPolynomial b₀ (d₀ + t)))) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∃ L : ℝ, ∀ B : Box, L ≤ B.side.val →
      B.density ∈ Icc (b n + δ) (D - δ) →
      |canonicalAdjacentFreeEnergy B (v n) (T n) / u n - 2 * (B.density + b n)| < ε := by
  refine eventually_uniform_scaled_canonicalAdjacentFreeEnergy hδ hb₀ hb hPacking ?_
  intro φ d d₀ hφ hd hd₀
  have hNonneg : 0 ≤ b₀ := isClosed_Ici.mem_of_tendsto hb hb₀
  exact tendsto_scaled_canonicalBulkFreeEnergy_deriv_of_fixed_offsets
    (v := v ∘ φ) (T := T ∘ φ) (u := u ∘ φ) (b := b ∘ φ) (P := P ∘ φ)
    (half_pos hδ) (by linarith [hd₀.1]) (by linarith [hd₀.2])
    (hφ.eventually hu) (hb.comp hφ) hd (hφ.eventually hPacking) (hF φ d d₀ hφ hd hd₀)

end
end BoseEinstein
