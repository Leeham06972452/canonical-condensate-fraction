import BoseEinstein.BelowCriticalEndpoint
import BoseEinstein.CanonicalDeletionTerminalCubeEndpoint
import BoseEinstein.CondensateProofScales

/-!
# Terminal rectangles in the below-critical limit

This connects the physical terminal-cube comparison to the scale selection
argument. Both the endpoint integration and the omission of same-site pairs
use the same rounded site count.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

/-- The terminal rectangle estimate in physical density units. -/
def TerminalCubeKernelLowerBound (b : Box) (v : Interaction) (T : Temperature)
    (m n : ℕ) (w c : ℝ) : Prop :=
  let μ := uniformInsertedRoot b.side
  let I (i : Fin 3 → Fin m) (k : Fin 3 → Fin n) := torusTerminalCube b.side i w k
  ∀ i j, i ≠ j → ∀ k l, ENNReal.ofReal c * (μ (I i k) * μ (I j l)) ≤
    ∫⁻ p in I i k ×ˢ I j l, canonicalOpenCycleKernel b v T p.1 p.2 ∂μ.prod μ

/-- Number of fine sites per direction in a mesh with integral branching base. -/
def RoundedCondensateMesh.siteCount {B : ℕ} {L rNom S : ℝ}
    (m : RoundedCondensateMesh (B : ℝ) L rNom S) : ℕ :=
  B ^ (m.fineLevel + m.coarseLevel)

theorem RoundedCondensateMesh.siteCount_pos {B : ℕ} {L rNom S : ℝ}
    (m : RoundedCondensateMesh (B : ℝ) L rNom S) (hB : 0 < B) : 0 < m.siteCount :=
  pow_pos hB _

theorem RoundedCondensateMesh.fineSide_div_side {B : ℕ} {L rNom S : ℝ}
    (m : RoundedCondensateMesh (B : ℝ) L rNom S) (hB : 0 < B) (hS : 0 < S) :
    m.fineSide / S = 1 / (m.siteCount : ℝ) := by
  have hm : 0 < (m.siteCount : ℝ) := Nat.cast_pos.mpr (m.siteCount_pos hB)
  have ht : S = (m.siteCount : ℝ) * m.fineSide := by
    simpa only [RoundedCondensateMesh.siteCount, Nat.cast_pow] using m.tiling
  exact (div_eq_div_iff hS.ne' hm.ne').2 (by rw [one_mul, mul_comm, ← ht])

/-- A bound on actual terminal rectangles implies the sequential
below-critical estimate. The side is allowed a density-dependent rescaling,
while the kernel and terminal rectangles are on the physical torus. -/
theorem eventually_openCycleEndpointAverage_ge_of_terminalCubeBounds
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ atTop (𝓝[>] 0))
    {B : ℕ} (hB : 1 < B) {C c ηMax : ℝ} {L scale : ℕ → ℝ} {d tMax : ℝ → ℝ}
    (hScale : ∀ i, 0 < scale i)
    (hC : 0 ≤ C) (hc : 0 < c) (hηMax : 0 < ηMax) (hL : Tendsto L atTop atTop)
    (hd₀ : ∀ t > 0, 0 ≤ d t)
    (htMax : ∀ η ∈ Ioo (0 : ℝ) ηMax, 0 < tMax η)
    (hd : Tendsto d (𝓝[>] 0) (𝓝 0))
    (R : ℝ → ℝ → ℕ → ℝ → ℕ → Box → ℝ → ℝ)
    (hRem : ∀ η ∈ Ioo (0 : ℝ) ηMax, ∀ t ∈ Ioo (0 : ℝ) (tMax η), ∀ ζ > 0,
      CondensateScalesEventually atTop (fun i ↦ thermodynamic (ρ i)) (B : ℝ)
        fun M rNom i b r ↦ R η t M rNom i b r ∈ Ico 0 ζ)
    (hRect : ∀ η ∈ Ioo (0 : ℝ) ηMax, ∀ t ∈ Ioo (0 : ℝ) (tMax η),
      condensateTerminalMargin t < 1 / 8 →
      ∀ᶠ M : ℕ in atTop, ∀ᶠ rNom : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
        ∀ m : RoundedCondensateMesh (B : ℝ) (L i) rNom (scale i * b.side.val),
          ∃ n > 0, TerminalCubeKernelLowerBound b v (T i) m.siteCount n (condensateTerminalMargin t)
            (ρ i * ((idealFraction (ρ i) (T i) -
              (C * (η + Real.exp (-c / Real.sqrt t)) + R η t M rNom i b m.fineSide)) / (1 + d t)))) :
    ∀ ε > 0, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
      ENNReal.ofReal (ρ i * (idealFraction (ρ i) (T i) - ε)) ≤ openCycleEndpointAverage b v (T i) := by
  let e (i : ℕ) := idealFraction (ρ i) (T i)
  let f (i : ℕ) (b : Box) := condensateDensity (canonicalOccupationLaw v) b (T i) / ρ i
  have hPos := hρ₀.eventually (eventually_canonical_partition_pos v)
  have hS (i : ℕ) : Tendsto (fun b : Box ↦ scale i * b.side.val) (thermodynamic (ρ i)) atTop :=
    (tendsto_const_mul_atTop_of_pos (hScale i)).2 (tendsto_side_thermodynamic (ρ i))
  have hFinal := eventually_condensate_lower_of_indexed_scales
    (S := fun i b ↦ scale i * b.side.val) (e := e) (f := f)
    (by exact_mod_cast hB) hC hc hηMax hL hS
    (fun i ↦ idealFraction_le_one (hρ i).le (T i)) hd₀ htMax hd R hRem ?_
  · intro ε hε
    filter_upwards [hFinal ε hε, hPos] with i hi hPosi
    filter_upwards [hi, hPosi, eventually_particles_pos (hρ i)] with b hb hZ hN
    rw [← ofReal_canonicalCondensateDensity_eq_openCycleEndpointAverage b v (T i) (hZ (T i)) ⟨0, hN⟩]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm]
    exact (le_div_iff₀ (hρ i)).mp hb
  · intro η hη t ht hw
    filter_upwards [hRect η hη t ht hw] with M hM
    filter_upwards [hM] with rNom hrNom
    filter_upwards [hrNom, hPos] with i hi hPosi
    filter_upwards [hi, hPosi, eventually_particles_pos (hρ i)] with b hb hZ hN
    intro m
    obtain ⟨n, hn, hRect⟩ := hb m
    let w := condensateTerminalMargin t
    let q := (e i - (C * (η + Real.exp (-c / Real.sqrt t)) + R η t M rNom i b m.fineSide)) /
      (1 + d t)
    have hw₀ : 0 ≤ w := Real.sqrt_nonneg _
    have hw₁ : w ≤ 1 / 2 := by linarith
    have hB₀ : 0 < B := zero_lt_one.trans hB
    have hm := m.siteCount_pos hB₀
    have hRatio := m.fineSide_div_side hB₀ (mul_pos (hScale i) b.side.property)
    rw [hRatio, div_pow, one_pow]
    change (1 - 2 * w) ^ 6 * (1 - 1 / (m.siteCount : ℝ) ^ 3) /
      (1 + d t) * (e i - _) ≤ f i b
    rw [div_mul_eq_mul_div, mul_div_assoc]
    change (1 - 2 * w) ^ 6 * (1 - 1 / (m.siteCount : ℝ) ^ 3) * q ≤ f i b
    by_cases hq : 0 ≤ q
    · have h := canonicalCondensateDensity_ge_of_terminalCubeKernel b v (T i) (hZ (T i)) ⟨0, hN⟩
        hm hn hw₀ hw₁ (mul_nonneg (hρ i).le hq) hRect
      apply (le_div_iff₀ (hρ i)).2
      convert h using 1
      ring
    · have hm₁ : 1 ≤ (m.siteCount : ℝ) := by exact_mod_cast hm
      have hCover : 0 ≤ (1 - 2 * w) ^ 6 * (1 - 1 / (m.siteCount : ℝ) ^ 3) :=
        mul_nonneg (pow_nonneg (by linarith : 0 ≤ 1 - 2 * w) _) (sub_nonneg.mpr
          ((div_le_one (pow_pos (zero_lt_one.trans_le hm₁) 3)).2
            (one_le_pow₀ hm₁)))
      exact (mul_nonpos_of_nonneg_of_nonpos hCover (le_of_not_ge hq)).trans
        (div_nonneg (condensateDensity_nonneg _ _ _) (hρ i).le)

end
end BoseEinstein
