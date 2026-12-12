import BoseEinstein.CanonicalTerminalShortCycleLimit
import BoseEinstein.CanonicalTerminalShortCycleRatio

/-! # The thermodynamic, dilute, and large-terminal-cube order for short cycles -/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

/-- Vary the canonical box through the thermodynamic filter at each
fixed dilute parameter before taking the dilute limit. -/
def volumeThenDilute {ι : Type*} (dilute : Filter ι) (ρ : ι → ℝ) : Filter (ι × Box) :=
  dilute.bind fun u ↦ (thermodynamic (ρ u)).map (Prod.mk u)

theorem eventually_volumeThenDilute {ι : Type*} {dilute : Filter ι} (ρ : ι → ℝ) {p : ι × Box → Prop} :
    (∀ᶠ i in volumeThenDilute dilute ρ, p i) ↔ ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u), p (u, b) := by
  simp only [volumeThenDilute, eventually_bind, eventually_map]

private theorem tendsto_volumeThenDilute_fst {ι : Type*} (dilute : Filter ι) (ρ : ι → ℝ) :
    Tendsto (Prod.fst : ι × Box → ι) (volumeThenDilute dilute ρ) dilute := by
  apply tendsto_def.mpr
  intro s hs
  change ∀ᶠ u in dilute, u ∈ s at hs
  exact (eventually_volumeThenDilute ρ).mpr (hs.mono fun _ hu ↦ Eventually.of_forall fun _ ↦ hu)

theorem tendsto_canonicalParticleCount_thermodynamic {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun b : Box ↦ (b.particles : ℝ)) (thermodynamic ρ) atTop := by
  have hVolume : Tendsto Box.volume (thermodynamic ρ) atTop :=
    (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp (tendsto_side_thermodynamic ρ)
  exact (hVolume.atTop_mul_pos hρ (tendsto_density_thermodynamic ρ)).congr fun b ↦ by
    rw [Box.density, mul_div_left_comm, div_self b.volume_pos.ne', mul_one]

theorem tendsto_volumeThenDilute_side_sq_mul_temperature {ι : Type*} (dilute : Filter ι)
    (ρ : ι → ℝ) (T : ι → Temperature) :
    Tendsto (fun p : ι × Box ↦ p.2.side.val ^ 2 * (T p.1).val) (volumeThenDilute dilute ρ) atTop := by
  apply tendsto_atTop.mpr
  intro a
  exact (eventually_volumeThenDilute ρ).mpr (Eventually.of_forall fun u ↦
    tendsto_atTop.mp ((((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
      (tendsto_side_thermodynamic (ρ u)))).atTop_mul_const (T u).property) a)

theorem terminalShortCycle_halfWidth {ι σ : Type*} {f : Filter ι} {large : Filter σ}
    (P : σ → ℕ) (width : σ → ℝ) (hWidth : ∀ s, 0 < width s) (actualWidth : σ → ι → ℝ)
    (hCube : ∀ s, Tendsto (actualWidth s) f (𝓝 (width s)))
    (hSame : Tendsto (fun s ↦ (P s : ℝ) / (width s) ^ 3) large (𝓝 0)) :
    (∀ s, 0 < width s / 2) ∧ (∀ s, ∀ᶠ i in f, width s / 2 ≤ actualWidth s i) ∧
      Tendsto (fun s ↦ (P s : ℝ) / (width s / 2) ^ 3) large (𝓝 0) := by
  refine ⟨fun s ↦ half_pos (hWidth s), fun s ↦ ?_, ?_⟩
  · exact ((tendsto_order.1 (hCube s)).1 (width s / 2) (half_lt_self (hWidth s))).mono fun _ h ↦ h.le
  · have hSmall := hSame.const_mul 8
    rw [mul_zero] at hSmall
    refine hSmall.congr fun s ↦ ?_
    field_simp [(hWidth s).ne']
    ring

set_option maxHeartbeats 1500000 in
/-- The physical Step 2 count estimate in the order thermodynamic, dilute,
then large terminal cubes. The cube offset is arbitrary. The thermodynamic
side and particle-number requirements follow from the actual box filter. -/
theorem eventually_canonicalTerminalShortDensityError_cube_volumeThenDilute_of_width_lower
    {ι σ : Type*} {dilute : Filter ι} {large : Filter σ}
    (ρ : ι → ℝ) (hρ : ∀ u, 0 < ρ u) (v : ι → Interaction) (T : ι → Temperature)
    (q : ι → Box → ℕ → ℝ) (rate : ι → ℝ)
    (m n : σ → ι → Box → ℕ) (hm : ∀ s u b, 0 < m s u b) (hn : ∀ s u b, 0 < n s u b)
    (site : ∀ s u b, Fin 3 → Fin (m s u b)) (cell : ∀ s u b, Fin 3 → Fin (n s u b))
    (w : σ → ι → Box → ℝ) (hw : ∀ s u b, 0 ≤ w s u b) (hw₁ : ∀ s u b, w s u b < 1 / 2)
    (P : σ → ℕ) (width : σ → ℝ) (hWidth : ∀ s, 0 < width s) {β : ℝ} (hβ : 0 < β)
    (hCube : ∀ s, ∀ᶠ p : ι × Box in volumeThenDilute dilute ρ,
      width s ≤ torusTerminalCubeWidth p.2.side (m s p.1 p.2)
        (n s p.1 p.2) (w s p.1 p.2) / densityLength (ρ p.1))
    (hCutoff : Tendsto P large atTop) (hSame : Tendsto (fun s ↦ (P s : ℝ) / (width s) ^ 3) large (𝓝 0))
    (hTemp : Tendsto (fun u ↦ scaledInverseTemperature (ρ u) (T u)) dilute (𝓝 β))
    (hZ : ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u), 0 < interactionPartitionFunction b (v u) (T u))
    (hQ : ∀ k, Tendsto (fun p : ι × Box ↦ q p.1 p.2 k) (volumeThenDilute dilute ρ) (𝓝 1))
    (hAccept : ∀ k, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u),
      0 ≤ q u b k ∧ 0 < interactionPartitionFunction (b.withParticles (b.particles - (k + 1))) (v u) (T u) ∧
      ENNReal.ofReal (q u b k) ≤ cycleInsertionAcceptance b (v u) (T u)
        (b.particles - (k + 1)) (Nat.succ_pos k))
    (hFixed : ∀ k, Tendsto (fun p : ι × Box ↦
      interactionPartitionFunction (p.2.withParticles (p.2.particles - (k + 1))) (v p.1) (T p.1) /
        interactionPartitionFunction p.2 (v p.1) (T p.1)) (volumeThenDilute dilute ρ) (𝓝 1))
    (hRate : Tendsto rate dilute (𝓝 0))
    (hRemove : ∀ s, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u), ∀ k ≤ min b.particles (2 * P s),
      interactionPartitionFunction (b.withParticles (b.particles - k)) (v u) (T u) /
        interactionPartitionFunction b (v u) (T u) ≤ Real.exp (rate u * k)) :
    let thermal := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
    ∀ ε > (0 : ℝ), ∀ᶠ s in large, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u),
      canonicalTerminalShortDensityError b (v u) (T u)
        (torusTerminalCube b.side (site s u b) (w s u b) (cell s u b)) (P s) (ρ u) thermal < ε := by
  intro thermal ε hε
  have hFst := tendsto_volumeThenDilute_fst dilute ρ
  have hFit (s : σ) : ∀ᶠ i in volumeThenDilute dilute ρ, P s ≤ i.2.particles :=
    (eventually_volumeThenDilute ρ).mpr (Eventually.of_forall fun u ↦
      (tendsto_atTop.mp (tendsto_canonicalParticleCount_thermodynamic (hρ u)) (P s : ℝ)).mono
        (fun b hb ↦ by exact_mod_cast hb))
  have h := eventually_canonicalTerminalShortDensityError_cube_successive_of_width_lower
    (Prod.snd : ι × Box → Box) (v ∘ Prod.fst) (T ∘ Prod.fst) (ρ ∘ Prod.fst)
    (fun p k ↦ q p.1 p.2 k) (rate ∘ Prod.fst) (fun p ↦ hρ p.1) ((eventually_volumeThenDilute ρ).mpr hZ)
    (fun s p ↦ m s p.1 p.2) (fun s p ↦ n s p.1 p.2) (fun s p ↦ hm s p.1 p.2) (fun s p ↦ hn s p.1 p.2)
    (fun s p ↦ site s p.1 p.2) (fun s p ↦ cell s p.1 p.2) (fun s p ↦ w s p.1 p.2)
    (fun s p ↦ hw s p.1 p.2) (fun s p ↦ hw₁ s p.1 p.2) P width hWidth hβ hCube hCutoff hSame
    (hTemp.comp hFst) (tendsto_volumeThenDilute_side_sq_mul_temperature dilute ρ T) hFit hQ
    (fun k ↦ (eventually_volumeThenDilute ρ).mpr (hAccept k)) hFixed (hRate.comp hFst)
    (fun s ↦ (eventually_volumeThenDilute ρ).mpr (hRemove s)) ε hε
  exact h.mono fun s hs ↦ (eventually_volumeThenDilute ρ).mp hs

/-- Specialization to a convergent scaled width. -/
theorem eventually_canonicalTerminalShortDensityError_cube_volumeThenDilute
    {ι σ : Type*} {dilute : Filter ι} {large : Filter σ}
    (ρ : ι → ℝ) (hρ : ∀ u, 0 < ρ u) (v : ι → Interaction) (T : ι → Temperature)
    (q : ι → Box → ℕ → ℝ) (rate : ι → ℝ)
    (m n : σ → ι → Box → ℕ) (hm : ∀ s u b, 0 < m s u b) (hn : ∀ s u b, 0 < n s u b)
    (site : ∀ s u b, Fin 3 → Fin (m s u b)) (cell : ∀ s u b, Fin 3 → Fin (n s u b))
    (w : σ → ι → Box → ℝ) (hw : ∀ s u b, 0 ≤ w s u b) (hw₁ : ∀ s u b, w s u b < 1 / 2)
    (P : σ → ℕ) (width : σ → ℝ) (hWidth : ∀ s, 0 < width s) {β : ℝ} (hβ : 0 < β)
    (hCube : ∀ s, Tendsto (fun p : ι × Box ↦ torusTerminalCubeWidth p.2.side (m s p.1 p.2)
      (n s p.1 p.2) (w s p.1 p.2) / densityLength (ρ p.1)) (volumeThenDilute dilute ρ) (𝓝 (width s)))
    (hCutoff : Tendsto P large atTop) (hSame : Tendsto (fun s ↦ (P s : ℝ) / (width s) ^ 3) large (𝓝 0))
    (hTemp : Tendsto (fun u ↦ scaledInverseTemperature (ρ u) (T u)) dilute (𝓝 β))
    (hZ : ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u), 0 < interactionPartitionFunction b (v u) (T u))
    (hQ : ∀ k, Tendsto (fun p : ι × Box ↦ q p.1 p.2 k) (volumeThenDilute dilute ρ) (𝓝 1))
    (hAccept : ∀ k, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u),
      0 ≤ q u b k ∧ 0 < interactionPartitionFunction (b.withParticles (b.particles - (k + 1))) (v u) (T u) ∧
      ENNReal.ofReal (q u b k) ≤ cycleInsertionAcceptance b (v u) (T u)
        (b.particles - (k + 1)) (Nat.succ_pos k))
    (hFixed : ∀ k, Tendsto (fun p : ι × Box ↦
      interactionPartitionFunction (p.2.withParticles (p.2.particles - (k + 1))) (v p.1) (T p.1) /
        interactionPartitionFunction p.2 (v p.1) (T p.1)) (volumeThenDilute dilute ρ) (𝓝 1))
    (hRate : Tendsto rate dilute (𝓝 0))
    (hRemove : ∀ s, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u), ∀ k ≤ min b.particles (2 * P s),
      interactionPartitionFunction (b.withParticles (b.particles - k)) (v u) (T u) /
        interactionPartitionFunction b (v u) (T u) ≤ Real.exp (rate u * k)) :
    let thermal := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
    ∀ ε > (0 : ℝ), ∀ᶠ s in large, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u),
      canonicalTerminalShortDensityError b (v u) (T u)
        (torusTerminalCube b.side (site s u b) (w s u b) (cell s u b)) (P s) (ρ u) thermal < ε := by
  obtain ⟨hHalf, hLower, hSmall⟩ := terminalShortCycle_halfWidth P width hWidth _ hCube hSame
  exact eventually_canonicalTerminalShortDensityError_cube_volumeThenDilute_of_width_lower
    ρ hρ v T q rate m n hm hn site cell w hw hw₁ P (fun s ↦ width s / 2) hHalf hβ hLower hCutoff hSmall
    hTemp hZ hQ hAccept hFixed hRate hRemove


end
end BoseEinstein
