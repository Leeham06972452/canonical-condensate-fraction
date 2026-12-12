import BoseEinstein.CartesianFockExponential
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! # Density of smooth compactly supported probes on a physical local cube -/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped ENNReal Topology
open private cartesianCutVolume from BoseEinstein.CanonicalTerminalCoherentProjection

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The open interior of the physical terminal cube. -/
abbrev terminalCubeInterior (L : SideLength) : Set (Fin 3 → ℝ) :=
  univ.pi fun _ ↦ Ioo 0 L.val

private theorem ae_mem_terminalCubeInterior (L : SideLength) :
    ∀ᵐ x ∂cartesianCutVolume (cartesianTerminalCube L.val), x ∈ terminalCubeInterior L := by
  let ν := (volume : Measure (Fin 3 → ℝ))
  have hEq : terminalCubeInterior L =ᵐ[ν] cartesianTerminalCube L.val := by
    change (univ.pi fun _ : Fin 3 ↦ Ioo (0 : ℝ) L.val) =ᵐ[Measure.pi fun _ ↦ volume]
      (univ.pi fun _ : Fin 3 ↦ Ioc (0 : ℝ) L.val)
    exact Measure.pi_Ioo_ae_eq_pi_Ioc
  filter_upwards [ae_restrict_of_ae hEq,
    ae_restrict_mem (measurableSet_cartesianTerminalCube L.val)] with x hxe hx
  exact hxe.mpr hx

/-- Local orbitals represented by globally smooth compactly supported
functions vanishing outside the open cube. Their support is allowed to
approach the cube boundary. -/
def terminalCubeSmoothProbes (L : SideLength) :
    Set (CartesianCutOrbital (cartesianTerminalCube L.val)) :=
  {u | ∃ f : (Fin 3 → ℝ) → ℂ,
    (u : (Fin 3 → ℝ) → ℂ) =ᵐ[cartesianCutVolume (cartesianTerminalCube L.val)] f ∧
      HasCompactSupport f ∧ ContDiff ℝ smoothOrder f ∧ Function.support f ⊆ terminalCubeInterior L}

set_option maxHeartbeats 900000 in
/-- The physical Weyl tests on smoothly localized probes determine the
normal state because these probes are dense in the cube's orbital space. -/
theorem dense_terminalCubeSmoothProbes (L : SideLength) : Dense (terminalCubeSmoothProbes L) := by
  let Q := cartesianTerminalCube L.val
  let ν := cartesianCutVolume Q
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hDense := Lp.dense_hasCompactSupport_contDiff (μ := ν) (F := ℂ) (p := 2) (by norm_num)
  refine fun u ↦ closure_minimal ?_ isClosed_closure (hDense u)
  rintro v ⟨g, hv, hgSupp, hgSmooth⟩
  have hOpen : IsOpen (terminalCubeInterior L) := isOpen_set_pi finite_univ (fun _ _ ↦ isOpen_Ioo)
  obtain ⟨χ, hSupp, hχ, hRange⟩ := hOpen.exists_contDiff_support_eq (n := ⊤)
  let θ (n : ℕ) (x : Fin 3 → ℝ) := (1 - Real.exp (-((n : ℝ) * χ x))) • g x
  have hθSmooth (n : ℕ) : ContDiff ℝ smoothOrder (θ n) := by
    have hSc : ContDiff ℝ smoothOrder (fun x ↦ 1 - Real.exp (-((n : ℝ) * χ x))) :=
      contDiff_const.sub (Real.contDiff_exp.comp ((contDiff_const.mul hχ).neg))
    exact hSc.smul hgSmooth
  have hθSupp (n : ℕ) : HasCompactSupport (θ n) := by
    apply hgSupp.mono
    intro x hx
    change θ n x ≠ 0 at hx
    change g x ≠ 0
    intro hxg
    exact hx (by simp [θ, hxg])
  have hθLocal (n : ℕ) : Function.support (θ n) ⊆ terminalCubeInterior L := by
    intro x hx
    change θ n x ≠ 0 at hx
    by_contra hx'
    have hχx : χ x = 0 := notMem_support.mp (hSupp ▸ hx')
    exact hx (by simp [θ, hχx])
  have hθ (n : ℕ) : MemLp (θ n) 2 ν :=
    (hθSmooth n).continuous.memLp_of_hasCompactSupport (hθSupp n)
  have hg : MemLp g 2 ν := hgSmooth.continuous.memLp_of_hasCompactSupport hgSupp
  have hv' : hg.toLp g = v :=
    Lp.ext (hg.coeFn_toLp.trans hv.symm)
  let v' (n : ℕ) := (hθ n).toLp (θ n)
  have hDiff (n : ℕ) (x : Fin 3 → ℝ) :
      θ n x - g x = (-Real.exp (-((n : ℝ) * χ x))) • g x := by
    dsimp only [θ]
    rw [sub_smul, one_smul]
    simp
  have hBound (n : ℕ) (x : Fin 3 → ℝ) : ‖θ n x - g x‖ ≤ ‖g x‖ := by
    have hχx : 0 ≤ χ x := (hRange (mem_range_self x)).1
    rw [hDiff, norm_smul, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hχx)))
  have hPoint : ∀ᵐ x ∂ν, Tendsto (fun n ↦ ‖θ n x - g x‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [ae_mem_terminalCubeInterior L] with x hx
    have hχne : χ x ≠ 0 := by simpa [← hSupp] using hx
    have hχpos : 0 < χ x := lt_of_le_of_ne (hRange (mem_range_self x)).1 hχne.symm
    have hInf : Tendsto (fun n : ℕ ↦ (n : ℝ) * χ x) atTop atTop := by
      refine tendsto_atTop.mpr fun y ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (y / χ x)
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (div_le_iff₀ hχpos).mp (hN.le.trans (by exact_mod_cast hn))
    have hexp := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hInf)
    simp_rw [hDiff, norm_smul, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa only [Function.comp_apply, zero_mul, zero_pow (by decide : 2 ≠ 0)] using
      (hexp.mul_const ‖g x‖).pow 2
  have hFn (n : ℕ) : AEStronglyMeasurable (fun x ↦ ‖θ n x - g x‖ ^ 2) ν :=
    (((hθSmooth n).continuous.sub hgSmooth.continuous).norm.pow 2).aestronglyMeasurable
  have hConv := tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖g x‖ ^ 2)
    (.of_forall hFn) (.of_forall fun n ↦ .of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hBound n x) 2)
    (hg.integrable_norm_pow (by decide)) hPoint
  have hNorm (n : ℕ) : ‖v' n - v‖ ^ 2 = ∫ x, ‖θ n x - g x‖ ^ 2 ∂ν := by
    rw [← hv']
    change ‖(hθ n).toLp (θ n) - hg.toLp g‖ ^ 2 = _
    rw [← MemLp.toLp_sub, norm_toLp_complex_sq]
    rfl
  simp only [integral_zero, ← hNorm] at hConv
  have hLim : Tendsto v' atTop (𝓝 v) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hSqrt := (Real.continuous_sqrt.tendsto 0).comp hConv
    change Tendsto (fun n ↦ Real.sqrt (‖v' n - v‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) at hSqrt
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hSqrt
  exact mem_closure_of_tendsto hLim (.of_forall fun n ↦
    ⟨θ n, (hθ n).coeFn_toLp, hθSupp n, hθSmooth n, hθLocal n⟩)

end
end BoseEinstein
