import BoseEinstein.IdealAnnulusOccupationBoundaryLimit
import BoseEinstein.IdealAnnulusFilledModes
import BoseEinstein.IdealAnnulusCellProduct

/-!
# Separated occupation weight limits

The close-pair cutoff can be removed at fixed boundary collar, and the
collar can then shrink. A finite capped cell trial sum approaches its
ideal Dirichlet sum in these successive limits.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Topology

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private theorem norm_toLp_real_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]
  exact ((real_inner_self_eq_norm_sq _).trans (by rw [Real.norm_eq_abs, sq_abs]))

private theorem tendsto_integral_sq_of_integral_sq_sub {ι X : Type*} {l : Filter ι}
    [MeasurableSpace X] {μ : Measure X} {f : ι → X → ℝ} {g : X → ℝ}
    (hf : ∀ i, MemLp (f i) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun i ↦ ∫ x, (f i x - g x) ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, f i x ^ 2 ∂μ) l (𝓝 (∫ x, g x ^ 2 ∂μ)) := by
  have hAt (i : ι) : ‖(hf i).toLp (f i) - hg.toLp g‖ ^ 2 = ∫ x, (f i x - g x) ^ 2 ∂μ := by
    rw [← MemLp.toLp_sub]
    exact norm_toLp_real_sq ((hf i).sub hg)
  have hNorm : Tendsto (fun i ↦ ‖(hf i).toLp (f i) - hg.toLp g‖) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, ← hAt, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp h
  have hLp : Tendsto (fun i ↦ (hf i).toLp (f i)) l (𝓝 (hg.toLp g)) :=
    tendsto_iff_norm_sub_tendsto_zero.2 hNorm
  simpa only [norm_toLp_real_sq] using hLp.norm.pow 2

private theorem support_collaredDirichletOccupation_subset (L : SideLength) {N : ℕ}
    (n : Occupation N) {ε : ℝ} (hε : 0 < ε) :
    Function.support (collaredDirichletOccupation L n ε) ⊆ dirichletConfigurationCell L N :=
  subset_closure.trans (tsupport_collaredDirichletOccupation_subset L n hε)

private theorem fderiv_zero_outside_tsupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {x : E} (hx : x ∉ tsupport F) :
    fderiv ℝ F x = 0 := by
  have hz : F =ᶠ[𝓝 x] (fun _ ↦ 0) := notMem_tsupport_iff_eventuallyEq.1 hx
  exact hz.fderiv_eq.trans (congrFun (fderiv_const (𝕜 := ℝ) (0 : ℝ)) x)

private theorem integral_sq_eq_cell_of_tsupport_subset (L : SideLength) {N : ℕ}
    {F : (Fin N → Fin 3 → ℝ) → ℝ} (hF : tsupport F ⊆ dirichletConfigurationCell L N) :
    (∫ X, F X ^ 2) = ∫ X in dirichletConfigurationCell L N, F X ^ 2 := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro X hX
  have hzero : F X = 0 := Function.notMem_support.1 (fun h ↦ hX (hF (subset_closure h)))
  rw [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

private theorem integral_fderiv_sq_eq_cell_of_tsupport_subset (L : SideLength) {N : ℕ}
    {F : (Fin N → Fin 3 → ℝ) → ℝ} (hF : tsupport F ⊆ dirichletConfigurationCell L N)
    (e : Fin N → Fin 3 → ℝ) :
    (∫ X, fderiv ℝ F X e ^ 2) = ∫ X in dirichletConfigurationCell L N, fderiv ℝ F X e ^ 2 := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro X hX
  rw [fderiv_zero_outside_tsupport (fun h ↦ hX (hF h)), zero_apply,
    zero_pow (by decide : (2 : ℕ) ≠ 0)]

/-- At fixed collar, the squared global norm tends to the squared norm
of the collared occupation on the Dirichlet cell. -/
theorem tendsto_integral_separatedDirichletOccupation_sq (L : SideLength) {N : ℕ}
    (n : Occupation N) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun r : ℝ ↦ ∫ X, separatedDirichletOccupation L n ε r X ^ 2) (𝓝[>] 0)
      (𝓝 (∫ X in dirichletConfigurationCell L N, collaredDirichletOccupation L n ε X ^ 2)) := by
  let F := collaredDirichletOccupation L n ε
  have hSupport := tsupport_collaredDirichletOccupation_subset L n hε
  rw [← integral_sq_eq_cell_of_tsupport_subset L hSupport]
  apply tendsto_integral_sq_of_integral_sq_sub
    (fun r ↦ (contDiff_separatedDirichletOccupation L n ε r).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_separatedDirichletOccupation L n hε r))
    ((contDiff_collaredDirichletOccupation L n ε).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_collaredDirichletOccupation L n hε))
  obtain ⟨C, hC, hCb⟩ := separationCutoff_mul_integral_sq_error_le L.val
    (contDiff_collaredDirichletOccupation L n ε).continuous
  have hLim : Tendsto (fun r : ℝ ↦ C * r ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have hr : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := tendsto_id'.2 nhdsWithin_le_nhds
    simpa only [zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero] using (hr.pow 3).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun r ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hLim
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
  convert hCb r hr using 1
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro X hX
  have hz : F X = 0 := Function.notMem_support.1 (fun h ↦
    hX (dirichletConfigurationCell_subset_closedBall L N (support_collaredDirichletOccupation_subset L n hε h)))
  change (separationCutoff r X * F X - F X) ^ 2 = 0
  rw [hz, mul_zero, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

/-- At fixed collar, each squared global derivative norm tends to the
corresponding form integral without the contact cutoff. -/
theorem tendsto_integral_fderiv_separatedDirichletOccupation_sq (L : SideLength) {N : ℕ}
    (n : Occupation N) {ε : ℝ} (hε : 0 < ε) (e : Fin N → Fin 3 → ℝ) :
    Tendsto (fun r : ℝ ↦ ∫ X, fderiv ℝ (separatedDirichletOccupation L n ε r) X e ^ 2) (𝓝[>] 0)
      (𝓝 (∫ X in dirichletConfigurationCell L N, fderiv ℝ (collaredDirichletOccupation L n ε) X e ^ 2)) := by
  let F := collaredDirichletOccupation L n ε
  have hSupport := tsupport_collaredDirichletOccupation_subset L n hε
  rw [← integral_fderiv_sq_eq_cell_of_tsupport_subset L hSupport e]
  have hMem {G : (Fin N → Fin 3 → ℝ) → ℝ} (hG : ContDiff ℝ smoothOrder G) (hGc : HasCompactSupport G) :
      MemLp (fun X ↦ fderiv ℝ G X e) 2 volume :=
    ((hG.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hGc.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ e))
  refine tendsto_integral_sq_of_integral_sq_sub
    (fun r ↦ hMem (contDiff_separatedDirichletOccupation L n ε r) (hasCompactSupport_separatedDirichletOccupation L n hε r))
    (hMem (contDiff_collaredDirichletOccupation L n ε) (hasCompactSupport_collaredDirichletOccupation L n hε)) ?_
  refine (tendsto_separationCutoff_mul_fderiv_sq_error L.val
    (contDiff_collaredDirichletOccupation L n ε) e).congr' (Eventually.of_forall fun r ↦ ?_)
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro X hX
  have hNotCell : X ∉ dirichletConfigurationCell L N := fun h ↦ hX (dirichletConfigurationCell_subset_closedBall L N h)
  change (fderiv ℝ (separatedDirichletOccupation L n ε r) X e - fderiv ℝ F X e) ^ 2 = 0
  rw [fderiv_zero_outside_tsupport (fun h ↦ hNotCell (hSupport h)),
    fderiv_zero_outside_tsupport (fun h ↦ hNotCell (tsupport_separatedDirichletOccupation_subset L n hε r h)),
    zero_apply, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]

/-- A wave of squared norm `s` and squared derivative sum `e` contributes
this weight at inverse temperature `β` in the rescaled cell. -/
def dirichletTrialWeight (β s e : ℝ) : ℝ :=
  s * Real.exp (-((β / (4 * Real.pi)) * (e / s)))

theorem tendsto_dirichletTrialWeight {ι : Type*} {l : Filter ι} {β s e : ι → ℝ}
    {β₀ s₀ e₀ : ℝ} (hβ : Tendsto β l (𝓝 β₀)) (hs : Tendsto s l (𝓝 s₀))
    (he : Tendsto e l (𝓝 e₀)) (hs₀ : s₀ ≠ 0) :
    Tendsto (fun i ↦ dirichletTrialWeight (β i) (s i) (e i)) l (𝓝 (dirichletTrialWeight β₀ s₀ e₀)) :=
  hs.mul (Real.continuous_exp.continuousAt.tendsto.comp (((hβ.div_const _).mul (he.div hs hs₀)).neg))

/-- The squared norm of a real configuration wave on the whole coordinate space. -/
def cellWaveSquaredNorm {N : ℕ} (F : (Fin N → Fin 3 → ℝ) → ℝ) : ℝ :=
  ∫ X, F X ^ 2

/-- The sum of squared Cartesian derivatives of a real configuration wave. -/
def cellWaveKineticEnergy {N : ℕ} (F : (Fin N → Fin 3 → ℝ) → ℝ) : ℝ :=
  ∑ p : Fin N × Fin 3, ∫ X, fderiv ℝ F X (Pi.single p.1 (Pi.single p.2 1)) ^ 2

/-- A fixed positive boundary collar and a shrinking contact radius
suffice to retain the finite ideal Dirichlet partition weight to any
given additive accuracy. -/
theorem eventually_separatedDirichletOccupation_weightSum_ge {Ω ι : Type*}
    [Fintype Ω] {l : Filter ι} (L : SideLength) {N : ℕ} (n : Ω → Occupation N)
    (hn : ∀ a k, k ∈ (n a).counts.support → ∀ j, 0 < k j)
    {β r : ι → ℝ} {β₀ δ : ℝ} (hβ : Tendsto β l (𝓝 β₀)) (hr : Tendsto r l (𝓝[>] 0))
    (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), ∀ᶠ i in l,
      (∀ a, 0 < cellWaveSquaredNorm (separatedDirichletOccupation L (n a) ε (r i))) ∧
      (∑ a, dirichletTrialWeight β₀ 1 (dirichletOccupationKineticEnergy L (n a))) - δ ≤
        ∑ a, dirichletTrialWeight (β i)
          (cellWaveSquaredNorm (separatedDirichletOccupation L (n a) ε (r i)))
          (cellWaveKineticEnergy (separatedDirichletOccupation L (n a) ε (r i))) := by
  classical
  let P := Fin N × Fin 3
  let s (ε : ℝ) (a : Ω) := ∫ X in dirichletConfigurationCell L N, collaredDirichletOccupation L (n a) ε X ^ 2
  let e (ε : ℝ) (a : Ω) := ∑ p : P, ∫ X in dirichletConfigurationCell L N,
    fderiv ℝ (collaredDirichletOccupation L (n a) ε) X (Pi.single p.1 (Pi.single p.2 1)) ^ 2
  let W (ε : ℝ) := ∑ a, dirichletTrialWeight β₀ (s ε a) (e ε a)
  let W₀ := ∑ a, dirichletTrialWeight β₀ 1 (dirichletOccupationKineticEnergy L (n a))
  have hs (a : Ω) : Tendsto (fun ε ↦ s ε a) (𝓝[>] 0) (𝓝 1) := by
    have h : (∫ X in dirichletConfigurationCell L N, dirichletOccupationWave L (n a) X ^ 2) = 1 := by
      simpa only [pow_two, ↓reduceIte] using integral_dirichletOccupationWave_mul L (hn a) (hn a)
    rw [← h]
    exact tendsto_integral_collaredDirichletOccupation_sq L (n a)
  have he (a : Ω) : Tendsto (fun ε ↦ e ε a) (𝓝[>] 0) (𝓝 (dirichletOccupationKineticEnergy L (n a))) := by
    have h := tendsto_finsetSum Finset.univ fun p : P ↦ fun _ ↦
      tendsto_integral_fderiv_collaredDirichletOccupation_sq L (n a) (Pi.single p.1 (Pi.single p.2 1))
    simp_rw [dirichletOccupationWave_fderiv_apply] at h
    rw [sum_integral_dirichletOccupationPartial_sq L (n a) (hn a)] at h
    exact h
  have hW : Tendsto W (𝓝[>] 0) (𝓝 W₀) :=
    tendsto_finsetSum Finset.univ fun a _ ↦
      tendsto_dirichletTrialWeight tendsto_const_nhds (hs a) (he a) one_ne_zero
  have hS₀ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ a, 0 < s ε a :=
    Filter.eventually_all.2 fun a ↦ (tendsto_order.1 (hs a)).1 0 zero_lt_one
  have hδ₀ : W₀ - δ / 2 < W₀ := sub_lt_self _ (half_pos hδ)
  have hPos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hS, hWε⟩ := (hPos.and
    (hS₀.and ((tendsto_order.1 hW).1 _ hδ₀))).exists
  let F (i : ι) (a : Ω) := separatedDirichletOccupation L (n a) ε (r i)
  have hs' (a : Ω) : Tendsto (fun i ↦ cellWaveSquaredNorm (F i a)) l (𝓝 (s ε a)) :=
    (tendsto_integral_separatedDirichletOccupation_sq L (n a) hε).comp hr
  have he' (a : Ω) : Tendsto (fun i ↦ cellWaveKineticEnergy (F i a)) l (𝓝 (e ε a)) :=
    tendsto_finsetSum Finset.univ fun p : P ↦ fun _ ↦
      (tendsto_integral_fderiv_separatedDirichletOccupation_sq L (n a) hε (Pi.single p.1 (Pi.single p.2 1))).comp hr
  have hW' : Tendsto (fun i ↦ ∑ a, dirichletTrialWeight (β i)
      (cellWaveSquaredNorm (F i a)) (cellWaveKineticEnergy (F i a))) l (𝓝 (W ε)) :=
    tendsto_finsetSum Finset.univ fun a _ ↦ tendsto_dirichletTrialWeight hβ (hs' a) (he' a) (hS a).ne'
  refine ⟨ε, hε, ?_⟩
  have hS₁ : ∀ᶠ i in l, ∀ a, 0 < cellWaveSquaredNorm (F i a) :=
    Filter.eventually_all.2 fun a ↦ (tendsto_order.1 (hs' a)).1 0 (hS a)
  filter_upwards [hS₁, (tendsto_order.1 hW').1 _ (sub_lt_self (W ε) (half_pos hδ))] with i hSi hWi
  refine ⟨hSi, ?_⟩
  change W₀ - δ ≤ _
  linarith only [hWε, hWi]

end
end BoseEinstein
