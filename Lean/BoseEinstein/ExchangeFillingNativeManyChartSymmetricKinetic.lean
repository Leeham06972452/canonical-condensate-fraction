import BoseEinstein.ExchangeFillingNativeManyChartSymmetricPosition

/-! The label-orbit normalization preserves the genuine total input kinetic norm. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter Set MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Topology
noncomputable section

open private waveRelabel waveRelabel_ae measurePreserving_waveRelabel
  from BoseEinstein.ExchangeFillingCoordinateRotationWave
open private assignmentStabilizer assignmentStabilizer_card_pos symmetricNormalization symmetricScale
  waveRelabel_comp_input rightPermutation inner_waveRelabel_eq_zero_off_assignment inputShiftAt_comp_perm
  from BoseEinstein.ExchangeFillingNativeManyChartSymmetricInput
open private mem_nativeAssignmentBranch_comp exists_torusPerm_of_stabilizer
  from BoseEinstein.ExchangeFillingNativeManyChartSymmetricPosition

variable {C ι : Type*} [Fintype C] [Fintype ι] [DecidableEq ι] [MeasurableSpace C]
variable {L M : SideLength}

local notation "InPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "ν" => Measure.pi (fun _ : ι ↦ inputVolume C L M)
local notation "Wave" => Lp ℂ 2 ν
local notation "Derivative" => ι × Fin 3 → Wave

private def derivativeRelabel (p : Equiv.Perm ι) (d : Derivative) : Derivative :=
  fun q ↦ waveRelabel p (d (p.symm q.1, q.2))

private def derivativeInner (d e : Derivative) : ℂ := ∑ q, ⟪d q, e q⟫_ℂ

omit [DecidableEq ι] in
private theorem derivativeRelabel_comp (p r : Equiv.Perm ι) (d : Derivative) :
    derivativeRelabel p (derivativeRelabel r d) = derivativeRelabel (r.trans p) d := by
  funext q
  simp only [derivativeRelabel, waveRelabel_comp_input, Equiv.symm_trans, Equiv.trans_apply]

omit [DecidableEq ι] in
private theorem derivativeInner_relabel (p : Equiv.Perm ι) (d e : Derivative) :
    derivativeInner (derivativeRelabel p d) (derivativeRelabel p e) = derivativeInner d e := by
  simp only [derivativeInner, derivativeRelabel, LinearIsometry.inner_map_map]
  exact Equiv.sum_comp (p.symm.prodCongr (Equiv.refl (Fin 3))) (fun q ↦ ⟪d q, e q⟫_ℂ)

private def symmetricDerivativeSum (d : Derivative) : Derivative :=
  ∑ p : Equiv.Perm ι, derivativeRelabel p d

private theorem derivativeRelabel_symmetricSum (p : Equiv.Perm ι) (d : Derivative) :
    derivativeRelabel p (symmetricDerivativeSum d) = symmetricDerivativeSum d := by
  have h : derivativeRelabel p (symmetricDerivativeSum d) =
      ∑ r : Equiv.Perm ι, derivativeRelabel p (derivativeRelabel r d) := by
    funext q
    simp only [symmetricDerivativeSum, derivativeRelabel, Finset.sum_apply, map_sum]
  rw [h]
  simp_rw [derivativeRelabel_comp]
  exact Equiv.sum_comp (rightPermutation p) (fun r ↦ derivativeRelabel r d)

set_option maxHeartbeats 1400000 in
private theorem derivativeInner_symmetricSum (s : ι → Option C) (d : Derivative)
    (hD : ∀ q, ∀ᵐ x ∂ν, x ∉ nativeAssignmentBranch s → d q x = 0)
    (hStab : ∀ p : Equiv.Perm ι, s ∘ p = s → derivativeRelabel p d = d) :
    derivativeInner (symmetricDerivativeSum d) (symmetricDerivativeSum d) =
      (symmetricNormalization s : ℂ) * derivativeInner d d := by
  classical
  have hCross (p : Equiv.Perm ι) : derivativeInner (derivativeRelabel p d) (symmetricDerivativeSum d) =
      derivativeInner d (symmetricDerivativeSum d) := by
    calc
      _ = derivativeInner (derivativeRelabel p d) (derivativeRelabel p (symmetricDerivativeSum d)) :=
        congrArg (derivativeInner (derivativeRelabel p d)) (derivativeRelabel_symmetricSum p d).symm
      _ = _ := derivativeInner_relabel p d _
  have hTerm (p : Equiv.Perm ι) : derivativeInner d (derivativeRelabel p d) =
      if s ∘ p = s then derivativeInner d d else 0 := by
    by_cases hp : s ∘ p = s
    · simp [hStab p hp, hp]
    · simp only [hp, ite_false, derivativeInner, derivativeRelabel]
      exact Finset.sum_eq_zero fun q _ ↦ inner_waveRelabel_eq_zero_off_assignment s p hp (hD q) (hD (p.symm q.1, q.2))
  have hSum : derivativeInner d (symmetricDerivativeSum d) =
      ((assignmentStabilizer s).card : ℂ) * derivativeInner d d := by
    unfold symmetricDerivativeSum derivativeInner
    simp_rw [Finset.sum_apply, inner_sum]
    rw [Finset.sum_comm]
    change (∑ p, derivativeInner d (derivativeRelabel p d)) = _
    simp_rw [hTerm]
    rw [← Finset.sum_filter]
    simp only [assignmentStabilizer, Finset.sum_const, nsmul_eq_mul]
    rfl
  calc
    _ = ∑ p, derivativeInner (derivativeRelabel p d) (symmetricDerivativeSum d) := by
      conv_lhs =>
        unfold symmetricDerivativeSum derivativeInner
      simp_rw [Finset.sum_apply, sum_inner]
      rw [Finset.sum_comm]
      simp only [derivativeInner, symmetricDerivativeSum, Finset.sum_apply]
    _ = _ := by
      simp_rw [hCross, hSum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      simp only [symmetricNormalization, Complex.ofReal_mul, Complex.ofReal_natCast]
      ring

/-- On the true ordered derivative components, support and bosonic covariance
give exact total kinetic additivity through normalization by the label orbit. -/
theorem sum_norm_sq_symmetrizeInputJet_eq (s : ι → Option C) (u : Wave) (d : Derivative)
    (hD : ∀ q, ∀ᵐ x ∂ν, x ∉ nativeAssignmentBranch s → d q x = 0)
    (hStab : ∀ p : Equiv.Perm ι, s ∘ p = s →
      ∀ q : ι × Fin 3, waveRelabel p (d (p.symm q.1, q.2)) = d q) :
    (∑ q, ‖(symmetrizeInputJet s (u, d)).2 q‖ ^ 2) = ∑ q, ‖d q‖ ^ 2 := by
  let N := symmetricNormalization s
  let r : ℝ := (Real.sqrt N)⁻¹
  have hN : 0 < N := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr (assignmentStabilizer_card_pos s))
  have hR := Real.sqrt_pos.2 hN
  have hNorm : r * r * N = 1 := by
    change (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ * N = 1
    nth_rw 3 [← Real.mul_self_sqrt hN.le]
    field_simp [hR.ne']
  have h := derivativeInner_symmetricSum s d hD (fun p hp ↦ funext (hStab p hp))
  have hs : derivativeInner (fun q ↦ (r : ℂ) • symmetricDerivativeSum d q)
      (fun q ↦ (r : ℂ) • symmetricDerivativeSum d q) = derivativeInner d d := by
    unfold derivativeInner at h ⊢
    simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [← Finset.mul_sum, ← Finset.mul_sum, h, ← mul_assoc, ← mul_assoc,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, hNorm, Complex.ofReal_one, one_mul]
  unfold derivativeInner at hs
  have hReal := congrArg Complex.re hs
  simp only [Complex.re_sum, inner_self_eq_norm_sq_to_K] at hReal
  change (∑ q, ((Complex.ofReal ‖(r : ℂ) • symmetricDerivativeSum d q‖) ^ 2).re) =
    ∑ q, ((Complex.ofReal ‖d q‖) ^ 2).re at hReal
  simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hReal
  simpa only [symmetrizeInputJet, symmetricScale, r, N, symmetricDerivativeSum, derivativeRelabel,
    Finset.sum_apply] using hReal

section SectorProducts

variable [DecidableEq C] [MeasurableSingletonClass C]
variable (L M : SideLength) (k : Option C → ℕ) {N : ℕ}

local notation "Labels" => Σ s, Fin (k s)
local notation "B" => inputSpeciesBox L M k
local notation "SPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "νN" => Measure.pi (fun _ : Fin N ↦ inputVolume C L M)
local notation "Dir" => Fin N × Fin 3

omit [DecidableEq ι] [Fintype ι] [MeasurableSpace C] [MeasurableSingletonClass C] [DecidableEq C] in
private theorem orderedProductValueAt_stabilizer (E : Labels ≃ Fin N) {v : Option C → Interaction}
    (f : ∀ s, SmoothTest (B s) (v s))
    (hSym : ∀ s (q : Equiv.Perm (Fin (k s))) z, (f s).toFun (relabelConfiguration (B s) q z) = (f s).toFun z)
    (p : Equiv.Perm (Fin N)) (hp : orderedInputAssignment k E ∘ p = orderedInputAssignment k E)
    (x : Fin N → SPoint) :
    orderedProductValueAt L M k E f (x ∘ p) = orderedProductValueAt L M k E f x := by
  let p' : Equiv.Perm Labels := E.trans (p.trans E.symm)
  have hp' (i : Labels) : (p' i).1 = i.1 := by
    simpa only [p', Equiv.trans_apply, orderedInputAssignment, Function.comp_apply, E.symm_apply_apply] using
      congrFun hp (E i)
  choose q hq using fun s ↦ exists_torusPerm_of_stabilizer k p' hp' s
  have hProj (s : Option C) :
      projectInputSpecies L M k ((x ∘ p) ∘ E) s =
        relabelConfiguration (B s) (q s) (projectInputSpecies L M k (x ∘ E) s) := by
    funext i
    have he : p (E ⟨s, i⟩) = E ⟨s, q s i⟩ := by
      simpa only [p', Equiv.trans_apply, E.apply_symm_apply] using congrArg E (hq s i)
    have hrel := relabelConfiguration_apply (B s) (q s) (projectInputSpecies L M k (x ∘ E) s) i
    rw [hrel]
    simp only [projectInputSpecies, Function.comp_apply, he]
    rfl
  unfold orderedProductValueAt orderedProductValue extendInputSpecies
  by_cases hB : x ∈ nativeAssignmentBranch (orderedInputAssignment k E)
  · have h0 := (comp_mem_inputSpeciesBranch_iff L M k E x).2 hB
    have h1 := (comp_mem_inputSpeciesBranch_iff L M k E (x ∘ p)).2
      ((mem_nativeAssignmentBranch_comp L M _ x p hp).2 hB)
    rw [indicator_of_mem h0, indicator_of_mem h1]
    simp only [Function.comp_apply, hProj]
    exact Finset.prod_congr rfl fun s _ ↦ hSym s (q s) (projectInputSpecies L M k (x ∘ E) s)
  · have h0 := fun h ↦ hB ((comp_mem_inputSpeciesBranch_iff L M k E x).1 h)
    have h1 := fun h ↦ hB ((mem_nativeAssignmentBranch_comp L M _ x p hp).1
      ((comp_mem_inputSpeciesBranch_iff L M k E (x ∘ p)).1 h))
    rw [indicator_of_notMem h0, indicator_of_notMem h1]

omit [DecidableEq ι] [Fintype ι] [MeasurableSpace C] [MeasurableSingletonClass C] [DecidableEq C] in
private theorem inputDerivative_orderedProductValueAt_zero_off (E : Labels ≃ Fin N)
    {v : Option C → Interaction} (f : ∀ s, SmoothTest (B s) (v s)) (a : Fin N) (j : Fin 3)
    (x : Fin N → SPoint) (hx : x ∉ nativeAssignmentBranch (orderedInputAssignment k E)) :
    inputDirectionalDerivative a j (orderedProductValueAt L M k E f) x = 0 := by
  have hShift (t : ℝ) : inputTag L M ∘ inputShiftAt a j t x = inputTag L M ∘ x := by
    funext i
    by_cases hi : i = a
    · subst i
      simp only [Function.comp_apply, inputShiftAt, Function.update_self]
      rcases he : x a with y | ⟨c, y⟩ <;> rfl
    · simp only [Function.comp_apply, inputShiftAt, Function.update_of_ne hi]
  have hPath : (fun t ↦ orderedProductValueAt L M k E f (inputShiftAt a j t x)) = fun _ ↦ 0 := by
    funext t
    have hOff : inputShiftAt a j t x ∉ nativeAssignmentBranch (orderedInputAssignment k E) :=
      fun h ↦ hx ((hShift t).symm.trans h)
    exact indicator_of_notMem (fun h ↦ hOff ((comp_mem_inputSpeciesBranch_iff L M k E _).1 h)) _
  rw [inputDirectionalDerivative, hPath, deriv_const]

omit [DecidableEq ι] [Fintype ι] in
private theorem sum_norm_sq_symmetricProductJetAt_test (E : Labels ≃ Fin N) {v : Option C → Interaction}
    (f : ∀ s, SmoothTest (B s) (v s))
    (hSym : ∀ s (q : Equiv.Perm (Fin (k s))) z, (f s).toFun (relabelConfiguration (B s) q z) = (f s).toFun z) :
    (∑ q : Dir, ‖(symmetricProductJetAt L M k E (fun s ↦ (f s).jet)).2 q‖ ^ 2) =
      ∑ q : Dir, ‖(orderedProductJetAt L M k E (fun s ↦ (f s).jet)).2 q‖ ^ 2 := by
  let J := orderedProductJetAt L M k E (fun s ↦ (f s).jet)
  let U := orderedProductValueAt L M k E f
  have hR (q : Dir) : J.2 q =ᵐ[νN] inputDirectionalDerivative q.1 q.2 U :=
    (orderedProductJetAt_ae_test L M k E f).2 q
  apply sum_norm_sq_symmetrizeInputJet_eq (orderedInputAssignment k E) J.1 J.2
  · intro q
    filter_upwards [hR q] with x hx hOff
    rw [hx]
    exact inputDerivative_orderedProductValueAt_zero_off L M k E f q.1 q.2 x hOff
  · intro p hp q
    have hCov (x : Fin N → SPoint) :
        inputDirectionalDerivative (p.symm q.1) q.2 U (x ∘ p) = inputDirectionalDerivative q.1 q.2 U x := by
      unfold inputDirectionalDerivative
      simp_rw [← inputShiftAt_comp_perm q.1 q.2 _ x p]
      simp_rw [show ∀ y, U (y ∘ p) = U y from orderedProductValueAt_stabilizer L M k E f hSym p hp]
    apply Lp.ext
    filter_upwards [waveRelabel_ae p (J.2 (p.symm q.1, q.2)),
      (measurePreserving_waveRelabel (μ := inputVolume C L M) p).quasiMeasurePreserving.ae (hR (p.symm q.1, q.2)),
      hR q] with x hP hσ hx
    rw [hP, hσ, hx]
    exact hCov x

set_option maxHeartbeats 1300000 in
omit [DecidableEq ι] [Fintype ι] in
/-- The input kinetic energy of the genuine bosonic product is the sum of the
actual physical and independent auxiliary form kinetic energies. -/
theorem sum_norm_sq_symmetricProductJetAt (E : Labels ≃ Fin N)
    {v : Option C → Interaction} (u : ∀ s, Jet (B s)) (hu : ∀ s, u s ∈ formDomain (B s) (v s))
    (hNorm : ∀ s, ‖(u s).1‖ = 1) :
    (∑ q : Dir, ‖(symmetricProductJetAt L M k E u).2 q‖ ^ 2) =
      ∑ s, ∑ q : Direction (B s), ‖(u s).2 q‖ ^ 2 := by
  choose f hSym hf using fun s ↦ exists_exchangeFillingSmoothFormSeq (B s) (v s) (hu s)
  let t (l : ℕ) (s : Option C) := (f s l).jet
  have hT : Tendsto t atTop (𝓝 u) := tendsto_pi_nhds.2 hf
  let energy (J : Lp ℂ 2 νN × (Dir → Lp ℂ 2 νN)) := ∑ q : Dir, ‖J.2 q‖ ^ 2
  have hE : Continuous energy := continuous_finsetSum _ fun q _ ↦
    (((continuous_apply q).comp continuous_snd).norm).pow 2
  have hSymT := ((hE.comp (continuous_symmetricProductJetAt L M k E)).tendsto u).comp hT
  have hOrdT := ((hE.comp (continuous_orderedProductJetAt L M k E)).tendsto u).comp hT
  have hEq : energy (symmetricProductJetAt L M k E u) = energy (orderedProductJetAt L M k E u) :=
    tendsto_nhds_unique hSymT (hOrdT.congr fun l ↦
      (sum_norm_sq_symmetricProductJetAt_test L M k E (fun s ↦ f s l) (fun s ↦ hSym s l)).symm)
  exact hEq.trans (sum_norm_sq_orderedProductJetAt L M k E u hNorm)

section Output

variable {m : ℕ}
local notation "Θ" => Fin (m + 1) → (Fin (m + 1) → SPoint) → ℝ
local notation "Q" => Fin (m + 1) × Fin 3
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "νin" => Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)
local notation "μout" => Measure.pi (fun _ : Fin (m + 1) ↦ pointVolume C L M)

omit [DecidableEq ι] [Fintype ι] in
/-- The actual simultaneous output form of normalized Gibbs factors has the sum
of their original kinetic energies plus the original-input expectations of the
exact screening and surviving rotation weights. -/
theorem exists_jointIsometry_symmetricProduct_totalOutputKinetic
    (E : Labels ≃ Fin (m + 1)) (F : ExchangeFillingNativeChartFamily C L M)
    (θ : Θ) (hθ : ∀ b, Measurable (θ b)) (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (hDiffθ : ∀ (q : Q) b, InputDirectionallyDifferentiable q.1 q.2 (θ b))
    (Bnd : Q → ℝ) (hB : ∀ q, 0 ≤ Bnd q) (hWeight : ∀ q x, F.kineticWeight θ q x ≤ ENNReal.ofReal (Bnd q))
    {v : Option C → Interaction} (u : ∀ s, Jet (B s)) (hu : ∀ s, u s ∈ formDomain (B s) (v s))
    (hNorm : ∀ s, ‖(u s).1‖ = 1)
    (A : Set ((Fin (m + 1) → Point) → ℂ))
    (hA : ∀ f : ∀ s, SmoothTest (B s) (v s), F.jointValue θ (symmetricProductValueAt L M k E f) ∈ A) :
    ∃ e : Q → Lp ℂ 2 μout, (F.jointIsometry θ hθ hPhysical (symmetricProductJetAt L M k E u).1, e) ∈
      closure (outputDirectionalJets A) ∧
      (∑ q, ‖e q‖ ^ 2) = (∑ s, ∑ q : Direction (B s), ‖(u s).2 q‖ ^ 2) +
        ∑ q, ∫ x, (F.kineticWeight θ q x).toReal * ‖(symmetricProductJetAt L M k E u).1 x‖ ^ 2 ∂νin := by
  obtain ⟨e, hGraph, hExact⟩ := exists_jointIsometry_symmetricProduct_outputForm L M k E F θ hθ hPhysical
    hDiffθ Bnd hB hWeight u hu A hA
  refine ⟨e, hGraph, ?_⟩
  simp_rw [hExact, Finset.sum_add_distrib, sum_norm_sq_symmetricProductJetAt L M k E u hu hNorm]

end Output
end SectorProducts
end
end ExchangeFillingNativeChartFamily
end BoseEinstein
