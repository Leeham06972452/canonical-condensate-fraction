import BoseEinstein.ExchangeFillingUpperGridOccupationReadout
import BoseEinstein.ExchangeFillingUpperMixedPlateauWeight
import BoseEinstein.ExchangeFillingRetainedOccupationMarginal

/-! The actual upper exchanged Fock marginal exactly preserves physical grid multiple counts. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private exchangeFillingMixedArmColumn from BoseEinstein.ExchangeFillingMixedArmColumns
open private exchangeMixedOccupationLabel_count_le from BoseEinstein.ExchangeFillingMixedOccupationMass

noncomputable section

local instance upperMixedGridOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations (Option Bool) n) :=
  Fintype.ofFinite _

private theorem integral_retainedArm_eq_sum_position
    {L M : SideLength} (k : Option Bool → ℕ) (n : ℕ) (hn : k (some true) = n)
    (U : ExchangeSectorL2 (exchangeFillingOutputSpeciesVolume L M) k)
    {I J : Type} [Countable I] [Countable J]
    (A : HilbertBasis I ℂ (ConfigurationL2 ⟨n, M⟩))
    (B : HilbertBasis J ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure (exchangeFillingOutputSpeciesVolume L M) k (some true))))
    (G : Configuration ⟨n, M⟩ → ℝ) (hG : Measurable G) (h₀ : ∀ x, 0 ≤ G x)
    {D : ℝ} (hD : ∀ x, G x ≤ D) :
    (∫ x, G (fun i ↦ x (some true) (Fin.cast hn.symm i)) * ‖U x‖ ^ 2
      ∂exchangeSectorMeasure (exchangeFillingOutputSpeciesVolume L M) k) =
      ∑' j, ∫ x, G x * ‖localExchangeOutputColumn (exchangeFillingRetainedArmWave k n hn U) (B j) x‖ ^ 2 := by
  subst n
  exact integral_exchangeSectorArmWave_eq_sum_column_position (exchangeFillingOutputSpeciesVolume L M) k
    (some true) U A B G hG h₀ hD

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- The exact retained spectral marginal of the actual upper canonical-ideal
exchange has the original physical plateau multiple count. The column
hypotheses are the actual spectator trace and its form summability, so the
auxiliary comparison interaction is not part of the position test. -/
theorem exchangeFillingCanonicalUpperIdealGibbs_localGridMultipleCountMean_eq
    {b : Box} {v : Interaction} (s : SectorSpectralTrial b v)
    (M : SideLength) (o : Torus b.side)
    {K r d l : ℝ} {p : ℕ} (hK : 0 < K) (hL : 5 * K ≤ b.side.val) (hM : 5 * K ≤ M.val)
    (hr : 0 < r) (hrL : 6 * r < b.side.val) (hrM : 6 * r < M.val)
    (hl : 0 < l) (hd : d ≤ 2 * K) (hp : l * (p : ℝ) = d)
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (w : Interaction) :
    let Q := s.Index × (ℕ × ExcitedOccupation)
    let N (q : Q) := b.particles + idealExchangeInputNumber q.2
    let corner := exchangeUpperAuxiliaryChartCorner M K
    let W (q : Q) := exchangeFillingCanonicalUpperIdealFockExchange o corner hK hL hM hr hrL hrM
      (exchangeFillingIdealGibbsInputVector s M q) (N q)
    let wt (q : Q) := s.weight q.1 * displacedThermalWeight M β u q.2
    let ν := exchangeFillingOutputSpeciesVolume b.side M
    let F (n : ℕ) := ExchangeMixedArmFiber N (some true : Option Bool) n
    let qWeight (n : ℕ) (z : F n) := wt z.val.1
    let base : Fin 3 → ℝ := fun _ ↦ (M.val - d) / 2
    ∀ {I : ℕ → Type} [∀ n, Countable (I n)] {J : ∀ n, F n → Type} [∀ n z, Countable (J n z)],
    ∀ (_A : ∀ n, HilbertBasis (I n) ℂ (ConfigurationL2 ⟨n, M⟩))
      (B : ∀ n (z : F n), HilbertBasis (J n z) ℂ
        (Lp ℂ 2 (exchangeSectorSpectatorMeasure ν z.val.2.val (some true))))
      (C : ∀ n z, J n z → hilbertFormDomain ⟨n, M⟩ w),
      (∀ n z j, (formEmbedding ⟨n, M⟩ w (C n z j)).val =
        localExchangeOutputColumn (exchangeFillingRetainedArmWave z.val.2.val n z.property
          (W z.val.1 z.val.2).val) (B n z j)) →
      (∀ n z, Summable (fun j ↦ ‖C n z j‖ ^ 2)) →
      ∀ (hForm : ∀ n, Summable (fun z : Σ i, J n i ↦ ‖exchangeFillingMixedArmColumn qWeight C n z‖ ^ 2))
        (hMass : HasSum (fun n ↦ scatteringTrialSectorMass (exchangeFillingMixedArmColumn qWeight C n)) 1)
        (hNumber : Summable (fun n ↦ scatteringTrialSectorMass (exchangeFillingMixedArmColumn qWeight C n) * (n : ℝ))),
        (exchangeFillingFockOfColumns (exchangeFillingMixedArmColumn qWeight C) hForm hMass hNumber).localGridMultipleCountMean base l (localSubdivisionFinset p) =
          ∑' i, s.weight i * ∫ X,
            (∑ c ∈ localSubdivisionFinset p,
              (localMultipleCount (localExchangeLift b.side o ⁻¹' exchangeUpperPlateauSubcell K d l c) X : ℝ)) *
              ‖(formEmbedding b v (s.state i)).val X‖ ^ 2 := by
  intro Q N corner W wt ν F qWeight base I _ J _ A B C hC hF hForm hMass hNumber
  let cells := localSubdivisionFinset p
  let G (n : ℕ) := exchangeGridMultipleCountTest ⟨n, M⟩ base l cells
  let Z := ExchangeMixedOccupationLabel (S := Option Bool) N
  let AOcc (z : Z) := ∫ x, G (z.2.val (some true)) (x (some true)) * ‖(W z.1 z.2).val x‖ ^ 2
    ∂exchangeSectorMeasure ν z.2.val
  let P (X : Configuration b) : ℝ := ∑ c ∈ cells,
    (localMultipleCount (localExchangeLift b.side o ⁻¹' exchangeUpperPlateauSubcell K d l c) X : ℝ)
  let APhys (i : s.Index) := ∫ X, P X * ‖(formEmbedding b v (s.state i)).val X‖ ^ 2
  have hW (q : Q) : ‖W q‖ = 1 := by
    unfold W
    rw [norm_exchangeFillingCanonicalUpperIdealFockExchange_sector]
    exact norm_exchangeFillingIdealGibbsInputVector_sector s M q
  have hOcc (z : Z) : 0 ≤ AOcc z ∧ AOcc z ≤ (cells.card : ℝ) * (N z.1 : ℝ) * ‖W z.1 z.2‖ ^ 2 := by
    let m := z.2.val (some true)
    let wf := (W z.1 z.2).val
    obtain ⟨hG, hG₀, hD, _⟩ := exchangeGridMultipleCountTest_properties ⟨m, M⟩ base l cells
    have hProj : Measurable (fun x : ExchangeSectorPositions (exchangeFillingOutputTorus b.side M) z.2.val ↦ x (some true)) :=
      measurable_pi_apply _
    have hMeas : Measurable (fun x : ExchangeSectorPositions (exchangeFillingOutputTorus b.side M) z.2.val ↦
        G m (x (some true))) := hG.comp hProj
    refine ⟨integral_nonneg (fun x ↦ mul_nonneg (hG₀ _) (sq_nonneg _)), ?_⟩
    have hBound (x : ExchangeSectorPositions (exchangeFillingOutputTorus b.side M) z.2.val) :
        G m (x (some true)) ≤ (cells.card : ℝ) * (N z.1 : ℝ) :=
      (hD _).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (exchangeMixedOccupationLabel_count_le N (some true) z)) (Nat.cast_nonneg _))
    have hInt := integrable_weighted_norm_sq _ hMeas (fun _ ↦ hG₀ _) hBound wf
    have hConst := integrable_weighted_norm_sq (fun _ ↦ (cells.card : ℝ) * (N z.1 : ℝ))
      measurable_const (fun _ ↦ by positivity) (fun _ ↦ le_rfl) wf
    have hLe := integral_mono hInt hConst (fun x ↦ mul_le_mul_of_nonneg_right (hBound x) (sq_nonneg _))
    have hNorm := norm_toLp_complex_sq (Lp.memLp wf)
    rw [Lp.toLp_coeFn] at hNorm
    rw [integral_const_mul, ← hNorm] at hLe
    exact hLe
  have hColumn (n : ℕ) (z : F n) :
      AOcc z.val = ∑' j, ∫ x, G n x * ‖(formEmbedding ⟨n, M⟩ w (C n z j)).val x‖ ^ 2 := by
    obtain ⟨hG, hG₀, hD, _⟩ := exchangeGridMultipleCountTest_properties ⟨n, M⟩ base l cells
    have hRead := integral_retainedArm_eq_sum_position z.val.2.val n z.property (W z.val.1 z.val.2).val
      (A n) (B n z) (G n) hG hG₀ hD
    refine Eq.trans ?_ (hRead.trans (tsum_congr (fun j ↦ by rw [hC n z j])))
    rcases z with ⟨z, rfl⟩
    rfl
  have hMixed := exchangeFillingFockOfMixedColumns_localGridMultipleCountMean qWeight
    (fun _ z ↦ mul_nonneg (s.weight_nonneg z.val.1.1) (displacedThermalWeight_pos M β u z.val.1.2).le)
    C hF hForm hMass hNumber base l cells
  refine hMixed.trans ?_
  trans (∑' n, ∑' z : F n, qWeight n z * AOcc z.val)
  · apply tsum_congr
    intro n
    apply tsum_congr
    intro z
    exact congrArg (qWeight n z * ·) (hColumn n z).symm
  have hTotal : (∑' n, ∑' z : F n, qWeight n z * AOcc z.val) =
      ∑' q : Q, wt q * ∑' k, AOcc ⟨q, k⟩ :=
    tsum_exchangeFillingMixedArmFiber_position ν N (some true) wt
      (fun q ↦ mul_nonneg (s.weight_nonneg q.1) (displacedThermalWeight_pos M β u q.2).le)
      (summable_exchangeFillingIdealGibbsInput_totalNumber s M hβ hu) W hW AOcc
      (Nat.cast_nonneg _) (fun z ↦ (hOcc z).1) (fun z ↦ (hOcc z).2)
  refine hTotal.trans ?_
  have hTrace (q : Q) : (∑' k, AOcc ⟨q, k⟩) = APhys q.1 := by
    rw [tsum_fintype]
    exact exchangeFillingCanonicalUpperIdealGibbs_gridOccupationMultiple_expectation s M o
      hK hL hM hr hrL hrM hl hd hp q
  trans (∑' q : Q, wt q * APhys q.1)
  · exact tsum_congr (fun q ↦ congrArg (wt q * ·) (hTrace q))
  have hP₀ (X : Configuration b) : 0 ≤ P X := Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)
  have hPB (X : Configuration b) : P X ≤ (cells.card : ℝ) * b.particles := by
    calc
      _ ≤ ∑ c ∈ cells, (b.particles : ℝ) := by
        apply Finset.sum_le_sum
        intro c _
        exact_mod_cast (localMultipleCount_le_labels
          (localExchangeLift b.side o ⁻¹' exchangeUpperPlateauSubcell K d l c) X).trans_eq (Fintype.card_fin b.particles)
      _ = _ := by simp
  have hP : Measurable P := Finset.measurable_fun_sum _ (fun c _ ↦ measurable_localMultipleCount_real
    ((measurePreserving_localExchangeLift b.side o).measurable (measurableSet_localHalfOpenCube _ _)))
  have hAP (i : s.Index) : 0 ≤ APhys i ∧ APhys i ≤ (cells.card : ℝ) * b.particles := by
    let f := (formEmbedding b v (s.state i)).val
    have hInt := integrable_weighted_norm_sq P hP hP₀ hPB f
    have hConst := integrable_weighted_norm_sq (fun _ : Configuration b ↦ (cells.card : ℝ) * b.particles)
      measurable_const (fun _ ↦ by positivity) (fun _ ↦ le_rfl) f
    have h := integral_mono hInt hConst (fun X ↦ mul_le_mul_of_nonneg_right (hPB X) (sq_nonneg _))
    have hNorm := norm_toLp_complex_sq (Lp.memLp f)
    rw [Lp.toLp_coeFn] at hNorm
    have hFnorm : ‖f‖ = 1 := s.orthonormal_state.norm_eq_one i
    rw [integral_const_mul, ← hNorm, hFnorm, one_pow, mul_one] at h
    exact ⟨integral_nonneg (fun X ↦ mul_nonneg (hP₀ X) (sq_nonneg _)), h⟩
  exact tsum_exchangeFillingIdealGibbsInput_physical_position s M hβ hu APhys (fun i ↦ (hAP i).1)
    ((s.weight_sum.summable.mul_right ((cells.card : ℝ) * b.particles)).of_nonneg_of_le
      (fun i ↦ mul_nonneg (s.weight_nonneg i) (hAP i).1)
      (fun i ↦ mul_le_mul_of_nonneg_left (hAP i).2 (s.weight_nonneg i)))

end
end BoseEinstein
