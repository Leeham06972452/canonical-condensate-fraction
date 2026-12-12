import BoseEinstein.ExchangeFillingManyChartRankOne

/-! Regrouping a joint reduced weight by the actual spectator occupations. -/
namespace BoseEinstein

open MeasureTheory
open scoped Classical ENNReal InnerProductSpace
noncomputable section

variable {S : Type*} [Fintype S] {X : S → Type*} [∀ s, MeasurableSpace (X s)]
variable (μ : ∀ s, Measure (X s)) [∀ s, IsFiniteMeasure (μ s)]
variable {I : S → ℕ → Type*} [∀ s n, Countable (I s n)]

local notation "OneArm[" s "," n "]" => Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ μ s)
local notation "ArmMode[" s "]" => Σ n, I s n
local notation "Other[" s "]" => {t : S // t ≠ s}

private abbrev GradedProbeBases (I : S → ℕ → Type*) :=
  ∀ (s : S) (n : ℕ), HilbertBasis (I s n) ℂ (OneArm[s,n])

/-- The actual squared partial inner product for one exact occupation vector. -/
def exchangeFillingOccupationArmProbe (s : S) (ψ : ExchangeFillingOccupationAmbient μ)
    (k : S → ℕ) (u : OneArm[s,k s]) : ℝ :=
  ‖partialInnerProductL u (exchangeSectorArmWave μ k s (ψ k))‖ ^ 2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Resolve the spectator modes at fixed native particle counts, leaving the
intrinsic rank-one probe of the original occupation sector. -/
theorem hasSum_exchangeFillingGradedColumn_fixedCounts (B : GradedProbeBases μ I)
    (s : S) (ψ : ExchangeFillingOccupationAmbient μ) (k : S → ℕ) (n : ℕ) (hn : k s = n) (i : I s n) :
    HasSum (fun j : ∀ t : Other[s], I t.val (k t.val) ↦
      ‖exchangeFillingGradedColumnCoefficient μ B s ψ
        ((Equiv.piSplitAt s (fun t ↦ ArmMode[t])).symm
          (⟨n, i⟩, fun t ↦ ⟨k t.val, j t⟩))‖ ^ 2)
      (exchangeFillingOccupationArmProbe μ s ψ k
        (cast (congrArg (fun m : ℕ ↦ (OneArm[s,m] : Type _)) hn.symm) (B s n i))) := by
  subst n
  let D := exchangeFillingProductBasis (fun t : Other[s] ↦ Measure.pi fun _ : Fin (k t.val) ↦ μ t.val)
    (fun t ↦ B t.val (k t.val))
  let f := exchangeSectorArmWave μ k s (ψ k)
  refine (hasSum_localExchangeOutputColumn_probe D f (B s (k s) i)).congr_fun fun j ↦ ?_
  symm
  let e := Equiv.piSplitAt s (fun t ↦ ArmMode[t])
  let d := Equiv.piSplitAt s (fun t ↦ I t (k t))
  let x (t : S) : ArmMode[t] := ⟨k t, d.symm (i, j) t⟩
  have hEq : e.symm (⟨k s, i⟩, fun t ↦ ⟨k t.val, j t⟩) = x := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · change (⟨k s, i⟩ : ArmMode[s]) = ⟨k s, d.symm (i, j) s⟩
      simp [d]
    · funext t
      change (⟨k t.val, j t⟩ : ArmMode[t.val]) = ⟨k t.val, d.symm (i, j) t.val⟩
      simp [d, Equiv.piSplitAt_symm_apply, t.property]
  change ‖⟪B s (k s) i, localExchangeOutputColumn f (D j)⟫_ℂ‖ ^ 2 =
    ‖exchangeFillingGradedColumnCoefficient μ B s ψ
      (e.symm (⟨k s, i⟩, fun t ↦ ⟨k t.val, j t⟩))‖ ^ 2
  rw [hEq]
  have hSel : d.symm (i, j) s = i := by simp [d]
  have hOther : (fun t : Other[s] ↦ d.symm (i, j) t.val) = j := by
    funext t
    simp [d, Equiv.piSplitAt_symm_apply, t.property]
  change ‖⟪B s (k s) i, localExchangeOutputColumn f (D j)⟫_ℂ‖ ^ 2 =
    ‖⟪B s (k s) (d.symm (i, j) s), localExchangeOutputColumn f (D (fun t ↦ d.symm (i, j) t.val))⟫_ℂ‖ ^ 2
  rw [hSel, hOther]

/-- The unique occupation with a specified number in the selected arm. -/
def exchangeFillingGradedArmCounts (s : S) (n : ℕ) (d : Other[s] → ℕ) : S → ℕ :=
  (Equiv.piSplitAt s (fun _ : S ↦ ℕ)).symm (n, d)

omit [Fintype S] in
theorem exchangeFillingGradedArmCounts_self (s : S) (n : ℕ) (d : Other[s] → ℕ) :
    exchangeFillingGradedArmCounts s n d s = n := by simp [exchangeFillingGradedArmCounts]

omit [Fintype S] in
theorem exchangeFillingGradedArmCounts_other (s : S) (n : ℕ) (d : Other[s] → ℕ) (t : Other[s]) :
    exchangeFillingGradedArmCounts s n d t.val = d t := by
  simp [exchangeFillingGradedArmCounts, Equiv.piSplitAt_symm_apply, t.property]

/-- The rank-one probe in the genuine selected torus and exact original
spectator occupation, independent of any spectator spectral basis. -/
def exchangeFillingGradedArmProbe (s : S) (ψ : ExchangeFillingOccupationAmbient μ)
    (n : ℕ) (u : OneArm[s,n]) (d : Other[s] → ℕ) : ℝ :=
  exchangeFillingOccupationArmProbe μ s ψ (exchangeFillingGradedArmCounts s n d)
    (cast (congrArg (fun m : ℕ ↦ (OneArm[s,m] : Type _)) (exchangeFillingGradedArmCounts_self s n d).symm) u)

set_option maxHeartbeats 950000 in
/-- One entire measured basis row splits into the true occupation-specific
probe masses over all spectator numbers. -/
theorem hasSum_exchangeFillingGradedArmProbe (B : GradedProbeBases μ I)
    (s : S) (ψ : ExchangeFillingOccupationAmbient μ) (n : ℕ) (i : I s n) :
    HasSum (exchangeFillingGradedArmProbe μ s ψ n (B s n i))
      (∑' j : ∀ t : Other[s], ArmMode[t.val],
        ‖exchangeFillingGradedColumnCoefficient μ B s ψ
          ((Equiv.piSplitAt s (fun t ↦ ArmMode[t])).symm (⟨n, i⟩, j))‖ ^ 2) := by
  let e := exchangeFillingOccupationIndexEquiv (S := Other[s]) (fun t ↦ I t.val)
  let f (x : ∀ t : Other[s], ArmMode[t.val]) := ‖exchangeFillingGradedColumnCoefficient μ B s ψ
    ((Equiv.piSplitAt s (fun t ↦ ArmMode[t])).symm (⟨n, i⟩, x))‖ ^ 2
  have hS : Summable f := by
    let F := (exchangeFillingOccupationBasis μ B).repr ψ
    let E (x : ∀ t : Other[s], ArmMode[t.val]) := (Equiv.piSplitAt s (fun t ↦ ArmMode[t])).symm (⟨n, i⟩, x)
    have hE : Function.Injective E := fun _ _ h ↦ congrArg Prod.snd ((Equiv.piSplitAt s _).symm.injective h)
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) F
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    exact (h.summable.comp_injective hE).congr fun x ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2)
      (exchangeFillingOccupationBasis_repr_gradedColumn μ B s ψ (E x))
  have hRow (d : Other[s] → ℕ) : HasSum (fun j : ∀ t : Other[s], I t.val (d t) ↦ f (fun t ↦ ⟨d t, j t⟩))
      (exchangeFillingGradedArmProbe μ s ψ n (B s n i) d) := by
    let k := exchangeFillingGradedArmCounts s n d
    let hK := exchangeFillingGradedArmCounts_self s n d
    let hD := exchangeFillingGradedArmCounts_other s n d
    let E : (∀ t : Other[s], I t.val (d t)) ≃ (∀ t : Other[s], I t.val (k t.val)) :=
      Equiv.piCongrRight (fun t ↦ Equiv.cast (congrArg (I t.val) (hD t).symm))
    refine (E.hasSum_iff.mpr (hasSum_exchangeFillingGradedColumn_fixedCounts μ B s ψ k n hK i)).congr_fun fun j ↦ ?_
    apply congrArg f
    funext t
    apply Sigma.ext (hD t).symm
    exact (cast_heq _ _).symm
  let g (z : Σ d : Other[s] → ℕ, ∀ t : Other[s], I t.val (d t)) := f (fun t ↦ ⟨z.1 t, z.2 t⟩)
  have hT : HasSum g (∑' x, f x) := (e.symm.hasSum_iff (f := f)).mpr hS.hasSum
  have hTotal := ((summable_sigma_of_nonneg (f := g) (fun _ ↦ sq_nonneg _)).mp hT.summable).2
  have hOuter : Summable (exchangeFillingGradedArmProbe μ s ψ n (B s n i)) :=
    hTotal.congr fun d ↦ (hRow d).tsum_eq
  have hEq : (∑' d, exchangeFillingGradedArmProbe μ s ψ n (B s n i) d) = ∑' x, f x :=
    (hOuter.hasSum.sigma_of_hasSum hRow hT.summable).unique hT
  change HasSum (exchangeFillingGradedArmProbe μ s ψ n (B s n i)) (∑' x, f x)
  rw [← hEq]
  exact hOuter.hasSum

end
end BoseEinstein
