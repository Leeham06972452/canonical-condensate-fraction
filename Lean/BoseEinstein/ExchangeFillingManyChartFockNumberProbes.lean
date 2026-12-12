import BoseEinstein.ExchangeFillingManyChartArmProbeMass
import BoseEinstein.ExchangeFillingManyChartKineticProbeMean

/-! Exact outgoing number law from the same measured probes used by entropy. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

open private hasSum_prod_of_nonneg_rows from BoseEinstein.FockHusimiSpectralCost
open private hasSum_exchangeFillingLpNorm from BoseEinstein.ExchangeFillingManyChartOccupationAmbient

variable {S : Type} [Fintype S] (L : S → SideLength)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (L t)))
local notation "B[" n "," t "]" => Box.mk n (L t)
local notation "Rest[" t "]" => ({s : S // s ≠ t} → ℕ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- Measured Fock probes of an actual bosonic native arm determine its
exact physical, auxiliary, or discarded number distribution. -/
theorem numberWeight_eq_exchangeFillingGradedArmMass {J : Type} (t : S) {v : Interaction}
    (out : FockSpectralTrial (L t) v) (ψ : J → ExchangeFillingOccupationAmbient η) (p : J → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hP : Summable p) (hNorm : ∀ j, ‖ψ j‖ ≤ 1)
    (hBos : ∀ j k, ψ j k ∈ exchangeBosonicSector η k)
    {I : (ℕ × Rest[t]) → Type}
    (A : ∀ n (d : Rest[t]), HilbertBasis (I (n,d)) ℂ
      (Lp ℂ 2 (exchangeSectorSpectatorMeasure η (exchangeFillingGradedArmCounts t n d) t)))
    (hProbe : ∀ n (u : ConfigurationL2 B[n,t]), (out.exchangeFillingExpectation (exchangeFillingFockSectorProbe n u)).re =
      ∑' j, p j * ∑' d, exchangeFillingGradedArmProbe η t (ψ j) n u d) (n : ℕ) :
    out.numberWeight n = ∑' jd : J × Rest[t], p jd.1 * ‖ψ jd.1 (exchangeFillingGradedArmCounts t n jd.2)‖ ^ 2 := by
  let k := exchangeFillingGradedArmCounts t n
  let g (j : J) (d : Rest[t]) := ‖ψ j (k d)‖ ^ 2
  have hInj : Function.Injective k := fun _ _ h ↦ funext fun d ↦ by
    simpa only [k, exchangeFillingGradedArmCounts_other] using congrFun h d.val
  have hg (j : J) : Summable (g j) :=
    (hasSum_exchangeFillingLpNorm (H := fun k ↦ ExchangeSectorL2 η k) (ψ j)).summable.comp_injective hInj
  have hGS (j : J) : (∑' d, g j d) ≤ 1 := by
    let f (k : S → ℕ) := ‖ψ j k‖ ^ 2
    have hF : HasSum f (‖ψ j‖ ^ 2) := hasSum_exchangeFillingLpNorm (H := fun k ↦ ExchangeSectorL2 η k) (ψ j)
    calc
      _ ≤ ∑' k, f k := Summable.tsum_le_tsum_of_inj k hInj
        (fun k _ ↦ show 0 ≤ f k from sq_nonneg _) (fun d ↦ show f (k d) ≤ f (k d) from le_rfl)
        (hg j) hF.summable
      _ = ‖ψ j‖ ^ 2 := hF.tsum_eq
      _ ≤ 1 := by nlinarith only [norm_nonneg (ψ j), hNorm j]
  let m (jd : J × Rest[t]) := p jd.1 * g jd.1 jd.2
  have hm : Summable m := (summable_prod_of_nonneg (fun jd ↦ mul_nonneg (hp jd.1) (sq_nonneg _))).2
    ⟨fun j ↦ (hg j).mul_left (p j), hP.of_nonneg_of_le (fun j ↦ tsum_nonneg fun d ↦ mul_nonneg (hp j) (sq_nonneg _))
      (fun j ↦ by
        change (∑' d, p j * g j d) ≤ p j
        rw [tsum_mul_left]
        exact mul_le_of_le_one_right (hp j) (hGS j))⟩
  let q (jd : J × Rest[t]) (i : Occupation n) := p jd.1 * exchangeFillingGradedArmProbe η t (ψ jd.1) n
    ((occupationBasis B[n,t]) i).val jd.2
  have hRow (jd : J × Rest[t]) : HasSum (q jd) (m jd) :=
    (hasSum_exchangeFillingGradedArmProbe_mass L t (ψ jd.1) n jd.2 (hBos jd.1 (k jd.2)) (A n jd.2)).mul_left (p jd.1)
  have hQ : HasSum (fun z : (J × Rest[t]) × Occupation n ↦ q z.1 z.2) (∑' jd, m jd) :=
    hasSum_prod_of_nonneg_rows (fun z ↦ mul_nonneg (hp z.1.1) (sq_nonneg _)) hRow hm.hasSum
  have hSwap := (Equiv.prodComm (Occupation n) (J × Rest[t])).hasSum_iff.mpr hQ
  have hTotal := hSwap.prod_fiberwise (fun i ↦ (hSwap.summable.prod_factor i).hasSum)
  have hPhy (i : Occupation n) : out.modeProbability ⟨n, i⟩ = ∑' jd, q jd i := by
    rw [← out.exchangeFillingExpectation_probeOccupation ⟨n, i⟩, hProbe]
    have hS : Summable (fun jd ↦ q jd i) := hSwap.summable.prod_factor i
    calc
      _ = ∑' j, ∑' d : Rest[t], q (j,d) i := by
        apply tsum_congr
        intro j
        change (p j * ∑' d, exchangeFillingGradedArmProbe η t (ψ j) n ((occupationBasis B[n,t]) i).val d) =
          ∑' d, p j * exchangeFillingGradedArmProbe η t (ψ j) n ((occupationBasis B[n,t]) i).val d
        rw [tsum_mul_left]
      _ = _ := (hS.tsum_prod' hS.prod_factor).symm
  have hOut : HasSum (fun i : Occupation n ↦ out.modeProbability ⟨n, i⟩) (out.numberWeight n) := by
    simpa only [FockSpectralTrial.modeProbability, mul_one] using (out.conditionalModeProbability_hasSum n).mul_left (out.numberWeight n)
  exact hOut.unique (hTotal.congr_fun hPhy)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
