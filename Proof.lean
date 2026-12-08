import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.ENNReal.Operations
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Real
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Goodness-of-Fit Test for the Hüsler–Reiss Domain of Attraction

Faithful, self-contained Lean 4 formalization and unconditional disproof for
`solveall:goodness-of-fit-test-for-the-husler-reiss-domain-of-attraction`
(authoritative source: `goodness-of-fit-test-for-the-husler-reiss-domain-of-attraction.md`).

We prove that for every dimension `d ≥ 2` and every significance level `α ∈ (0, 1)`, no sequence
of measurable tests `φ n : (Fin n → Fin d → ℝ) → ℝ` taking values in `[0, 1]` (covering all
deterministic `{0, 1}` tests, randomized tests, full-sample tests, and—since every constructed
distribution has exact standard `Pareto(1)` univariate margins with `U_i = X_i` a.s.—also
oracle-margin and threshold-exceedance tests based on `{U_i : R_i > r_n}`) can satisfy pointwise
asymptotic size control `sup_{F ∈ H₀} limsup_{n → ∞} E_F[φ_n] ≤ α` together with either:
1. Consistency against fixed alternatives (or any uniformly nontrivial `limsup` power `β > α`),
   even when alternatives are restricted to genuine max-domain-of-attraction distributions
   `H₁^MDA = (⋃_G D(G)) \ D_HR`; or
2. Everywhere-nontrivial `liminf` power on `H₁` (`∀ F ∈ H₁, liminf_{n → ∞} E_F[φ_n] > α`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology Matrix Set
open scoped ENNReal NNReal BigOperators Function

namespace SolveAll.HuslerReissDomainGoodnessOfFit

/-! ### Section 1: Exact Real Exponential `rexp` and Natural Logarithm `rlog` -/

section ExpLog

/-- Exact real exponential function defined via its everywhere-convergent Maclaurin series. -/
noncomputable def rexp (x : ℝ) : ℝ :=
  ∑' k : ℕ, x ^ k / (Nat.factorial k : ℝ)

lemma summable_abs_exp_series (x : ℝ) :
    Summable (fun k : ℕ => |x| ^ k / (Nat.factorial k : ℝ)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |x|)
  have hbound : ∀ k : ℕ, |x| ^ (N + k) / (Nat.factorial (N + k) : ℝ) ≤
      (|x| ^ N / (Nat.factorial N : ℝ)) * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hfac : (Nat.factorial (N + (k + 1)) : ℝ) =
          ((N + k + 1 : ℕ) : ℝ) * (Nat.factorial (N + k) : ℝ) := by
        rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul]
      have hpos_fac : (0 : ℝ) < (Nat.factorial (N + k) : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hstep : |x| / ((N + k + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
        have hgt : 2 * |x| < ((N + k + 1 : ℕ) : ℝ) := by
          have : (N : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ N + k + 1)
          linarith
        have hpos : (0 : ℝ) < ((N + k + 1 : ℕ) : ℝ) := by positivity
        rw [div_le_div_iff₀ hpos two_pos]
        linarith
      calc |x| ^ (N + (k + 1)) / (Nat.factorial (N + (k + 1)) : ℝ)
          = (|x| / ((N + k + 1 : ℕ) : ℝ)) * (|x| ^ (N + k) / (Nat.factorial (N + k) : ℝ)) := by
              rw [hfac, ← Nat.add_assoc, pow_succ']
              ring
        _ ≤ (1 / 2 : ℝ) * ((|x| ^ N / (Nat.factorial N : ℝ)) * (1 / 2 : ℝ) ^ k) := by
              refine mul_le_mul hstep ih ?_ (by positivity)
              positivity
        _ = (|x| ^ N / (Nat.factorial N : ℝ)) * (1 / 2 : ℝ) ^ (k + 1) := by
              rw [pow_succ']; ring
  have hgeom : Summable (fun k : ℕ => (|x| ^ N / (Nat.factorial N : ℝ)) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  have hshift : Summable (fun k : ℕ => |x| ^ (N + k) / (Nat.factorial (N + k) : ℝ)) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hbound hgeom
  rw [← summable_nat_add_iff N]
  simpa [Nat.add_comm] using hshift

lemma summable_exp_series (x : ℝ) :
    Summable (fun k : ℕ => x ^ k / (Nat.factorial k : ℝ)) := by
  refine Summable.of_norm ?_
  simpa [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast] using summable_abs_exp_series x

lemma rexp_zero : rexp 0 = 1 := by
  unfold rexp
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

lemma rexp_add (x y : ℝ) : rexp (x + y) = rexp x * rexp y := by
  unfold rexp
  have hx := summable_exp_series x
  have hy := summable_exp_series y
  have hx_norm : Summable (fun k => ‖x ^ k / (Nat.factorial k : ℝ)‖) := by
    simpa [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast] using summable_abs_exp_series x
  have hy_norm : Summable (fun k => ‖y ^ k / (Nat.factorial k : ℝ)‖) := by
    simpa [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast] using summable_abs_exp_series y
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hx_norm hy_norm]
  refine tsum_congr fun n => ?_
  rw [add_pow, div_eq_mul_inv, Finset.sum_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (x ^ i / (Nat.factorial i : ℝ)) * (y ^ j / (Nat.factorial j : ℝ)))]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) =
      (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfnk : (Nat.factorial (n - k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← div_eq_mul_inv]
  field_simp [hfn, hfk, hfnk]
  calc x ^ k * y ^ (n - k) * (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) *
        (Nat.factorial (n - k) : ℝ)
      = x ^ k * y ^ (n - k) *
          ((Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ)) := by ring
    _ = x ^ k * y ^ (n - k) * (Nat.factorial n : ℝ) := by rw [hchoose]

lemma rexp_mul_rexp_neg (x : ℝ) : rexp x * rexp (-x) = 1 := by
  rw [← rexp_add, add_neg_cancel, rexp_zero]

lemma rexp_pos (x : ℝ) : 0 < rexp x := by
  have hne : rexp (x / 2) ≠ 0 := by
    intro h0
    have := rexp_mul_rexp_neg (x / 2)
    rw [h0, zero_mul] at this
    norm_num at this
  have hsq : rexp x = rexp (x / 2) * rexp (x / 2) := by
    rw [← rexp_add]; congr 1; ring
  rw [hsq]
  exact mul_self_pos.mpr hne

lemma rexp_neg (x : ℝ) : rexp (-x) = (rexp x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  exact rexp_mul_rexp_neg x

lemma rexp_sub (x y : ℝ) : rexp (x - y) = rexp x / rexp y := by
  rw [sub_eq_add_neg, rexp_add, rexp_neg, div_eq_mul_inv]

lemma one_add_le_rexp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 1 + x ≤ rexp x := by
  unfold rexp
  have hsub : ∑ k ∈ Finset.range 2, x ^ k / (Nat.factorial k : ℝ) ≤
      ∑' k : ℕ, x ^ k / (Nat.factorial k : ℝ) :=
    Summable.sum_le_tsum (Finset.range 2) (fun k _ => by positivity) (summable_exp_series x)
  simpa [Finset.sum_range_succ] using hsub

lemma one_add_le_rexp (x : ℝ) : 1 + x ≤ rexp x := by
  by_cases hx : 0 ≤ x
  · exact one_add_le_rexp_of_nonneg hx
  · push_neg at hx
    by_cases hx1 : x ≤ -1
    · linarith [rexp_pos x]
    · push_neg at hx1
      -- Pair terms: rexp x = (1 + x) + ∑' m, (x^(2m+2)/(2m+2)! + x^(2m+3)/(2m+3)!), each pair ≥ 0.
      have hts : HasSum (fun k : ℕ => x ^ k / (Nat.factorial k : ℝ)) (rexp x) :=
        (summable_exp_series x).hasSum
      have hpair : ∀ m : ℕ, 0 ≤ x ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ) +
          x ^ (2 * m + 3) / (Nat.factorial (2 * m + 3) : ℝ) := by
        intro m
        have hfac : (Nat.factorial (2 * m + 3) : ℝ) =
            ((2 * m + 3 : ℕ) : ℝ) * (Nat.factorial (2 * m + 2) : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hpos : (0 : ℝ) < (Nat.factorial (2 * m + 3) : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hnum : 0 ≤ x ^ (2 * m + 2) * (((2 * m + 3 : ℕ) : ℝ) + x) := by
          have heven : 0 ≤ x ^ (2 * m + 2) := by
            have : x ^ (2 * m + 2) = (x ^ (m + 1)) ^ 2 := by rw [← pow_mul]; congr 1; omega
            rw [this]; exact sq_nonneg _
          have hlin : 0 ≤ ((2 * m + 3 : ℕ) : ℝ) + x := by
            have : (3 : ℝ) ≤ ((2 * m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2 * m + 3)
            linarith
          exact mul_nonneg heven hlin
        have heq : x ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ) +
            x ^ (2 * m + 3) / (Nat.factorial (2 * m + 3) : ℝ) =
            x ^ (2 * m + 2) * (((2 * m + 3 : ℕ) : ℝ) + x) / (Nat.factorial (2 * m + 3) : ℝ) := by
          have hf2 : (Nat.factorial (2 * m + 2) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hf3 : (Nat.factorial (2 * m + 3) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          rw [pow_succ, hfac] at *
          field_simp [hf2]
          ring
        rw [heq]
        exact div_nonneg hnum hpos.le
      have hge : ∀ N : ℕ, 1 + x ≤ ∑ k ∈ Finset.range (2 * N + 2),
          x ^ k / (Nat.factorial k : ℝ) := by
        intro N
        induction N with
        | zero => simp [Finset.sum_range_succ]
        | succ N ih =>
          have hstep : 2 * (N + 1) + 2 = (2 * N + 2) + 1 + 1 := by omega
          rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ]
          linarith [hpair N]
      have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (2 * N + 2),
          x ^ k / (Nat.factorial k : ℝ)) atTop (𝓝 (rexp x)) := by
        have hsub : Tendsto (fun N : ℕ => 2 * N + 2) atTop atTop :=
          tendsto_atTop_mono (fun N => by omega : ∀ N, N ≤ 2 * N + 2) tendsto_id
        exact hts.tendsto_sum_nat.comp hsub
      exact ge_of_tendsto htend (Eventually.of_forall hge)

lemma rexp_strictMono : StrictMono rexp := by
  intro x y hxy
  have h1 : 1 < rexp (y - x) := by linarith [one_add_le_rexp (y - x)]
  have h2 : rexp y = rexp x * rexp (y - x) := by rw [← rexp_add]; congr 1; ring
  rw [h2]
  exact lt_mul_of_one_lt_right (rexp_pos x) h1

lemma rexp_abs_sub_one_le {h : ℝ} (hh : |h| ≤ 1 / 2) : |rexp h - 1| ≤ 2 * |h| := by
  have h1 : rexp h - 1 = ∑' k : ℕ, h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
    unfold rexp
    rw [Summable.tsum_eq_zero_add (summable_exp_series h)]
    simp
  rw [h1]
  have hterm : ∀ k : ℕ, ‖h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)‖ ≤ |h| * (1 / 2 : ℝ) ^ k := by
    intro k
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    have hfac : (1 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (k + 1))
    calc |h| ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)
        ≤ |h| ^ (k + 1) / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hfac
      _ = |h| * |h| ^ k := by rw [div_one, pow_succ']
      _ ≤ |h| * (1 / 2 : ℝ) ^ k := by gcongr
  have hgeom : Summable (fun k : ℕ => |h| * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  have hsum_norm : Summable (fun k : ℕ => ‖h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom
  calc |∑' k : ℕ, h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)|
      = ‖∑' k : ℕ, h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, |h| * (1 / 2 : ℝ) ^ k := hsum_norm.tsum_le_tsum hterm hgeom
    _ = |h| * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
    _ = |h| * (1 - 1 / 2 : ℝ)⁻¹ := by rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    _ = 2 * |h| := by norm_num; ring

lemma rexp_continuous : Continuous rexp := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨min (1 / 2) (ε / (4 * rexp x)), by positivity [rexp_pos x], fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hdiff : rexp y - rexp x = rexp x * (rexp (y - x) - 1) := by
    rw [mul_sub, mul_one, ← rexp_add]; congr 1; ring
  have hsmall : |y - x| ≤ 1 / 2 := le_of_lt (lt_of_lt_of_le hy (min_le_left _ _))
  have hsmall2 : |y - x| < ε / (4 * rexp x) := lt_of_lt_of_le hy (min_le_right _ _)
  rw [hdiff, abs_mul, abs_of_pos (rexp_pos x)]
  calc rexp x * |rexp (y - x) - 1|
      ≤ rexp x * (2 * |y - x|) :=
        mul_le_mul_of_nonneg_left (rexp_abs_sub_one_le hsmall) (rexp_pos x).le
    _ < rexp x * (2 * (ε / (4 * rexp x))) := by gcongr; exact rexp_pos x
    _ = ε / 2 := by field_simp [(rexp_pos x).ne']; ring
    _ < ε := by linarith

lemma rexp_tendsto_atTop : Tendsto rexp atTop atTop :=
  tendsto_atTop_mono one_add_le_rexp (tendsto_atTop_add_const_left atTop 1 tendsto_id)

lemma rexp_tendsto_atBot : Tendsto rexp atBot (𝓝 0) := by
  have h : rexp = fun x => (rexp (-x))⁻¹ := by ext x; rw [rexp_neg, inv_inv]
  rw [h]
  exact tendsto_inv_atTop_zero.comp (rexp_tendsto_atTop.comp tendsto_neg_atBot_atTop)

lemma rexp_existsUnique {y : ℝ} (hy : 0 < y) : ∃! x : ℝ, rexp x = y := by
  have ha : ∃ a : ℝ, rexp a ≤ y := by
    have h := (tendsto_order.mp rexp_tendsto_atBot).2 y hy
    obtain ⟨a, ha⟩ := eventually_atBot.mp h
    exact ⟨a, (ha a le_rfl).le⟩
  have hb : ∃ b : ℝ, y ≤ rexp b := by
    have h := (tendsto_atTop.mp rexp_tendsto_atTop) y
    obtain ⟨b, hb⟩ := eventually_atTop.mp h
    exact ⟨b, hb b le_rfl⟩
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have hab : a ≤ b := by
    by_contra hlt
    push_neg at hlt
    have := rexp_strictMono hlt
    linarith
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab rexp_continuous.continuousOn ⟨ha, hb⟩
  exact ⟨x, hx, fun x' hx' => rexp_strictMono.injective (hx'.trans hx.symm)⟩

/-- Exact natural logarithm on `(0, ∞)` (returning `0` on `(-∞, 0]`). -/
noncomputable def rlog (y : ℝ) : ℝ :=
  if h : 0 < y then Classical.choose (rexp_existsUnique h) else 0

lemma rexp_rlog {y : ℝ} (hy : 0 < y) : rexp (rlog y) = y := by
  unfold rlog
  rw [dif_pos hy]
  exact (Classical.choose_spec (rexp_existsUnique hy)).1

lemma rlog_rexp (x : ℝ) : rlog (rexp x) = x :=
  rexp_strictMono.injective (rexp_rlog (rexp_pos x))

lemma rlog_one : rlog 1 = 0 := by
  rw [← rexp_zero, rlog_rexp]

lemma rlog_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : rlog (x * y) = rlog x + rlog y := by
  apply rexp_strictMono.injective
  rw [rexp_rlog (mul_pos hx hy), rexp_add, rexp_rlog hx, rexp_rlog hy]

lemma rlog_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : rlog (x / y) = rlog x - rlog y := by
  apply rexp_strictMono.injective
  rw [rexp_rlog (div_pos hx hy), rexp_sub, rexp_rlog hx, rexp_rlog hy]

lemma rlog_strictMonoOn : StrictMonoOn rlog (Set.Ioi 0) := by
  intro x hx y hy hxy
  by_contra hle
  push_neg at hle
  have := rexp_strictMono.monotone hle
  rw [rexp_rlog hx, rexp_rlog hy] at this
  linarith

lemma rlog_le_sub_one {y : ℝ} (hy : 0 < y) : rlog y ≤ y - 1 := by
  have := one_add_le_rexp (rlog y)
  rw [rexp_rlog hy] at this
  linarith

lemma rlog_continuousAt {y : ℝ} (hy : 0 < y) : ContinuousAt rlog y := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let a := rexp (rlog y - ε)
  let b := rexp (rlog y + ε)
  have ha : a < y := by
    have := rexp_strictMono (by linarith : rlog y - ε < rlog y)
    rwa [rexp_rlog hy] at this
  have hb : y < b := by
    have := rexp_strictMono (by linarith : rlog y < rlog y + ε)
    rwa [rexp_rlog hy] at this
  refine ⟨min (y - a) (b - y), by positivity [sub_pos.mpr ha, sub_pos.mpr hb], fun z hz => ?_⟩
  rw [Real.dist_eq] at hz ⊢
  have hz1 : a < z := by
    have := abs_lt.mp (lt_of_lt_of_le hz (min_le_left _ _))
    linarith
  have hz2 : z < b := by
    have := abs_lt.mp (lt_of_lt_of_le hz (min_le_right _ _))
    linarith
  have hz_pos : 0 < z := lt_trans (rexp_pos _) hz1
  have hlt1 : rlog y - ε < rlog z := by
    rw [← rlog_rexp (rlog y - ε)]
    exact rlog_strictMonoOn (rexp_pos _) hz_pos hz1
  have hlt2 : rlog z < rlog y + ε := by
    rw [← rlog_rexp (rlog y + ε)]
    exact rlog_strictMonoOn hz_pos (rexp_pos _) hz2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma rlog_tendsto_atTop : Tendsto rlog atTop atTop := by
  rw [tendsto_atTop]
  intro M
  filter_upwards [eventually_ge_atTop (rexp M)] with x hx
  have hxpos : 0 < x := lt_of_lt_of_le (rexp_pos M) hx
  rw [← rlog_rexp M]
  exact rlog_strictMonoOn.monotoneOn (rexp_pos M) hxpos hx

lemma rlog_one_sub_bounds {u : ℝ} (hu1 : u < 1) :
    -u / (1 - u) ≤ rlog (1 - u) ∧ rlog (1 - u) ≤ -u := by
  have hpos : 0 < 1 - u := by linarith
  refine ⟨?_, by linarith [rlog_le_sub_one hpos]⟩
  have hinv : rlog ((1 - u)⁻¹) ≤ (1 - u)⁻¹ - 1 := rlog_le_sub_one (inv_pos.mpr hpos)
  have hneg : rlog ((1 - u)⁻¹) = -rlog (1 - u) := by
    have := rlog_div one_pos hpos
    simpa [rlog_one, one_div] using this
  rw [hneg] at hinv
  have heq : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [hpos.ne']; ring
  rw [neg_div]
  linarith

lemma rexp_pow_nat (x : ℝ) (n : ℕ) : (rexp x) ^ n = rexp ((n : ℝ) * x) := by
  induction n with
  | zero => simp [rexp_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← rexp_add]
    congr 1
    push_cast
    ring

/-- Standard EVT limit: if `n * u n → c`, then `(1 - u n)^n → exp(-c)`. -/
lemma tendsto_one_sub_pow {u : ℕ → ℝ} {c : ℝ}
    (hnu : Tendsto (fun n : ℕ => (n : ℝ) * u n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (1 - u n) ^ n) atTop (𝓝 (rexp (-c))) := by
  have hu_zero : Tendsto u atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hmul := hinv.mul hnu
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hlog : Tendsto (fun n : ℕ => (n : ℝ) * rlog (1 - u n)) atTop (𝓝 (-c)) := by
    have hlow : Tendsto (fun n : ℕ => -((n : ℝ) * u n) / (1 - u n)) atTop (𝓝 (-c)) := by
      have hnum : Tendsto (fun n : ℕ => -((n : ℝ) * u n)) atTop (𝓝 (-c)) := hnu.neg
      have hden : Tendsto (fun n : ℕ => 1 - u n) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hu_zero
      simpa using hnum.div hden one_ne_zero
    have hhigh : Tendsto (fun n : ℕ => -((n : ℝ) * u n)) atTop (𝓝 (-c)) := hnu.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [(tendsto_order.mp hu_zero).2 (1 / 2) (by norm_num)] with n hn
      have h1 := (rlog_one_sub_bounds (by linarith : u n < 1)).1
      have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
      calc -((n : ℝ) * u n) / (1 - u n)
          = (n : ℝ) * (-u n / (1 - u n)) := by ring
        _ ≤ (n : ℝ) * rlog (1 - u n) := hmul
    · filter_upwards [(tendsto_order.mp hu_zero).2 (1 / 2) (by norm_num)] with n hn
      have h2 := (rlog_one_sub_bounds (by linarith : u n < 1)).2
      have hmul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)
      linarith
  have hexp := (rexp_continuous.tendsto (-c)).comp hlog
  refine hexp.congr' ?_
  filter_upwards [(tendsto_order.mp hu_zero).2 (1 / 2) (by norm_num)] with n hn
  simp only [Function.comp_apply, ← rexp_pow_nat, rexp_rlog (by linarith : 0 < 1 - u n)]

/-- Subsequence EVT limit: if `m k → ∞` and `m k * u k → c`, then `(1 - u k)^(m k) → exp(-c)`. -/
lemma tendsto_one_sub_pow_subseq {m : ℕ → ℕ} {u : ℕ → ℝ} {c : ℝ}
    (hm : Tendsto m atTop atTop)
    (hnu : Tendsto (fun k : ℕ => (m k : ℝ) * u k) atTop (𝓝 c)) :
    Tendsto (fun k : ℕ => (1 - u k) ^ (m k)) atTop (𝓝 (rexp (-c))) := by
  have hm_real : Tendsto (fun k : ℕ => (m k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hu_zero : Tendsto u atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ => ((m k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hm_real
    have hmul := hinv.mul hnu
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [(tendsto_atTop.mp hm) 1] with k hk
    have hm0 : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm0]
  have hlog : Tendsto (fun k : ℕ => (m k : ℝ) * rlog (1 - u k)) atTop (𝓝 (-c)) := by
    have hlow : Tendsto (fun k : ℕ => -((m k : ℝ) * u k) / (1 - u k)) atTop (𝓝 (-c)) := by
      have hnum : Tendsto (fun k : ℕ => -((m k : ℝ) * u k)) atTop (𝓝 (-c)) := hnu.neg
      have hden : Tendsto (fun k : ℕ => 1 - u k) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hu_zero
      simpa using hnum.div hden one_ne_zero
    have hhigh : Tendsto (fun k : ℕ => -((m k : ℝ) * u k)) atTop (𝓝 (-c)) := hnu.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [(tendsto_order.mp hu_zero).2 (1 / 2) (by norm_num)] with k hk
      have h1 := (rlog_one_sub_bounds (by linarith : u k < 1)).1
      have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (m k))
      calc -((m k : ℝ) * u k) / (1 - u k)
          = (m k : ℝ) * (-u k / (1 - u k)) := by ring
        _ ≤ (m k : ℝ) * rlog (1 - u k) := hmul
    · filter_upwards [(tendsto_order.mp hu_zero).2 (1 / 2) (by norm_num)] with k hk
      have h2 := (rlog_one_sub_bounds (by linarith : u k < 1)).2
      have hmul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (m k))
      linarith
  have hexp := (rexp_continuous.tendsto (-c)).comp hlog
  refine hexp.congr' ?_
  filter_upwards [(tendsto_order.mp hu_zero).2 (1 / 2) (by norm_num)] with k hk
  simp only [Function.comp_apply, ← rexp_pow_nat, rexp_rlog (by linarith : 0 < 1 - u k)]

/-- Converse EVT limit: if `u n ∈ [0, 1]` and `(1 - u n)^n → exp(-c)`, then `n * u n → c`. -/
lemma tendsto_mul_of_one_sub_pow {u : ℕ → ℝ} {c : ℝ}
    (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1)
    (hpow : Tendsto (fun n : ℕ => (1 - u n) ^ n) atTop (𝓝 (rexp (-c)))) :
    Tendsto (fun n : ℕ => (n : ℝ) * u n) atTop (𝓝 c) := by
  have hev_pos : ∀ᶠ n : ℕ in atTop, 0 < (1 - u n) ^ n :=
    (tendsto_order.mp hpow).1 0 (rexp_pos (-c))
  have hev_lt1 : ∀ᶠ n : ℕ in atTop, u n < 1 := by
    filter_upwards [hev_pos, eventually_ge_atTop 1] with n hpos hn
    by_contra hge
    push_neg at hge
    have heq : u n = 1 := le_antisymm (hu n).2 hge
    rw [heq, sub_self, zero_pow (by omega : n ≠ 0)] at hpos
    exact lt_irrefl 0 hpos
  have hlog_tendsto : Tendsto (fun n : ℕ => (n : ℝ) * rlog (1 - u n)) atTop (𝓝 (-c)) := by
    have hcomp := (rlog_continuousAt (rexp_pos (-c))).tendsto.comp hpow
    rw [rlog_rexp] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [hev_lt1] with n hn
    have h1 : (1 - u n) ^ n = rexp ((n : ℝ) * rlog (1 - u n)) := by
      rw [← rexp_pow_nat, rexp_rlog (by linarith)]
    simp only [Function.comp_apply, h1, rlog_rexp]
  have hu_zero : Tendsto u atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹ * ((n : ℝ) * rlog (1 - u n))) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hlog_tendsto
    have hrlog0 : Tendsto (fun n : ℕ => rlog (1 - u n)) atTop (𝓝 0) := by
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    have h1u : Tendsto (fun n : ℕ => 1 - u n) atTop (𝓝 1) := by
      have := (rexp_continuous.tendsto 0).comp hrlog0
      rw [rexp_zero] at this
      refine this.congr' ?_
      filter_upwards [hev_lt1] with n hn
      exact rexp_rlog (by linarith)
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h1u
    simpa using this
  have hlow : Tendsto (fun n : ℕ => -(1 - u n) * ((n : ℝ) * rlog (1 - u n))) atTop (𝓝 c) := by
    have h1 : Tendsto (fun n : ℕ => -(1 - u n)) atTop (𝓝 (-1)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hu_zero).neg
    simpa using h1.mul hlog_tendsto
  have hhigh : Tendsto (fun n : ℕ => -((n : ℝ) * rlog (1 - u n))) atTop (𝓝 c) := by
    simpa using hlog_tendsto.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [hev_lt1] with n hn
    have h1 := (rlog_one_sub_bounds hn).1
    have hpos : 0 < 1 - u n := by linarith
    have hmul : -u n ≤ (1 - u n) * rlog (1 - u n) := by
      have := mul_le_mul_of_nonneg_left h1 hpos.le
      have heq : (1 - u n) * (-u n / (1 - u n)) = -u n := by field_simp [hpos.ne']
      linarith
    have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg n)
    linarith
  · filter_upwards [hev_lt1] with n hn
    have h2 := (rlog_one_sub_bounds hn).2
    have hmul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)
    linarith

end ExpLog

/-! ### Section 2: Exact 1D Riemann Integral & Standard Normal Distribution CDF -/

section RiemannAndNormal

/-- Uniform left-endpoint Riemann sum of `f` on `[a, b]` with `N` subintervals. -/
noncomputable def unifSum (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  ((b - a) / (N : ℝ)) * ∑ k ∈ Finset.range N, f (a + (k : ℝ) * (b - a) / (N : ℝ))

/-- Exact Riemann integral of `f` on `[a, b]` (for continuous `f` on `[a, b]`, `a ≤ b`). -/
noncomputable def riemannInt (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  limUnder atTop (unifSum f a b)

lemma unifSum_grid_mem {a b : ℝ} (hab : a ≤ b) {N k : ℕ} (hk : k < N) :
    a + (k : ℝ) * (b - a) / (N : ℝ) ∈ Set.Icc a b := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk.le
  constructor
  · have : 0 ≤ (k : ℝ) * (b - a) / (N : ℝ) := by positivity [sub_nonneg.mpr hab]
    linarith
  · have : (k : ℝ) * (b - a) / (N : ℝ) ≤ b - a := by
      rw [div_le_iff₀ hN]
      nlinarith [sub_nonneg.mpr hab]
    linarith

lemma unifSum_refinement_bound {f : ℝ → ℝ} {a b ε δ : ℝ} (hab : a ≤ b)
    (hunif : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |x - y| < δ → |f x - f y| ≤ ε)
    {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hmesh : (b - a) / (N : ℝ) < δ) :
    |unifSum f a b N - unifSum f a b (N * M)| ≤ (b - a) * ε := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hNMr : (0 : ℝ) < ((N * M : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hN hM
  have hsplit : ∑ j ∈ Finset.range (N * M),
      f (a + (j : ℝ) * (b - a) / ((N * M : ℕ) : ℝ)) =
      ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range M,
        f (a + ((k * M + m : ℕ) : ℝ) * (b - a) / ((N * M : ℕ) : ℝ)) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun j hj => (j / M, j % M)) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' : j < N * M := Finset.mem_range.mp hj
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])),
        Finset.mem_range.mpr (Nat.mod_lt j hM)⟩
    · intro j₁ _ j₂ _ h
      have h1 : j₁ / M = j₂ / M := congrArg Prod.fst h
      have h2 : j₁ % M = j₂ % M := congrArg Prod.snd h
      calc j₁ = M * (j₁ / M) + j₁ % M := (Nat.div_add_mod j₁ M).symm
        _ = M * (j₂ / M) + j₂ % M := by rw [h1, h2]
        _ = j₂ := Nat.div_add_mod j₂ M
    · intro p hp
      obtain ⟨hk, hm⟩ := Finset.mem_product.mp hp
      have hk' := Finset.mem_range.mp hk
      have hm' := Finset.mem_range.mp hm
      refine ⟨p.1 * M + p.2, Finset.mem_range.mpr ?_, ?_⟩
      · calc p.1 * M + p.2 < p.1 * M + M := by omega
          _ = (p.1 + 1) * M := by ring
          _ ≤ N * M := Nat.mul_le_mul_right M hk'
      · ext
        · dsimp only
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hm', zero_add]
        · dsimp only
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm']
    · intro j _
      dsimp only
      have hdiv : j / M * M + j % M = j := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod j M
      rw [hdiv]
  have h1 : unifSum f a b N = ((b - a) / ((N * M : ℕ) : ℝ)) *
      ∑ k ∈ Finset.range N, ∑ _m ∈ Finset.range M, f (a + (k : ℝ) * (b - a) / (N : ℝ)) := by
    unfold unifSum
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_mul]
    field_simp [hNr.ne', hMr.ne']
  have hdiff : unifSum f a b N - unifSum f a b (N * M) =
      ((b - a) / ((N * M : ℕ) : ℝ)) *
        ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range M,
          (f (a + (k : ℝ) * (b - a) / (N : ℝ)) -
            f (a + ((k * M + m : ℕ) : ℝ) * (b - a) / ((N * M : ℕ) : ℝ))) := by
    rw [h1, unifSum, hsplit, ← mul_sub]
    congr 1
    simp_rw [← Finset.sum_sub_distrib]
  rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hNMr.le)]
  have hsum_le : |∑ k ∈ Finset.range N, ∑ m ∈ Finset.range M,
      (f (a + (k : ℝ) * (b - a) / (N : ℝ)) -
        f (a + ((k * M + m : ℕ) : ℝ) * (b - a) / ((N * M : ℕ) : ℝ)))| ≤
      ((N * M : ℕ) : ℝ) * ε := by
    calc |∑ k ∈ Finset.range N, ∑ m ∈ Finset.range M, _|
        ≤ ∑ k ∈ Finset.range N, |∑ m ∈ Finset.range M, _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range M,
            |f (a + (k : ℝ) * (b - a) / (N : ℝ)) -
              f (a + ((k * M + m : ℕ) : ℝ) * (b - a) / ((N * M : ℕ) : ℝ))| := by
            refine Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range N, ∑ _m ∈ Finset.range M, ε := by
            refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun m hm => ?_
            have hk' := Finset.mem_range.mp hk
            have hm' := Finset.mem_range.mp hm
            have hkm : k * M + m < N * M := by
              calc k * M + m < k * M + M := by omega
                _ = (k + 1) * M := by ring
                _ ≤ N * M := Nat.mul_le_mul_right M hk'
            refine hunif _ (unifSum_grid_mem hab hk') _ (unifSum_grid_mem hab hkm) ?_
            have hgap : (a + (k : ℝ) * (b - a) / (N : ℝ)) -
                (a + ((k * M + m : ℕ) : ℝ) * (b - a) / ((N * M : ℕ) : ℝ)) =
                -((m : ℝ) / (M : ℝ)) * ((b - a) / (N : ℝ)) := by
              push_cast
              field_simp [hNr.ne', hMr.ne']
              ring
            rw [hgap, neg_mul, abs_neg, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg m) hMr.le),
              abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hNr.le)]
            have hm_lt : (m : ℝ) / (M : ℝ) ≤ 1 := by
              rw [div_le_one hMr]; exact_mod_cast hm'.le
            calc (m : ℝ) / (M : ℝ) * ((b - a) / (N : ℝ))
                ≤ 1 * ((b - a) / (N : ℝ)) :=
                  mul_le_mul_of_nonneg_right hm_lt (div_nonneg (sub_nonneg.mpr hab) hNr.le)
              _ = (b - a) / (N : ℝ) := one_mul _
              _ < δ := hmesh
      _ = ((N * M : ℕ) : ℝ) * ε := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]; ring
  calc (b - a) / ((N * M : ℕ) : ℝ) * |∑ k ∈ Finset.range N, ∑ m ∈ Finset.range M, _|
      ≤ (b - a) / ((N * M : ℕ) : ℝ) * (((N * M : ℕ) : ℝ) * ε) :=
        mul_le_mul_of_nonneg_left hsum_le (div_nonneg (sub_nonneg.mpr hab) hNMr.le)
    _ = (b - a) * ε := by field_simp [hNMr.ne']

lemma unifSum_tendsto {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    Tendsto (unifSum f a b) atTop (𝓝 (riemannInt f a b)) := by
  have huc : UniformContinuousOn f (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  have hcauchy : CauchySeq (unifSum f a b) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    by_cases hba : b = a
    · refine ⟨1, fun m _ n _ => ?_⟩
      simp [unifSum, hba, hε]
    · have hba_pos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab (Ne.symm hba))
      have hε' : 0 < ε / (4 * (b - a)) := by positivity
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (4 * (b - a))) hε'
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
      refine ⟨max N₀ 1, fun m hm n hn => ?_⟩
      have hm0 : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hm)
      have hn0 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn)
      have hm_mesh : (b - a) / (m : ℝ) < δ := by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr hm0)]
        have h1 : (b - a) / δ < (m : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hm)
        linarith [(div_lt_iff₀ hδ).mp h1]
      have hn_mesh : (b - a) / (n : ℝ) < δ := by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr hn0)]
        have h1 : (b - a) / δ < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hn)
        linarith [(div_lt_iff₀ hδ).mp h1]
      have hunif : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
          |x - y| < δ → |f x - f y| ≤ ε / (4 * (b - a)) := fun x hx y hy hxy =>
        le_of_lt (by simpa [Real.dist_eq] using hδ_uc x hx y hy (by simpa [Real.dist_eq] using hxy))
      have hb1 := unifSum_refinement_bound hab hunif hm0 hn0 hm_mesh
      have hb2 := unifSum_refinement_bound hab hunif hn0 hm0 hn_mesh
      rw [Nat.mul_comm n m] at hb2
      rw [Real.dist_eq]
      calc |unifSum f a b m - unifSum f a b n|
          = |(unifSum f a b m - unifSum f a b (m * n)) -
              (unifSum f a b n - unifSum f a b (m * n))| := by ring_nf
        _ ≤ |unifSum f a b m - unifSum f a b (m * n)| +
              |unifSum f a b n - unifSum f a b (m * n)| := abs_sub _ _
        _ ≤ (b - a) * (ε / (4 * (b - a))) + (b - a) * (ε / (4 * (b - a))) := add_le_add hb1 hb2
        _ = ε / 2 := by field_simp [hba_pos.ne']; ring
        _ < ε := by linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have heq : riemannInt f a b = L := hL.limUnder_eq
  rwa [heq]

lemma riemannInt_self (f : ℝ → ℝ) (a : ℝ) : riemannInt f a a = 0 := by
  have h : unifSum f a a = fun _ => 0 := by ext N; simp [unifSum]
  unfold riemannInt
  rw [h]
  exact tendsto_const_nhds.limUnder_eq

lemma riemannInt_const (c a b : ℝ) : riemannInt (fun _ => c) a b = c * (b - a) := by
  have ht : Tendsto (unifSum (fun _ => c) a b) atTop (𝓝 (c * (b - a))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [unifSum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hN0]
  exact ht.limUnder_eq

lemma riemannInt_congr {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfg : ∀ x ∈ Set.Icc a b, f x = g x) :
    riemannInt f a b = riemannInt g a b := by
  unfold riemannInt
  congr 1
  ext N
  unfold unifSum
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  exact hfg _ (unifSum_grid_mem hab (Finset.mem_range.mp hk))

lemma riemannInt_mono {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hle : ∀ x ∈ Set.Icc a b, f x ≤ g x) :
    riemannInt f a b ≤ riemannInt g a b := by
  refine le_of_tendsto_of_tendsto (unifSum_tendsto hab hf) (unifSum_tendsto hab hg) ?_
  refine Eventually.of_forall fun N => ?_
  unfold unifSum
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N))
  refine Finset.sum_le_sum fun k hk => ?_
  exact hle _ (unifSum_grid_mem hab (Finset.mem_range.mp hk))

lemma riemannInt_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (h0 : ∀ x ∈ Set.Icc a b, 0 ≤ f x) :
    0 ≤ riemannInt f a b := by
  have := riemannInt_mono hab continuousOn_const hf h0
  simpa [riemannInt_const] using this

lemma riemannInt_add {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    riemannInt (fun x => f x + g x) a b = riemannInt f a b + riemannInt g a b := by
  have ht : Tendsto (unifSum (fun x => f x + g x) a b) atTop
      (𝓝 (riemannInt f a b + riemannInt g a b)) := by
    have hsum := (unifSum_tendsto hab hf).add (unifSum_tendsto hab hg)
    refine hsum.congr fun N => ?_
    simp [unifSum, Finset.sum_add_distrib, mul_add]
  exact ht.limUnder_eq

lemma riemannInt_const_mul {f : ℝ → ℝ} (c : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    riemannInt (fun x => c * f x) a b = c * riemannInt f a b := by
  have ht : Tendsto (unifSum (fun x => c * f x) a b) atTop (𝓝 (c * riemannInt f a b)) := by
    have hmul := (unifSum_tendsto hab hf).const_mul c
    refine hmul.congr fun N => ?_
    simp [unifSum, Finset.mul_sum]; ring
  exact ht.limUnder_eq

lemma riemannInt_sub {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    riemannInt (fun x => f x - g x) a b = riemannInt f a b - riemannInt g a b := by
  have h1 : (fun x => f x - g x) = (fun x => f x + (-1) * g x) := by ext x; ring
  rw [h1, riemannInt_add hab hf (continuousOn_const.mul hg), riemannInt_const_mul (-1) hab hg]
  ring

lemma riemannInt_abs_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    |riemannInt f a b| ≤ riemannInt (fun x => |f x|) a b := by
  have habs : ContinuousOn (fun x => |f x|) (Set.Icc a b) := continuous_abs.comp_continuousOn hf
  rw [abs_le]
  constructor
  · have := riemannInt_mono (f := fun x => (-1 : ℝ) * |f x|) hab (continuousOn_const.mul habs) hf
      (fun x _ => by have := neg_abs_le (f x); linarith)
    rw [riemannInt_const_mul (-1) hab habs] at this
    linarith
  · exact riemannInt_mono hab hf habs (fun x _ => le_abs_self (f x))

lemma riemannInt_translate (f : ℝ → ℝ) (a b t : ℝ) :
    riemannInt (fun x => f (x - t)) (a + t) (b + t) = riemannInt f a b := by
  unfold riemannInt
  congr 1
  ext N
  unfold unifSum
  have hba : (b + t) - (a + t) = b - a := by ring
  rw [hba]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring_nf

lemma riemannInt_scale (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    riemannInt (fun x => f (x / c)) (c * a) (c * b) = c * riemannInt f a b := by
  have ht : Tendsto (unifSum (fun x => f (x / c)) (c * a) (c * b)) atTop
      (𝓝 (c * riemannInt f a b)) := by
    have hmul := (unifSum_tendsto hab hf).const_mul c
    refine hmul.congr fun N => ?_
    unfold unifSum
    have h1 : (c * b - c * a) / (N : ℝ) = c * ((b - a) / (N : ℝ)) := by ring
    rw [h1, mul_assoc]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    field_simp [hc.ne']
  exact ht.limUnder_eq

lemma riemannInt_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    riemannInt (fun x => f (-x)) (-b) (-a) = riemannInt f a b := by
  have ht : Tendsto (unifSum (fun x => f (-x)) (-b) (-a)) atTop (𝓝 (riemannInt f a b)) := by
    have hba : -a - -b = b - a := by ring
    -- Compare unifSum of f(-·) on [-b,-a] with unifSum of f on [a,b] via index reversal.
    have hdiff_tendsto : Tendsto (fun N : ℕ =>
        unifSum (fun x => f (-x)) (-b) (-a) N - unifSum f a b N) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ => ((b - a) / (N : ℝ)) * (f b - f a)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        simpa [div_eq_mul_inv] using (hinv.const_mul (b - a)).mul_const (f b - f a)
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      unfold unifSum
      rw [hba, ← mul_sub]
      congr 1
      -- Reindex left sum by j = N - 1 - k: points are b - k*(b-a)/N = a + (N-k)*(b-a)/N
      have hrev : ∑ k ∈ Finset.range N, f (-(-b + (k : ℝ) * (b - a) / (N : ℝ))) =
          ∑ k ∈ Finset.range N, f (a + ((k + 1 : ℕ) : ℝ) * (b - a) / (N : ℝ)) := by
        refine Finset.sum_bij (fun k _ => N - 1 - k) ?_ ?_ ?_ ?_
        · intro k hk
          dsimp only
          have := Finset.mem_range.mp hk
          exact Finset.mem_range.mpr (by omega)
        · intro k₁ hk₁ k₂ hk₂ h
          dsimp only at h
          have := Finset.mem_range.mp hk₁
          have := Finset.mem_range.mp hk₂
          omega
        · intro j hj
          have hj' := Finset.mem_range.mp hj
          refine ⟨N - 1 - j, Finset.mem_range.mpr (by omega), ?_⟩
          dsimp only
          omega
        · intro k hk
          dsimp only
          have hk' := Finset.mem_range.mp hk
          have hcast : ((N - 1 - k + 1 : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := by
            have : N - 1 - k + 1 = N - k := by omega
            rw [this, Nat.cast_sub hk'.le]
          congr 1
          rw [hcast]
          field_simp [hNr.ne']
          ring
      rw [hrev]
      -- Telescope ∑_{k=0}^{N-1} (g(k+1) - g(k)) = g(N) - g(0)
      rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => f (a + (k : ℝ) * (b - a) / (N : ℝ)))]
      have htop : a + (N : ℝ) * (b - a) / (N : ℝ) = b := by field_simp [hNr.ne']; ring
      have hbot : a + ((0 : ℕ) : ℝ) * (b - a) / (N : ℝ) = a := by simp
      rw [htop, hbot]
    have := (unifSum_tendsto hab hf).add hdiff_tendsto
    simpa using this
  exact ht.limUnder_eq

lemma riemannInt_split {f : ℝ → ℝ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    riemannInt f a c + riemannInt f c b = riemannInt f a b := by
  by_cases h1 : a = c
  · subst h1; simp [riemannInt_self]
  by_cases h2 : c = b
  · subst h2; simp [riemannInt_self]
  have hac_lt : a < c := lt_of_le_of_ne hac h1
  have hcb_lt : c < b := lt_of_le_of_ne hcb h2
  have hab : a ≤ b := le_trans hac hcb
  have hba_pos : 0 < b - a := by linarith
  have hca_pos : 0 < c - a := by linarith
  have hbc_pos : 0 < b - c := by linarith
  have hf1 : ContinuousOn f (Set.Icc a c) := hf.mono (Set.Icc_subset_Icc_right hcb)
  have hf2 : ContinuousOn f (Set.Icc c b) := hf.mono (Set.Icc_subset_Icc_left hac)
  have huc : UniformContinuousOn f (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc a b, |f x| ≤ M := by
    have hcomp : IsCompact ((fun x => |f x|) '' Set.Icc a b) :=
      isCompact_Icc.image_of_continuousOn (continuous_abs.comp_continuousOn hf)
    obtain ⟨y, hy⟩ := hcomp.bddAbove
    refine ⟨max y 0, le_max_right _ _, fun x hx => le_trans (hy ⟨x, hx, rfl⟩) (le_max_left _ _)⟩
  -- For each N ≥ 1, let K(N) = ⌊N * (c - a) / (b - a)⌋.
  let K : ℕ → ℕ := fun N => Nat.floor ((N : ℝ) * (c - a) / (b - a))
  have hK_tendsto : Tendsto K atTop atTop := by
    rw [tendsto_atTop]
    intro m
    rw [eventually_atTop]
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((m : ℝ) * (b - a) / (c - a))
    refine ⟨N₀, fun N hN => ?_⟩
    apply Nat.le_floor
    have hN' : (m : ℝ) * (b - a) / (c - a) < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hN)
    rw [le_div_iff₀ hba_pos]
    have := (div_lt_iff₀ hca_pos).mp hN'
    linarith
  have hNK_tendsto : Tendsto (fun N => N - K N) atTop atTop := by
    rw [tendsto_atTop]
    intro m
    rw [eventually_atTop]
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((m : ℝ) + 1) * (b - a) / (b - c))
    refine ⟨N₀, fun N hN => ?_⟩
    have hK_le : (K N : ℝ) ≤ (N : ℝ) * (c - a) / (b - a) :=
      Nat.floor_le (by positivity)
    have hN' : ((m : ℝ) + 1) * (b - a) / (b - c) < (N : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast hN)
    have h1 : ((m : ℝ) + 1) * (b - a) < (N : ℝ) * (b - c) := (div_lt_iff₀ hbc_pos).mp hN'
    have h2 : (m : ℝ) < (N : ℝ) - (K N : ℝ) := by
      have : (N : ℝ) * (b - c) / (b - a) = (N : ℝ) - (N : ℝ) * (c - a) / (b - a) := by
        field_simp [hba_pos.ne']; ring
      have h3 : (m : ℝ) + 1 < (N : ℝ) * (b - c) / (b - a) := (lt_div_iff₀ hba_pos).mpr h1
      linarith
    have hKN_le : K N ≤ N := by
      have : (K N : ℝ) ≤ (N : ℝ) := by
        calc (K N : ℝ) ≤ (N : ℝ) * (c - a) / (b - a) := hK_le
          _ ≤ (N : ℝ) * (b - a) / (b - a) := by gcongr
          _ = (N : ℝ) := by field_simp [hba_pos.ne']
      exact_mod_cast this
    have hcast : ((N - K N : ℕ) : ℝ) = (N : ℝ) - (K N : ℝ) := Nat.cast_sub hKN_le
    exact_mod_cast (show (m : ℝ) ≤ ((N - K N : ℕ) : ℝ) by linarith)
  -- Show unifSum f a b N - (unifSum f a c (K N) + unifSum f c b (N - K N)) → 0.
  have hdiff_zero : Tendsto (fun N : ℕ =>
      unifSum f a b N - (unifSum f a c (K N) + unifSum f c b (N - K N))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let ε' : ℝ := ε / (4 * (b - a) + 4 * M + 4)
    have hε' : 0 < ε' := by positivity [hM.1]
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε' hε'
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_atTop.mp hK_tendsto) 1)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_atTop.mp hNK_tendsto) 1)
    obtain ⟨N₃, hN₃⟩ := exists_nat_gt ((b - a) / min δ ε')
    refine ⟨max (max N₁ N₂) (max N₃ 1), fun N hN => ?_⟩
    have hKpos : 1 ≤ K N := hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
    have hNKpos : 1 ≤ N - K N := hN₂ N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
    have hN_gt : (b - a) / min δ ε' < (N : ℝ) :=
      lt_of_lt_of_le hN₃ (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hK_lt_N : K N < N := by omega
    have hmesh_min : (b - a) / (N : ℝ) < min δ ε' := by
      rw [div_lt_iff₀ hNpos]
      linarith [(div_lt_iff₀ (lt_min hδ hε')).mp hN_gt]
    have hmesh_δ : (b - a) / (N : ℝ) < δ := lt_of_lt_of_le hmesh_min (min_le_left _ _)
    have hmesh_ε : (b - a) / (N : ℝ) < ε' := lt_of_lt_of_le hmesh_min (min_le_right _ _)
    let cN : ℝ := a + (K N : ℝ) * (b - a) / (N : ℝ)
    have hcN_le : cN ≤ c := by
      have hfl : (K N : ℝ) ≤ (N : ℝ) * (c - a) / (b - a) := Nat.floor_le (by positivity)
      have : (K N : ℝ) * (b - a) / (N : ℝ) ≤ c - a := by
        rw [div_le_iff₀ hNpos]
        have := (le_div_iff₀ hba_pos).mp hfl
        linarith
      linarith
    have hc_sub_cN : c - cN ≤ (b - a) / (N : ℝ) := by
      have hfl : (N : ℝ) * (c - a) / (b - a) < (K N : ℝ) + 1 := Nat.lt_floor_add_one _
      have : (N : ℝ) * (c - a) < ((K N : ℝ) + 1) * (b - a) := (div_lt_iff₀ hba_pos).mp hfl
      have : c - a - (K N : ℝ) * (b - a) / (N : ℝ) < (b - a) / (N : ℝ) := by
        have hmul : (N : ℝ) * (c - a - (K N : ℝ) * (b - a) / (N : ℝ)) < b - a := by
          have heq : (N : ℝ) * ((K N : ℝ) * (b - a) / (N : ℝ)) = (K N : ℝ) * (b - a) := by
            field_simp [hNpos.ne']
          linarith
        exact (lt_div_iff₀ hNpos).mpr (by linarith)
      linarith
    have hcN_gap : |cN - c| < δ := by
      rw [abs_of_nonpos (by linarith : cN - c ≤ 0)]
      linarith
    have hcN_gap_ε : |cN - c| < ε / (4 * (b - a) + 4 * M + 4) := by
      rw [abs_of_nonpos (by linarith : cN - c ≤ 0)]
      linarith
    -- Split unifSum f a b N into first K N terms (= unifSum f a cN (K N)) and remaining N - K N terms (= unifSum f cN b (N - K N)).
    have hsplit_N : unifSum f a b N =
        unifSum f a cN (K N) + unifSum f cN b (N - K N) := by
      have hKr : (0 : ℝ) < (K N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hNKr : (0 : ℝ) < ((N - K N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcast : ((N - K N : ℕ) : ℝ) = (N : ℝ) - (K N : ℝ) := Nat.cast_sub hK_lt_N.le
      have hsub_ne : (N : ℝ) - (K N : ℝ) ≠ 0 := by linarith [hNKr, hcast]
      have hcN_a : (cN - a) / (K N : ℝ) = (b - a) / (N : ℝ) := by
        simp only [cN]; field_simp [hKr.ne', hNpos.ne']; ring
      have hb_cN : (b - cN) / ((N - K N : ℕ) : ℝ) = (b - a) / (N : ℝ) := by
        simp only [cN, hcast]; field_simp [hsub_ne, hNpos.ne']; ring
      unfold unifSum
      rw [hcN_a, hb_cN, ← mul_add]
      congr 1
      have hrange : Finset.range N = Finset.range (K N + (N - K N)) := by
        congr 1; omega
      rw [hrange, Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        congr 1; simp only [cN]; field_simp [hKr.ne', hNpos.ne']; ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; push_cast; simp only [cN, hcast]; field_simp [hsub_ne, hNpos.ne']; ring
    -- Bound |unifSum f a cN (K N) - unifSum f a c (K N)|
    have hpart1 : |unifSum f a cN (K N) - unifSum f a c (K N)| ≤
        M * |cN - c| + (c - a) * (ε / (4 * (b - a) + 4 * M + 4)) := by
      have hKr : (0 : ℝ) < (K N : ℝ) := Nat.cast_pos.mpr (by omega)
      have ha_cN : a ≤ cN := by simp only [cN]; linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg (K N)) hba_pos.le) hNpos.le]
      have hdecomp : unifSum f a cN (K N) - unifSum f a c (K N) =
          ((cN - c) / (K N : ℝ)) * ∑ k ∈ Finset.range (K N), f (a + (k : ℝ) * (cN - a) / (K N : ℝ)) +
          ((c - a) / (K N : ℝ)) * ∑ k ∈ Finset.range (K N),
            (f (a + (k : ℝ) * (cN - a) / (K N : ℝ)) - f (a + (k : ℝ) * (c - a) / (K N : ℝ))) := by
        unfold unifSum
        rw [Finset.sum_sub_distrib]
        ring
      rw [hdecomp]
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · rw [abs_mul, abs_div, abs_of_pos hKr]
        have hs : |∑ k ∈ Finset.range (K N), f (a + (k : ℝ) * (cN - a) / (K N : ℝ))| ≤ (K N : ℝ) * M := by
          calc |∑ k ∈ Finset.range (K N), _|
              ≤ ∑ k ∈ Finset.range (K N), |f (a + (k : ℝ) * (cN - a) / (K N : ℝ))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k ∈ Finset.range (K N), M := by
                refine Finset.sum_le_sum fun k hk => hM.2 _ ?_
                exact Set.Icc_subset_Icc_right (le_trans hcN_le hcb) (unifSum_grid_mem ha_cN (Finset.mem_range.mp hk))
            _ = (K N : ℝ) * M := by simp
        calc |cN - c| / (K N : ℝ) * |∑ k ∈ Finset.range (K N), _|
            ≤ |cN - c| / (K N : ℝ) * ((K N : ℝ) * M) :=
              mul_le_mul_of_nonneg_left hs (div_nonneg (abs_nonneg _) hKr.le)
          _ = M * |cN - c| := by field_simp [hKr.ne']
      · rw [abs_mul, abs_of_pos (div_pos hca_pos hKr)]
        have hs : |∑ k ∈ Finset.range (K N),
            (f (a + (k : ℝ) * (cN - a) / (K N : ℝ)) - f (a + (k : ℝ) * (c - a) / (K N : ℝ)))| ≤
            (K N : ℝ) * (ε / (4 * (b - a) + 4 * M + 4)) := by
          calc |∑ k ∈ Finset.range (K N), _|
              ≤ ∑ k ∈ Finset.range (K N), |f (a + (k : ℝ) * (cN - a) / (K N : ℝ)) -
                  f (a + (k : ℝ) * (c - a) / (K N : ℝ))| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k ∈ Finset.range (K N), (ε / (4 * (b - a) + 4 * M + 4)) := by
                refine Finset.sum_le_sum fun k hk => le_of_lt ?_
                have hk' := Finset.mem_range.mp hk
                have hm1 := Set.Icc_subset_Icc_right (le_trans hcN_le hcb) (unifSum_grid_mem ha_cN hk')
                have hm2 := Set.Icc_subset_Icc_right hcb (unifSum_grid_mem hac hk')
                have hd : |(a + (k : ℝ) * (cN - a) / (K N : ℝ)) - (a + (k : ℝ) * (c - a) / (K N : ℝ))| < δ := by
                  have hsub : (a + (k : ℝ) * (cN - a) / (K N : ℝ)) - (a + (k : ℝ) * (c - a) / (K N : ℝ)) =
                      ((k : ℝ) / (K N : ℝ)) * (cN - c) := by ring
                  rw [hsub, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg k) hKr.le)]
                  have hk_le : (k : ℝ) / (K N : ℝ) ≤ 1 := by rw [div_le_one hKr]; exact_mod_cast hk'.le
                  calc (k : ℝ) / (K N : ℝ) * |cN - c| ≤ 1 * |cN - c| := mul_le_mul_of_nonneg_right hk_le (abs_nonneg _)
                    _ = |cN - c| := one_mul _
                    _ < δ := hcN_gap
                simpa [Real.dist_eq] using hδ_uc _ hm1 _ hm2 (by simpa [Real.dist_eq] using hd)
            _ = (K N : ℝ) * (ε / (4 * (b - a) + 4 * M + 4)) := by simp
        calc (c - a) / (K N : ℝ) * |∑ k ∈ Finset.range (K N), _|
            ≤ (c - a) / (K N : ℝ) * ((K N : ℝ) * (ε / (4 * (b - a) + 4 * M + 4))) :=
              mul_le_mul_of_nonneg_left hs (div_nonneg hca_pos.le hKr.le)
          _ = (c - a) * (ε / (4 * (b - a) + 4 * M + 4)) := by field_simp [hKr.ne']
    -- Bound |unifSum f cN b (N - K N) - unifSum f c b (N - K N)|
    have hpart2 : |unifSum f cN b (N - K N) - unifSum f c b (N - K N)| ≤
        M * |cN - c| + (b - c) * (ε / (4 * (b - a) + 4 * M + 4)) := by
      have hNKr : (0 : ℝ) < ((N - K N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcN_b : cN ≤ b := le_trans hcN_le hcb
      have ha_cN : a ≤ cN := by simp only [cN]; linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg (K N)) hba_pos.le) hNpos.le]
      have hdecomp : unifSum f cN b (N - K N) - unifSum f c b (N - K N) =
          ((c - cN) / ((N - K N : ℕ) : ℝ)) * ∑ k ∈ Finset.range (N - K N),
            f (cN + (k : ℝ) * (b - cN) / ((N - K N : ℕ) : ℝ)) +
          ((b - c) / ((N - K N : ℕ) : ℝ)) * ∑ k ∈ Finset.range (N - K N),
            (f (cN + (k : ℝ) * (b - cN) / ((N - K N : ℕ) : ℝ)) -
              f (c + (k : ℝ) * (b - c) / ((N - K N : ℕ) : ℝ))) := by
        unfold unifSum
        rw [Finset.sum_sub_distrib]
        ring
      rw [hdecomp]
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · rw [abs_mul, abs_div, abs_of_pos hNKr, abs_sub_comm]
        have hs : |∑ k ∈ Finset.range (N - K N), f (cN + (k : ℝ) * (b - cN) / ((N - K N : ℕ) : ℝ))| ≤
            ((N - K N : ℕ) : ℝ) * M := by
          calc |∑ k ∈ Finset.range (N - K N), _|
              ≤ ∑ k ∈ Finset.range (N - K N), |f (cN + (k : ℝ) * (b - cN) / ((N - K N : ℕ) : ℝ))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k ∈ Finset.range (N - K N), M := by
                refine Finset.sum_le_sum fun k hk => hM.2 _ ?_
                exact Set.Icc_subset_Icc_left ha_cN (unifSum_grid_mem hcN_b (Finset.mem_range.mp hk))
            _ = ((N - K N : ℕ) : ℝ) * M := by simp
        calc |cN - c| / ((N - K N : ℕ) : ℝ) * |∑ k ∈ Finset.range (N - K N), _|
            ≤ |cN - c| / ((N - K N : ℕ) : ℝ) * (((N - K N : ℕ) : ℝ) * M) :=
              mul_le_mul_of_nonneg_left hs (div_nonneg (abs_nonneg _) hNKr.le)
          _ = M * |cN - c| := by field_simp [hNKr.ne']
      · rw [abs_mul, abs_of_pos (div_pos hbc_pos hNKr)]
        have hs : |∑ k ∈ Finset.range (N - K N),
            (f (cN + (k : ℝ) * (b - cN) / ((N - K N : ℕ) : ℝ)) -
              f (c + (k : ℝ) * (b - c) / ((N - K N : ℕ) : ℝ)))| ≤
            ((N - K N : ℕ) : ℝ) * (ε / (4 * (b - a) + 4 * M + 4)) := by
          calc |∑ k ∈ Finset.range (N - K N), _|
              ≤ ∑ k ∈ Finset.range (N - K N), |f (cN + (k : ℝ) * (b - cN) / ((N - K N : ℕ) : ℝ)) -
                  f (c + (k : ℝ) * (b - c) / ((N - K N : ℕ) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k ∈ Finset.range (N - K N), (ε / (4 * (b - a) + 4 * M + 4)) := by
                refine Finset.sum_le_sum fun k hk => le_of_lt ?_
                have hk' := Finset.mem_range.mp hk
                have hm1 := Set.Icc_subset_Icc_left ha_cN (unifSum_grid_mem hcN_b hk')
                have hm2 := Set.Icc_subset_Icc_left hac (unifSum_grid_mem hcb hk')
                have hd : |(cN + (k : ℝ) * (b - cN) / ((N - K N : ℕ) : ℝ)) -
                    (c + (k : ℝ) * (b - c) / ((N - K N : ℕ) : ℝ))| < δ := by
                  have hsub : (cN + (k : ℝ) * (b - cN) / ((N - K N : ℕ) : ℝ)) -
                      (c + (k : ℝ) * (b - c) / ((N - K N : ℕ) : ℝ)) =
                      (1 - (k : ℝ) / ((N - K N : ℕ) : ℝ)) * (cN - c) := by ring
                  have hnonneg : 0 ≤ 1 - (k : ℝ) / ((N - K N : ℕ) : ℝ) := by
                    have : (k : ℝ) / ((N - K N : ℕ) : ℝ) ≤ 1 := by
                      rw [div_le_one hNKr]; exact_mod_cast hk'.le
                    linarith
                  have hle1 : 1 - (k : ℝ) / ((N - K N : ℕ) : ℝ) ≤ 1 := by
                    have : 0 ≤ (k : ℝ) / ((N - K N : ℕ) : ℝ) := by positivity
                    linarith
                  rw [hsub, abs_mul, abs_of_nonneg hnonneg]
                  calc (1 - (k : ℝ) / ((N - K N : ℕ) : ℝ)) * |cN - c|
                      ≤ 1 * |cN - c| := mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
                    _ = |cN - c| := one_mul _
                    _ < δ := hcN_gap
                simpa [Real.dist_eq] using hδ_uc _ hm1 _ hm2 (by simpa [Real.dist_eq] using hd)
            _ = ((N - K N : ℕ) : ℝ) * (ε / (4 * (b - a) + 4 * M + 4)) := by simp
        calc (b - c) / ((N - K N : ℕ) : ℝ) * |∑ k ∈ Finset.range (N - K N), _|
            ≤ (b - c) / ((N - K N : ℕ) : ℝ) * (((N - K N : ℕ) : ℝ) * (ε / (4 * (b - a) + 4 * M + 4))) :=
              mul_le_mul_of_nonneg_left hs (div_nonneg hbc_pos.le hNKr.le)
          _ = (b - c) * (ε / (4 * (b - a) + 4 * M + 4)) := by field_simp [hNKr.ne']
    rw [Real.dist_eq, sub_zero, hsplit_N]
    have htri : |(unifSum f a cN (K N) + unifSum f cN b (N - K N)) -
        (unifSum f a c (K N) + unifSum f c b (N - K N))| ≤
        |unifSum f a cN (K N) - unifSum f a c (K N)| +
        |unifSum f cN b (N - K N) - unifSum f c b (N - K N)| := by
      have : (unifSum f a cN (K N) + unifSum f cN b (N - K N)) -
          (unifSum f a c (K N) + unifSum f c b (N - K N)) =
          (unifSum f a cN (K N) - unifSum f a c (K N)) +
          (unifSum f cN b (N - K N) - unifSum f c b (N - K N)) := by ring
      rw [this]; exact abs_add_le _ _
    have hdenom : 0 < 4 * (b - a) + 4 * M + 4 := by linarith [hM.1]
    calc |(unifSum f a cN (K N) + unifSum f cN b (N - K N)) -
          (unifSum f a c (K N) + unifSum f c b (N - K N))|
        ≤ (M * |cN - c| + (c - a) * (ε / (4 * (b - a) + 4 * M + 4))) +
          (M * |cN - c| + (b - c) * (ε / (4 * (b - a) + 4 * M + 4))) :=
          le_trans htri (add_le_add hpart1 hpart2)
      _ = 2 * M * |cN - c| + (b - a) * (ε / (4 * (b - a) + 4 * M + 4)) := by ring
      _ ≤ 2 * M * (ε / (4 * (b - a) + 4 * M + 4)) + (b - a) * (ε / (4 * (b - a) + 4 * M + 4)) := by
          have h2M : 0 ≤ 2 * M := by linarith [hM.1]
          gcongr
      _ = (2 * M + (b - a)) * (ε / (4 * (b - a) + 4 * M + 4)) := by ring
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ hdenom]
          nlinarith [hM.1]
  have ht1 : Tendsto (fun N => unifSum f a c (K N)) atTop (𝓝 (riemannInt f a c)) :=
    (unifSum_tendsto hac hf1).comp hK_tendsto
  have ht2 : Tendsto (fun N => unifSum f c b (N - K N)) atTop (𝓝 (riemannInt f c b)) :=
    (unifSum_tendsto hcb hf2).comp hNK_tendsto
  have ht_all := unifSum_tendsto hab hf
  have hsub := ht_all.sub (ht1.add ht2)
  have heq0 : riemannInt f a b - (riemannInt f a c + riemannInt f c b) = 0 :=
    tendsto_nhds_unique hsub hdiff_zero
  linarith

/-- Continuity of a parameter-dependent Riemann integral `x ↦ riemannInt (fun y => F (x, y)) c d`. -/
lemma continuousOn_riemannInt_param {F : ℝ × ℝ → ℝ} {a b c d : ℝ} (hcd : c ≤ d)
    (hF : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d)) :
    ContinuousOn (fun x => riemannInt (fun y => F (x, y)) c d) (Set.Icc a b) := by
  have huc : UniformContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  by_cases hdc : d = c
  · refine ⟨1, one_pos, fun x' _ _ => ?_⟩
    simp [hdc, riemannInt_self, hε]
  · have hdc_pos : 0 < d - c := sub_pos.mpr (lt_of_le_of_ne hcd (Ne.symm hdc))
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (d - c))) (by positivity)
    refine ⟨δ, hδ, fun x' hx' hxx' => ?_⟩
    have hfx : ContinuousOn (fun y => F (x, y)) (Set.Icc c d) :=
      hF.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx, hy⟩)
    have hfx' : ContinuousOn (fun y => F (x', y)) (Set.Icc c d) :=
      hF.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx', hy⟩)
    rw [Real.dist_eq, ← riemannInt_sub hcd hfx' hfx]
    calc |riemannInt (fun y => F (x', y) - F (x, y)) c d|
        ≤ riemannInt (fun y => |F (x', y) - F (x, y)|) c d := riemannInt_abs_le hcd (hfx'.sub hfx)
      _ ≤ riemannInt (fun _ => ε / (2 * (d - c))) c d := by
          refine riemannInt_mono hcd (continuous_abs.comp_continuousOn (hfx'.sub hfx))
            continuousOn_const fun y hy => le_of_lt ?_
          have hdist : dist (x', y) (x, y) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
            exact hxx'
          simpa [Real.dist_eq] using hδ_uc (x', y) ⟨hx', hy⟩ (x, y) ⟨hx, hy⟩ hdist
      _ = (ε / (2 * (d - c))) * (d - c) := riemannInt_const _ c d
      _ = ε / 2 := by field_simp [hdc_pos.ne']
      _ < ε := by linarith

/-- 2D Fubini theorem for continuous functions on compact rectangles `[a, b] × [c, d]`. -/
lemma riemannInt_fubini {F : ℝ × ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d)) :
    riemannInt (fun x => riemannInt (fun y => F (x, y)) c d) a b =
      riemannInt (fun y => riemannInt (fun x => F (x, y)) a b) c d := by
  have huc : UniformContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  -- Double uniform sum S₂(N) = ((b-a)/N)((d-c)/N) ∑_i ∑_j F(x_i, y_j).
  let S₂ : ℕ → ℝ := fun N =>
    unifSum (fun x => unifSum (fun y => F (x, y)) c d N) a b N
  have hS₂_symm : ∀ N, S₂ N = unifSum (fun y => unifSum (fun x => F (x, y)) a b N) c d N := by
    intro N
    simp only [S₂, unifSum, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    ring
  -- Show S₂(N) → LHS (by uniform approximation of inner unifSum to inner riemannInt).
  have hLHS : Tendsto S₂ atTop
      (𝓝 (riemannInt (fun x => riemannInt (fun y => F (x, y)) c d) a b)) := by
    have hcont := continuousOn_riemannInt_param hcd hF
    have hmain := unifSum_tendsto hab hcont
    have hdiff : Tendsto (fun N =>
        S₂ N - unifSum (fun x => riemannInt (fun y => F (x, y)) c d) a b N) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      by_cases hzero : b = a ∨ d = c
      · refine ⟨1, fun N _ => ?_⟩
        rcases hzero with hba | hdc
        · simp [S₂, unifSum, hba, hε]
        · simp [S₂, unifSum, hdc, riemannInt_self, hε]
      · push_neg at hzero
        have hba_pos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab (Ne.symm hzero.1))
        have hdc_pos : 0 < d - c := sub_pos.mpr (lt_of_le_of_ne hcd (Ne.symm hzero.2))
        have hε' : 0 < ε / (2 * (b - a) * (d - c)) := by positivity
        obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (b - a) * (d - c))) hε'
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((d - c) / δ)
        refine ⟨max N₀ 1, fun N hN => ?_⟩
        have hN0 : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
        have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
        have hmesh : (d - c) / (N : ℝ) < δ := by
          rw [div_lt_iff₀ hNr]
          have hN0_le : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
          linarith [(div_lt_iff₀ hδ).mp (lt_of_lt_of_le hN₀ hN0_le)]
        -- For every x ∈ [a, b], |unifSum (F (x, ·)) c d N - riemannInt (F (x, ·)) c d| ≤ (d-c) * ε'
        have hinner : ∀ x ∈ Set.Icc a b,
            |unifSum (fun y => F (x, y)) c d N - riemannInt (fun y => F (x, y)) c d| ≤
              (d - c) * (ε / (2 * (b - a) * (d - c))) := by
          intro x hx
          have hfx : ContinuousOn (fun y => F (x, y)) (Set.Icc c d) :=
            hF.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx, hy⟩)
          have hseq := (unifSum_tendsto hcd hfx).comp
            (tendsto_atTop_mono (fun M => by nlinarith : ∀ M : ℕ, M ≤ N * M) tendsto_id)
          have hle_M : ∀ M ≥ 1,
              |unifSum (fun y => F (x, y)) c d N - unifSum (fun y => F (x, y)) c d (N * M)| ≤
                (d - c) * (ε / (2 * (b - a) * (d - c))) := by
            intro M hM
            refine unifSum_refinement_bound hcd ?_ hN0 (by omega) hmesh
            intro y₁ hy₁ y₂ hy₂ hyy
            have hdist : dist (x, y₁) (x, y₂) < δ := by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
              simpa [Real.dist_eq] using hyy
            exact le_of_lt (by simpa [Real.dist_eq] using hδ_uc (x, y₁) ⟨hx, hy₁⟩ (x, y₂) ⟨hx, hy₂⟩ hdist)
          have hlim : Tendsto (fun M => |unifSum (fun y => F (x, y)) c d N -
              unifSum (fun y => F (x, y)) c d (N * M)|) atTop
              (𝓝 |unifSum (fun y => F (x, y)) c d N - riemannInt (fun y => F (x, y)) c d|) :=
            continuous_abs.continuousAt.tendsto.comp (tendsto_const_nhds.sub hseq)
          exact le_of_tendsto hlim (eventually_atTop.mpr ⟨1, hle_M⟩)
        rw [Real.dist_eq, sub_zero]
        simp only [S₂, unifSum, ← mul_sub, ← Finset.sum_sub_distrib]
        rw [abs_mul, abs_of_pos (div_pos hba_pos hNr)]
        calc (b - a) / (N : ℝ) * |∑ k ∈ Finset.range N, _|
            ≤ (b - a) / (N : ℝ) * ∑ k ∈ Finset.range N,
                |unifSum (fun y => F (a + (k : ℝ) * (b - a) / (N : ℝ), y)) c d N -
                  riemannInt (fun y => F (a + (k : ℝ) * (b - a) / (N : ℝ), y)) c d| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (div_nonneg hba_pos.le hNr.le)
          _ ≤ (b - a) / (N : ℝ) * ∑ _k ∈ Finset.range N,
                ((d - c) * (ε / (2 * (b - a) * (d - c)))) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_)
                (div_nonneg hba_pos.le hNr.le)
              exact hinner _ (unifSum_grid_mem hab (Finset.mem_range.mp hk))
          _ = ε / 2 := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              field_simp [hNr.ne', hba_pos.ne', hdc_pos.ne']
          _ < ε := by linarith
    have := hmain.add hdiff
    simpa using this
  -- Symmetrically, S₂(N) → RHS!
  have hRHS : Tendsto S₂ atTop
      (𝓝 (riemannInt (fun y => riemannInt (fun x => F (x, y)) a b) c d)) := by
    have hF' : ContinuousOn (fun p : ℝ × ℝ => F (p.2, p.1)) (Set.Icc c d ×ˢ Set.Icc a b) :=
      hF.comp continuous_swap.continuousOn (fun p hp => ⟨hp.2, hp.1⟩)
    -- Apply exact same argument to F' with swapped arguments
    have hcont := continuousOn_riemannInt_param hab hF'
    have hmain := unifSum_tendsto hcd hcont
    have hdiff : Tendsto (fun N =>
        S₂ N - unifSum (fun y => riemannInt (fun x => F (x, y)) a b) c d N) atTop (𝓝 0) := by
      simp_rw [hS₂_symm]
      rw [Metric.tendsto_atTop]
      intro ε hε
      by_cases hzero : b = a ∨ d = c
      · refine ⟨1, fun N _ => ?_⟩
        rcases hzero with hba | hdc
        · simp [unifSum, hba, riemannInt_self, hε]
        · simp [unifSum, hdc, hε]
      · push_neg at hzero
        have hba_pos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab (Ne.symm hzero.1))
        have hdc_pos : 0 < d - c := sub_pos.mpr (lt_of_le_of_ne hcd (Ne.symm hzero.2))
        have hε' : 0 < ε / (2 * (b - a) * (d - c)) := by positivity
        obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (b - a) * (d - c))) hε'
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
        refine ⟨max N₀ 1, fun N hN => ?_⟩
        have hN0 : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
        have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
        have hmesh : (b - a) / (N : ℝ) < δ := by
          rw [div_lt_iff₀ hNr]
          have hN0_le : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
          linarith [(div_lt_iff₀ hδ).mp (lt_of_lt_of_le hN₀ hN0_le)]
        have hinner : ∀ y ∈ Set.Icc c d,
            |unifSum (fun x => F (x, y)) a b N - riemannInt (fun x => F (x, y)) a b| ≤
              (b - a) * (ε / (2 * (b - a) * (d - c))) := by
          intro y hy
          have hfy : ContinuousOn (fun x => F (x, y)) (Set.Icc a b) :=
            hF.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hy⟩)
          have hseq := (unifSum_tendsto hab hfy).comp
            (tendsto_atTop_mono (fun M => by nlinarith : ∀ M : ℕ, M ≤ N * M) tendsto_id)
          have hle_M : ∀ M ≥ 1,
              |unifSum (fun x => F (x, y)) a b N - unifSum (fun x => F (x, y)) a b (N * M)| ≤
                (b - a) * (ε / (2 * (b - a) * (d - c))) := by
            intro M hM
            refine unifSum_refinement_bound hab ?_ hN0 (by omega) hmesh
            intro x₁ hx₁ x₂ hx₂ hxx
            have hdist : dist (x₁, y) (x₂, y) < δ := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
              simpa [Real.dist_eq] using hxx
            exact le_of_lt (by simpa [Real.dist_eq] using hδ_uc (x₁, y) ⟨hx₁, hy⟩ (x₂, y) ⟨hx₂, hy⟩ hdist)
          have hlim : Tendsto (fun M => |unifSum (fun x => F (x, y)) a b N -
              unifSum (fun x => F (x, y)) a b (N * M)|) atTop
              (𝓝 |unifSum (fun x => F (x, y)) a b N - riemannInt (fun x => F (x, y)) a b|) :=
            continuous_abs.continuousAt.tendsto.comp (tendsto_const_nhds.sub hseq)
          exact le_of_tendsto hlim (eventually_atTop.mpr ⟨1, hle_M⟩)
        rw [Real.dist_eq, sub_zero]
        simp only [unifSum, ← mul_sub, ← Finset.sum_sub_distrib]
        rw [abs_mul, abs_of_pos (div_pos hdc_pos hNr)]
        calc (d - c) / (N : ℝ) * |∑ k ∈ Finset.range N, _|
            ≤ (d - c) / (N : ℝ) * ∑ k ∈ Finset.range N,
                |unifSum (fun x => F (x, c + (k : ℝ) * (d - c) / (N : ℝ))) a b N -
                  riemannInt (fun x => F (x, c + (k : ℝ) * (d - c) / (N : ℝ))) a b| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (div_nonneg hdc_pos.le hNr.le)
          _ ≤ (d - c) / (N : ℝ) * ∑ _k ∈ Finset.range N,
                ((b - a) * (ε / (2 * (b - a) * (d - c)))) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_)
                (div_nonneg hdc_pos.le hNr.le)
              exact hinner _ (unifSum_grid_mem hcd (Finset.mem_range.mp hk))
          _ = ε / 2 := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              field_simp [hNr.ne', hba_pos.ne', hdc_pos.ne']
          _ < ε := by linarith
    have := hmain.add hdiff
    simpa using this
  exact tendsto_nhds_unique hLHS hRHS

/-- Exact evaluation `∫_a^b rexp x dx = rexp b - rexp a` via geometric summation. -/
lemma riemannInt_rexp {a b : ℝ} (hab : a ≤ b) :
    riemannInt rexp a b = rexp b - rexp a := by
  by_cases hba : b = a
  · subst hba; simp [riemannInt_self]
  have hba_pos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab (Ne.symm hba))
  have ht : Tendsto (unifSum rexp a b) atTop (𝓝 (rexp b - rexp a)) := by
    have hh0 : Tendsto (fun N : ℕ => (b - a) / (N : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (b - a)
    have hratio : Tendsto (fun N : ℕ => ((b - a) / (N : ℝ)) / (rexp ((b - a) / (N : ℝ)) - 1))
        atTop (𝓝 1) := by
      have hlow : Tendsto (fun N : ℕ => 1 - (b - a) / (N : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hh0
      have hhigh : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
      · filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hh0).2 (1 / 2) (by norm_num)] with N hN hh_lt
        have hh_pos : 0 < (b - a) / (N : ℝ) := div_pos hba_pos (Nat.cast_pos.mpr (by omega))
        have h1 : 1 - (b - a) / (N : ℝ) ≤ rexp (-((b - a) / (N : ℝ))) := by
          simpa [sub_eq_add_neg] using one_add_le_rexp (-((b - a) / (N : ℝ)))
        have hden_pos : 0 < rexp ((b - a) / (N : ℝ)) - 1 := by
          linarith [one_add_le_rexp ((b - a) / (N : ℝ))]
        -- From 1 - h ≤ exp(-h) = 1 / exp(h), (1 - h) * exp(h) ≤ 1, so (1 - h)*(exp(h) - 1) ≤ h!
        have hmul : (1 - (b - a) / (N : ℝ)) * rexp ((b - a) / (N : ℝ)) ≤ 1 := by
          have := mul_le_mul_of_nonneg_right h1 (rexp_pos ((b - a) / (N : ℝ))).le
          rwa [rexp_neg, inv_mul_cancel₀ (rexp_pos _).ne'] at this
        rw [le_div_iff₀ hden_pos]
        linarith
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hh_pos : 0 < (b - a) / (N : ℝ) := div_pos hba_pos (Nat.cast_pos.mpr (by omega))
        have hden_pos : 0 < rexp ((b - a) / (N : ℝ)) - 1 := by
          linarith [one_add_le_rexp ((b - a) / (N : ℝ))]
        rw [div_le_one hden_pos]
        linarith [one_add_le_rexp ((b - a) / (N : ℝ))]
    have hmul := hratio.mul_const (rexp b - rexp a)
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    let h := (b - a) / (N : ℝ)
    have hh_pos : 0 < h := div_pos hba_pos hNr
    have hr_ne : rexp h - 1 ≠ 0 := by linarith [one_add_le_rexp h]
    have hgeom : ∑ k ∈ Finset.range N, rexp (a + (k : ℝ) * (b - a) / (N : ℝ)) =
        rexp a * ((rexp h ^ N - 1) / (rexp h - 1)) := by
      have hterm : ∀ k : ℕ, rexp (a + (k : ℝ) * (b - a) / (N : ℝ)) = rexp a * (rexp h) ^ k := by
        intro k
        rw [rexp_pow_nat, ← rexp_add]
        congr 1; simp only [h]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      have := geom_sum_mul (rexp h) N
      exact eq_div_of_mul_eq hr_ne this
    have hpow : rexp h ^ N = rexp (b - a) := by
      rw [rexp_pow_nat]; congr 1; simp only [h]; field_simp [hNr.ne']
    unfold unifSum
    rw [hgeom, hpow]
    have hba_exp : rexp a * (rexp (b - a) - 1) = rexp b - rexp a := by
      rw [mul_sub, mul_one, ← rexp_add]; congr 2; ring
    change h / (rexp h - 1) * (rexp b - rexp a) = h * (rexp a * ((rexp (b - a) - 1) / (rexp h - 1)))
    rw [← hba_exp]
    ring
  exact ht.limUnder_eq

lemma riemannInt_rexp_neg {a b : ℝ} (hab : a ≤ b) :
    riemannInt (fun x => rexp (-x)) a b = rexp (-a) - rexp (-b) := by
  have h := riemannInt_neg (f := rexp) (a := -b) (b := -a) (by linarith) rexp_continuous.continuousOn
  simp only [neg_neg] at h
  rw [h, riemannInt_rexp (by linarith)]

/-- Unnormalized standard Gaussian density `exp(-x^2 / 2)`. -/
noncomputable def gaussWeight (x : ℝ) : ℝ := rexp (-(x ^ 2) / 2)

lemma gaussWeight_continuous : Continuous gaussWeight :=
  rexp_continuous.comp (((continuous_pow 2).neg).div_const 2)

lemma gaussWeight_pos (x : ℝ) : 0 < gaussWeight x := rexp_pos _

lemma gaussWeight_neg (x : ℝ) : gaussWeight (-x) = gaussWeight x := by
  simp [gaussWeight]

lemma gaussWeight_le_rexp_abs (x : ℝ) : gaussWeight x ≤ rexp (1 / 2 - |x|) := by
  unfold gaussWeight
  apply rexp_strictMono.monotone
  have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith [sq_nonneg (|x| - 1)]

lemma riemannInt_gaussWeight_tail_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    riemannInt gaussWeight a b ≤ rexp (1 / 2) * rexp (-a) := by
  have hle : ∀ x ∈ Set.Icc a b, gaussWeight x ≤ rexp (1 / 2) * rexp (-x) := fun x hx => by
    have h1 := gaussWeight_le_rexp_abs x
    rw [abs_of_nonneg (le_trans ha hx.1), sub_eq_add_neg, rexp_add] at h1
    exact h1
  have hcont_neg : ContinuousOn (fun x : ℝ => rexp (-x)) (Set.Icc a b) :=
    (rexp_continuous.comp continuous_neg).continuousOn
  calc riemannInt gaussWeight a b
      ≤ riemannInt (fun x => rexp (1 / 2) * rexp (-x)) a b :=
        riemannInt_mono hab gaussWeight_continuous.continuousOn
          (continuousOn_const.mul hcont_neg) hle
    _ = rexp (1 / 2) * (rexp (-a) - rexp (-b)) := by
        rw [riemannInt_const_mul (rexp (1 / 2)) hab hcont_neg, riemannInt_rexp_neg hab]
    _ ≤ rexp (1 / 2) * rexp (-a) := by
        nlinarith [rexp_pos (1 / 2), rexp_pos (-b)]

/-- Normalization constant `Z = ∫_{-∞}^∞ exp(-x^2 / 2) dx`. -/
noncomputable def gaussZ : ℝ :=
  ⨆ R : ℕ, riemannInt gaussWeight (-(R : ℝ)) (R : ℝ)

lemma gaussWeight_symm_bddAbove :
    BddAbove (Set.range (fun R : ℕ => riemannInt gaussWeight (-(R : ℝ)) (R : ℝ))) := by
  refine ⟨2 * rexp (1 / 2), ?_⟩
  rintro _ ⟨R, rfl⟩
  dsimp only
  have h0 : -(R : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) R]
  have h1 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  rw [← riemannInt_split h0 h1 gaussWeight_continuous.continuousOn]
  have hneg : riemannInt gaussWeight (-(R : ℝ)) 0 = riemannInt gaussWeight 0 (R : ℝ) := by
    have := riemannInt_neg (f := gaussWeight) h1 gaussWeight_continuous.continuousOn
    simpa [gaussWeight_neg] using this
  rw [hneg]
  have hb := riemannInt_gaussWeight_tail_le le_rfl h1
  rw [neg_zero, rexp_zero, mul_one] at hb
  linarith

lemma gaussWeight_symm_mono :
    Monotone (fun R : ℕ => riemannInt gaussWeight (-(R : ℝ)) (R : ℝ)) := by
  intro m n hmn
  dsimp only
  have hm : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have h1 : -(n : ℝ) ≤ -(m : ℝ) := by linarith
  have h2 : -(m : ℝ) ≤ (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h3 : (m : ℝ) ≤ (n : ℝ) := hm
  rw [← riemannInt_split h1 (le_trans h2 h3) gaussWeight_continuous.continuousOn,
    ← riemannInt_split h2 h3 gaussWeight_continuous.continuousOn]
  have hp1 := riemannInt_nonneg h1 gaussWeight_continuous.continuousOn (fun x _ => (gaussWeight_pos x).le)
  have hp2 := riemannInt_nonneg h3 gaussWeight_continuous.continuousOn (fun x _ => (gaussWeight_pos x).le)
  linarith

lemma tendsto_gaussZ :
    Tendsto (fun R : ℕ => riemannInt gaussWeight (-(R : ℝ)) (R : ℝ)) atTop (𝓝 gaussZ) :=
  tendsto_atTop_ciSup gaussWeight_symm_mono gaussWeight_symm_bddAbove

lemma gaussZ_pos : 0 < gaussZ := by
  have hle : riemannInt gaussWeight (-1) 1 ≤ gaussZ := by
    simpa using le_ciSup gaussWeight_symm_bddAbove 1
  have hlow : riemannInt (fun _ => rexp (-1 / 2)) (-1) 1 ≤ riemannInt gaussWeight (-1) 1 := by
    refine riemannInt_mono (by norm_num) continuousOn_const gaussWeight_continuous.continuousOn fun x hx => ?_
    unfold gaussWeight
    apply rexp_strictMono.monotone
    have hsq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    linarith
  rw [riemannInt_const] at hlow
  linarith [rexp_pos (-1 / 2)]

/-- Unnormalized Gaussian CDF `∫_{-∞}^x exp(-t^2 / 2) dt`. -/
noncomputable def gaussCumul (x : ℝ) : ℝ :=
  limUnder atTop (fun R : ℕ => riemannInt gaussWeight (-(R : ℝ)) x)

lemma tendsto_gaussCumul (x : ℝ) :
    Tendsto (fun R : ℕ => riemannInt gaussWeight (-(R : ℝ)) x) atTop (𝓝 (gaussCumul x)) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt |x|
  have hN₀_le : ∀ R ≥ N₀, -(R : ℝ) ≤ x := fun R hR => by
    have : |x| < (R : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hR)
    linarith [(abs_lt.mp this).1]
  -- Shifted sequence R ↦ riemannInt gaussWeight (-(N₀ + R)) x is monotone and bounded above!
  let seq : ℕ → ℝ := fun k => riemannInt gaussWeight (-((N₀ + k : ℕ) : ℝ)) x
  have hmono : Monotone seq := by
    intro i j hij
    have h1 : -((N₀ + j : ℕ) : ℝ) ≤ -((N₀ + i : ℕ) : ℝ) := by
      have : (N₀ + i : ℝ) ≤ (N₀ + j : ℝ) := by exact_mod_cast Nat.add_le_add_left hij N₀
      push_cast; linarith
    have h2 : -((N₀ + i : ℕ) : ℝ) ≤ x := hN₀_le (N₀ + i) (Nat.le_add_right N₀ i)
    simp only [seq]
    rw [← riemannInt_split h1 h2 gaussWeight_continuous.continuousOn]
    linarith [riemannInt_nonneg h1 gaussWeight_continuous.continuousOn (fun t _ => (gaussWeight_pos t).le)]
  have hbdd : BddAbove (Set.range seq) := by
    obtain ⟨M, hM⟩ := exists_nat_gt (max |x| (N₀ : ℝ))
    refine ⟨gaussZ + riemannInt gaussWeight (-(M : ℝ)) (M : ℝ), ?_⟩
    rintro _ ⟨k, rfl⟩
    simp only [seq]
    have hle : x ≤ ((N₀ + k + M : ℕ) : ℝ) := by
      have h1 : |x| < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
      have h2 : (M : ℝ) ≤ ((N₀ + k + M : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ N₀ + k + M)
      linarith [(abs_lt.mp h1).2]
    have hlow : -((N₀ + k + M : ℕ) : ℝ) ≤ -((N₀ + k : ℕ) : ℝ) := by
      have : ((N₀ + k : ℕ) : ℝ) ≤ ((N₀ + k + M : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ + k ≤ N₀ + k + M)
      linarith
    have hmid : -((N₀ + k : ℕ) : ℝ) ≤ x := hN₀_le (N₀ + k) (Nat.le_add_right N₀ k)
    have hbig : riemannInt gaussWeight (-((N₀ + k : ℕ) : ℝ)) x ≤
        riemannInt gaussWeight (-((N₀ + k + M : ℕ) : ℝ)) ((N₀ + k + M : ℕ) : ℝ) := by
      rw [← riemannInt_split hlow (le_trans hmid hle) gaussWeight_continuous.continuousOn,
        ← riemannInt_split hmid hle gaussWeight_continuous.continuousOn]
      have hp1 := riemannInt_nonneg hlow gaussWeight_continuous.continuousOn (fun t _ => (gaussWeight_pos t).le)
      have hp2 := riemannInt_nonneg hle gaussWeight_continuous.continuousOn (fun t _ => (gaussWeight_pos t).le)
      linarith
    have hZ : riemannInt gaussWeight (-((N₀ + k + M : ℕ) : ℝ)) ((N₀ + k + M : ℕ) : ℝ) ≤ gaussZ :=
      le_ciSup gaussWeight_symm_bddAbove (N₀ + k + M)
    have hpM := riemannInt_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M] : -(M : ℝ) ≤ (M : ℝ))
      gaussWeight_continuous.continuousOn (fun t _ => (gaussWeight_pos t).le)
    linarith
  have ht_shift : Tendsto seq atTop (𝓝 (⨆ k : ℕ, seq k)) := tendsto_atTop_ciSup hmono hbdd
  have ht : Tendsto (fun R : ℕ => riemannInt gaussWeight (-(R : ℝ)) x) atTop (𝓝 (⨆ k : ℕ, seq k)) := by
    rw [← tendsto_add_atTop_iff_nat N₀]
    simpa [seq, Nat.add_comm] using ht_shift
  have heq : gaussCumul x = ⨆ k : ℕ, seq k := ht.limUnder_eq
  rwa [heq]

/-- Exact standard normal CDF `Φ(x) = (1 / Z) ∫_{-∞}^x exp(-t^2 / 2) dt`. -/
noncomputable def normalCDF (x : ℝ) : ℝ := gaussCumul x / gaussZ

lemma normalCDF_sub {a b : ℝ} (hab : a ≤ b) :
    normalCDF b - normalCDF a = riemannInt gaussWeight a b / gaussZ := by
  unfold normalCDF
  rw [← sub_div]
  congr 1
  have h1 := tendsto_gaussCumul b
  have h2 := tendsto_gaussCumul a
  have hsub := h1.sub h2
  have hconst : Tendsto (fun R : ℕ => riemannInt gaussWeight (-(R : ℝ)) b -
      riemannInt gaussWeight (-(R : ℝ)) a) atTop (𝓝 (riemannInt gaussWeight a b)) := by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt |a|
    filter_upwards [eventually_ge_atTop N₀] with R hR
    have hRa : -(R : ℝ) ≤ a := by
      have : |a| < (R : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hR)
      linarith [(abs_lt.mp this).1]
    have hs := riemannInt_split hRa hab gaussWeight_continuous.continuousOn
    linarith
  exact tendsto_nhds_unique hsub hconst

lemma normalCDF_strictMono : StrictMono normalCDF := by
  intro a b hab
  have hsub := normalCDF_sub hab.le
  have hpos : 0 < riemannInt gaussWeight a b := by
    let c := min (gaussWeight a) (gaussWeight b)
    have hm : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ Set.Icc a b, m ≤ gaussWeight x := by
      refine ⟨rexp (-((max |a| |b|) ^ 2) / 2), rexp_pos _, fun x hx => ?_⟩
      unfold gaussWeight
      apply rexp_strictMono.monotone
      have hxabs : |x| ≤ max |a| |b| := by
        rw [abs_le]
        constructor
        · linarith [neg_abs_le a, le_max_left |a| |b|, hx.1]
        · linarith [le_abs_self b, le_max_right |a| |b|, hx.2]
      have hsq : x ^ 2 ≤ (max |a| |b|) ^ 2 := by
        rw [← sq_abs x]
        exact sq_le_sq' (by linarith [abs_nonneg x, le_max_left |a| |b|]) hxabs
      linarith
    obtain ⟨m, hm_pos, hm_le⟩ := hm
    have hlow := riemannInt_mono hab.le continuousOn_const gaussWeight_continuous.continuousOn hm_le
    rw [riemannInt_const] at hlow
    have hbm : 0 < m * (b - a) := mul_pos hm_pos (sub_pos.mpr hab)
    linarith
  have hdiv : 0 < riemannInt gaussWeight a b / gaussZ := div_pos hpos gaussZ_pos
  linarith

lemma normalCDF_continuous : Continuous normalCDF := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε * gaussZ / 2, by positivity [gaussZ_pos], fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hle : ∀ a b : ℝ, a ≤ b → normalCDF b - normalCDF a ≤ (b - a) / gaussZ := fun a b hab => by
    rw [normalCDF_sub hab]
    apply div_le_div_of_nonneg_right _ gaussZ_pos.le
    have h1 := riemannInt_mono (g := fun _ => (1 : ℝ)) hab gaussWeight_continuous.continuousOn
      continuousOn_const (fun t _ => by
        unfold gaussWeight
        rw [← rexp_zero]
        exact rexp_strictMono.monotone (by nlinarith [sq_nonneg t]))
    rw [riemannInt_const, one_mul] at h1
    exact h1
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr (normalCDF_strictMono.monotone hxy))]
    have h1 := hle x y hxy
    have h2 : y - x < ε * gaussZ / 2 := (abs_lt.mp hy).2
    calc normalCDF y - normalCDF x ≤ (y - x) / gaussZ := h1
      _ < (ε * gaussZ / 2) / gaussZ := div_lt_div_of_pos_right h2 gaussZ_pos
      _ = ε / 2 := by field_simp [gaussZ_pos.ne']
      _ < ε := by linarith
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (normalCDF_strictMono.monotone hyx))]
    have h1 := hle y x hyx
    have h2 : x - y < ε * gaussZ / 2 := by linarith [(abs_lt.mp hy).1]
    calc normalCDF x - normalCDF y ≤ (x - y) / gaussZ := h1
      _ < (ε * gaussZ / 2) / gaussZ := div_lt_div_of_pos_right h2 gaussZ_pos
      _ = ε / 2 := by field_simp [gaussZ_pos.ne']
      _ < ε := by linarith

lemma normalCDF_neg (x : ℝ) : normalCDF (-x) = 1 - normalCDF x := by
  unfold normalCDF
  have hsum : gaussCumul x + gaussCumul (-x) = gaussZ := by
    have h1 := (tendsto_gaussCumul x).add (tendsto_gaussCumul (-x))
    have h2 : Tendsto (fun R : ℕ => riemannInt gaussWeight (-(R : ℝ)) x +
        riemannInt gaussWeight (-(R : ℝ)) (-x)) atTop (𝓝 gaussZ) := by
      refine tendsto_gaussZ.congr' ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt |x|
      filter_upwards [eventually_ge_atTop N₀] with R hR
      have hRx : -(R : ℝ) ≤ x ∧ x ≤ (R : ℝ) := abs_le.mp (le_of_lt (lt_of_lt_of_le hN₀ (by exact_mod_cast hR)))
      have hneg : riemannInt gaussWeight (-(R : ℝ)) (-x) = riemannInt gaussWeight x (R : ℝ) := by
        have := riemannInt_neg (f := gaussWeight) hRx.2 gaussWeight_continuous.continuousOn
        simpa [gaussWeight_neg] using this
      rw [hneg, riemannInt_split hRx.1 hRx.2 gaussWeight_continuous.continuousOn]
    exact tendsto_nhds_unique h1 h2
  field_simp [gaussZ_pos.ne']
  linarith

lemma normalCDF_zero : normalCDF 0 = 1 / 2 := by
  have := normalCDF_neg 0
  rw [neg_zero] at this
  linarith

lemma normalCDF_tendsto_atBot : Tendsto normalCDF atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_atBot]
  -- For x ≤ 0, gaussCumul x ≤ rexp (1/2) * rexp x
  have hbound : ∀ x : ℝ, x ≤ 0 → 0 ≤ normalCDF x ∧ normalCDF x ≤ rexp (1 / 2) * rexp x / gaussZ := by
    intro x hx
    have ht := tendsto_gaussCumul x
    have h0 : 0 ≤ gaussCumul x := by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (-x)
      refine ge_of_tendsto ht ?_
      filter_upwards [eventually_ge_atTop N₀] with R hR
      have hle : -(R : ℝ) ≤ x := by
        have : -x < (R : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hR)
        linarith
      exact riemannInt_nonneg hle gaussWeight_continuous.continuousOn (fun t _ => (gaussWeight_pos t).le)
    have hup : gaussCumul x ≤ rexp (1 / 2) * rexp x := by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (-x)
      refine le_of_tendsto ht ?_
      filter_upwards [eventually_ge_atTop N₀] with R hR
      have hle : -x ≤ (R : ℝ) := le_of_lt (lt_of_lt_of_le hN₀ (by exact_mod_cast hR))
      have hneg : riemannInt gaussWeight (-(R : ℝ)) x = riemannInt gaussWeight (-x) (R : ℝ) := by
        have := riemannInt_neg (f := gaussWeight) hle gaussWeight_continuous.continuousOn
        simpa [gaussWeight_neg] using this
      rw [hneg]
      have hb := riemannInt_gaussWeight_tail_le (by linarith : 0 ≤ -x) hle
      simpa using hb
    exact ⟨div_nonneg h0 gaussZ_pos.le, div_le_div_of_nonneg_right hup gaussZ_pos.le⟩
  have htail : Tendsto (fun x : ℝ => rexp (1 / 2) * rexp x / gaussZ) atBot (𝓝 0) := by
    simpa using (rexp_tendsto_atBot.const_mul (rexp (1 / 2))).div_const gaussZ
  obtain ⟨M, hM⟩ := (tendsto_order.mp htail).2 ε hε |> eventually_atBot.mp
  refine ⟨min M 0, fun x hx => ?_⟩
  have hx0 : x ≤ 0 := le_trans hx (min_le_right _ _)
  have hxM : x ≤ M := le_trans hx (min_le_left _ _)
  have hb := hbound x hx0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hb.1]
  exact lt_of_le_of_lt hb.2 (hM x hxM)

lemma normalCDF_tendsto_atTop : Tendsto normalCDF atTop (𝓝 1) := by
  have h : normalCDF = fun x => 1 - normalCDF (-x) := by
    ext x; have := normalCDF_neg x; linarith
  rw [h]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (normalCDF_tendsto_atBot.comp tendsto_neg_atTop_atBot)

lemma normalCDF_pos (x : ℝ) : 0 < normalCDF x := by
  have h0 : 0 ≤ normalCDF (x - 1) := by
    have hbot := normalCDF_tendsto_atBot
    have : ∀ y ≤ x - 1, normalCDF y ≤ normalCDF (x - 1) := fun y hy => normalCDF_strictMono.monotone hy
    exact le_of_tendsto hbot (eventually_atBot.mpr ⟨x - 1, this⟩)
  exact lt_of_le_of_lt h0 (normalCDF_strictMono (by linarith))

lemma normalCDF_lt_one (x : ℝ) : normalCDF x < 1 := by
  have := normalCDF_pos (-x)
  rw [normalCDF_neg] at this
  linarith

end RiemannAndNormal

/-! ### Section 3A: Borel σ-Algebra, Probability Measures, Lebesgue Expectation & Products -/

section BorelAndProb

/-- Standard Borel σ-algebra on `ℝ`, generated by open sets. -/
instance borelReal : MeasurableSpace ℝ :=
  MeasurableSpace.generateFrom {s : Set ℝ | IsOpen s}

private lemma rat_countable : Countable ℚ :=
  Function.Injective.countable (f := fun q : ℚ => (q.num, q.den)) fun _ _ h =>
    Rat.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

attribute [local instance] rat_countable

lemma measurableSet_of_isOpen {s : Set ℝ} (hs : IsOpen s) : MeasurableSet s :=
  MeasurableSpace.measurableSet_generateFrom hs

lemma measurableSet_of_isClosed {s : Set ℝ} (hs : IsClosed s) : MeasurableSet s := by
  rw [← compl_compl s]
  exact (measurableSet_of_isOpen hs.isOpen_compl).compl

lemma measurableSet_Ioi_real (c : ℝ) : MeasurableSet (Set.Ioi c) :=
  measurableSet_of_isOpen isOpen_Ioi

lemma measurableSet_Iio_real (c : ℝ) : MeasurableSet (Set.Iio c) :=
  measurableSet_of_isOpen isOpen_Iio

lemma measurableSet_Iic_real (c : ℝ) : MeasurableSet (Set.Iic c) :=
  measurableSet_of_isClosed isClosed_Iic

lemma measurableSet_Ici_real (c : ℝ) : MeasurableSet (Set.Ici c) :=
  measurableSet_of_isClosed isClosed_Ici

lemma measurableSet_Ioc_real (a b : ℝ) : MeasurableSet (Set.Ioc a b) :=
  (measurableSet_Ioi_real a).inter (measurableSet_Iic_real b)

lemma measurableSet_Ioo_real (a b : ℝ) : MeasurableSet (Set.Ioo a b) :=
  measurableSet_of_isOpen isOpen_Ioo

lemma measurableSet_Icc_real (a b : ℝ) : MeasurableSet (Set.Icc a b) :=
  measurableSet_of_isClosed isClosed_Icc

lemma measurableSet_singleton_real (x : ℝ) : MeasurableSet ({x} : Set ℝ) :=
  measurableSet_of_isClosed isClosed_singleton

lemma borelReal_eq_generateFrom_Ioi :
    borelReal = MeasurableSpace.generateFrom {s : Set ℝ | ∃ c : ℝ, s = Set.Ioi c} := by
  classical
  apply le_antisymm
  · rw [borelReal, MeasurableSpace.generateFrom_le_iff]
    intro U hU
    change IsOpen U at hU
    -- Every open set in ℝ is a countable union of rational open intervals (p, q).
    have hUeq : U = ⋃ pq : ℚ × ℚ, if Set.Ioo (pq.1 : ℝ) (pq.2 : ℝ) ⊆ U
        then Set.Ioo (pq.1 : ℝ) (pq.2 : ℝ) else ∅ := by
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · intro hx
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
        obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (by linarith : x - ε < x)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : x < x + ε)
        refine ⟨(p, q), ?_⟩
        have hsub : Set.Ioo (p : ℝ) (q : ℝ) ⊆ U := fun y hy => by
          apply hball
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        rw [if_pos hsub]
        exact ⟨hp2, hq1⟩
      · rintro ⟨pq, hmem⟩
        by_cases hsub : Set.Ioo (pq.1 : ℝ) (pq.2 : ℝ) ⊆ U
        · rw [if_pos hsub] at hmem; exact hsub hmem
        · rw [if_neg hsub] at hmem; exact hmem.elim
    let mIoi : MeasurableSpace ℝ := MeasurableSpace.generateFrom {s : Set ℝ | ∃ c : ℝ, s = Set.Ioi c}
    change @MeasurableSet ℝ mIoi U
    rw [hUeq]
    refine @MeasurableSet.iUnion _ _ mIoi _ _ (fun pq : ℚ × ℚ => ?_)
    by_cases hsub : Set.Ioo (pq.1 : ℝ) (pq.2 : ℝ) ⊆ U
    · rw [if_pos hsub]
      have hIoo : Set.Ioo (pq.1 : ℝ) (pq.2 : ℝ) =
          Set.Ioi (pq.1 : ℝ) ∩ ⋃ n : ℕ, (Set.Ioi ((pq.2 : ℝ) - 1 / ((n : ℝ) + 1)))ᶜ := by
        ext x
        simp only [Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_iUnion, Set.mem_compl_iff, not_lt]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          obtain ⟨n, hn⟩ := exists_nat_gt (1 / ((pq.2 : ℝ) - x))
          refine ⟨n, ?_⟩
          have hpos : 0 < (pq.2 : ℝ) - x := by linarith
          have hn1 : 1 / ((pq.2 : ℝ) - x) < (n : ℝ) + 1 := by linarith
          have hinv : 1 / ((n : ℝ) + 1) < (pq.2 : ℝ) - x := by
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hpos).mp hn1
            linarith
          linarith
        · rintro ⟨h1, n, hn⟩
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          exact ⟨h1, by linarith⟩
      rw [hIoo]
      refine @MeasurableSet.inter _ mIoi _ _
        (MeasurableSpace.measurableSet_generateFrom (s := {s : Set ℝ | ∃ c : ℝ, s = Set.Ioi c})
          ⟨(pq.1 : ℝ), rfl⟩)
        (@MeasurableSet.iUnion _ _ mIoi _ _ (fun n : ℕ =>
          @MeasurableSet.compl ℝ _ mIoi
            (MeasurableSpace.measurableSet_generateFrom (s := {s : Set ℝ | ∃ c : ℝ, s = Set.Ioi c})
              ⟨(pq.2 : ℝ) - 1 / ((n : ℝ) + 1), rfl⟩)))
    · rw [if_neg hsub]; exact @MeasurableSet.empty _ mIoi
  · rw [MeasurableSpace.generateFrom_le_iff]
    rintro s ⟨c, rfl⟩
    exact measurableSet_Ioi_real c

lemma borelReal_eq_generateFrom_Iic :
    borelReal = MeasurableSpace.generateFrom {s : Set ℝ | ∃ c : ℝ, s = Set.Iic c} := by
  rw [borelReal_eq_generateFrom_Ioi]
  apply le_antisymm
  · rw [MeasurableSpace.generateFrom_le_iff]
    rintro s ⟨c, rfl⟩
    have h : Set.Ioi c = (Set.Iic c)ᶜ := by ext x; simp
    rw [h]
    exact (MeasurableSpace.measurableSet_generateFrom (s := {s : Set ℝ | ∃ c : ℝ, s = Set.Iic c}) ⟨c, rfl⟩).compl
  · rw [MeasurableSpace.generateFrom_le_iff]
    rintro s ⟨c, rfl⟩
    have h : Set.Iic c = (Set.Ioi c)ᶜ := by ext x; simp
    rw [h]
    exact (MeasurableSpace.measurableSet_generateFrom (s := {s : Set ℝ | ∃ c : ℝ, s = Set.Ioi c}) ⟨c, rfl⟩).compl

lemma borelReal_eq_generateFrom_Ioo :
    borelReal = MeasurableSpace.generateFrom {s : Set ℝ | ∃ a b : ℝ, s = Set.Ioo a b} := by
  rw [borelReal_eq_generateFrom_Ioi]
  apply le_antisymm
  · rw [MeasurableSpace.generateFrom_le_iff]
    rintro s ⟨c, rfl⟩
    have h : Set.Ioi c = ⋃ n : ℕ, Set.Ioo c (c + (n : ℝ) + 1) := by
      ext x
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioo]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_gt (x - c)
        exact ⟨n, hx, by linarith⟩
      · rintro ⟨n, h1, _⟩; exact h1
    rw [h]
    refine MeasurableSet.iUnion (f := fun n : ℕ => Set.Ioo c (c + (n : ℝ) + 1)) fun n =>
      MeasurableSpace.measurableSet_generateFrom (s := {s : Set ℝ | ∃ a b : ℝ, s = Set.Ioo a b})
        ⟨c, c + (n : ℝ) + 1, rfl⟩
  · rw [MeasurableSpace.generateFrom_le_iff]
    rintro s ⟨a, b, rfl⟩
    rw [← borelReal_eq_generateFrom_Ioi]
    exact measurableSet_Ioo_real a b

lemma measurable_real_iff {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ} :
    Measurable f ↔ ∀ c : ℝ, MeasurableSet {ω | c < f ω} := by
  constructor
  · intro hf c
    exact hf (measurableSet_Ioi_real c)
  · intro hf
    rw [Measurable, borelReal_eq_generateFrom_Ioi]
    intro s hs
    induction hs with
    | basic u hu =>
      rcases hu with ⟨c, rfl⟩
      exact hf c
    | empty => exact MeasurableSet.empty
    | compl u _ ih => exact ih.compl
    | iUnion g _ ih =>
      rw [Set.preimage_iUnion]
      exact MeasurableSet.iUnion ih

lemma measurable_of_continuous_real {f : ℝ → ℝ} (hf : Continuous f) : Measurable f := by
  rw [measurable_real_iff]
  intro c
  exact measurableSet_of_isOpen (isOpen_Ioi.preimage hf)

lemma measurable_add_real {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω => f ω + g ω) := by
  rw [measurable_real_iff]
  intro c
  have h : {ω | c < f ω + g ω} = ⋃ q : ℚ, ({ω | (q : ℝ) < f ω} ∩ {ω | c - (q : ℝ) < g ω}) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hlt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : c - g ω < f ω)
      exact ⟨q, hq2, by linarith⟩
    · rintro ⟨q, h1, h2⟩; linarith
  rw [h]
  exact MeasurableSet.iUnion fun q =>
    (measurable_real_iff.mp hf q).inter (measurable_real_iff.mp hg (c - q))

lemma measurable_neg_real {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf : Measurable f) : Measurable (fun ω => -f ω) :=
  (measurable_of_continuous_real continuous_neg).comp hf

lemma measurable_sub_real {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω => f ω - g ω) := by
  simpa [sub_eq_add_neg] using measurable_add_real hf (measurable_neg_real hg)

lemma measurable_const_mul_real {Ω : Type*} [MeasurableSpace Ω] (c : ℝ) {f : Ω → ℝ}
    (hf : Measurable f) : Measurable (fun ω => c * f ω) :=
  (measurable_of_continuous_real (continuous_const.mul continuous_id)).comp hf

lemma measurable_mul_real {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω => f ω * g ω) := by
  have hsq : ∀ h : Ω → ℝ, Measurable h → Measurable (fun ω => (h ω) ^ 2) := fun h hh =>
    (measurable_of_continuous_real (continuous_pow 2)).comp hh
  have heq : (fun ω => f ω * g ω) = fun ω => (1 / 4 : ℝ) * ((f ω + g ω) ^ 2 - (f ω - g ω) ^ 2) := by
    ext ω; ring
  rw [heq]
  exact measurable_const_mul_real (1 / 4)
    (measurable_sub_real (hsq _ (measurable_add_real hf hg)) (hsq _ (measurable_sub_real hf hg)))

lemma measurable_max_real {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω => max (f ω) (g ω)) := by
  rw [measurable_real_iff]
  intro c
  have h : {ω | c < max (f ω) (g ω)} = {ω | c < f ω} ∪ {ω | c < g ω} := by
    ext ω; simp
  rw [h]
  exact (measurable_real_iff.mp hf c).union (measurable_real_iff.mp hg c)

lemma measurable_min_real {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω => min (f ω) (g ω)) := by
  have h : (fun ω => min (f ω) (g ω)) = fun ω => -max (-f ω) (-g ω) := by
    ext ω
    rcases le_total (f ω) (g ω) with hle | hle
    · rw [min_eq_left hle, max_eq_left (neg_le_neg hle), neg_neg]
    · rw [min_eq_right hle, max_eq_right (neg_le_neg hle), neg_neg]
  rw [h]
  exact measurable_neg_real (measurable_max_real (measurable_neg_real hf) (measurable_neg_real hg))

lemma measurable_ite_real {Ω : Type*} [MeasurableSpace Ω] {s : Set Ω} [DecidablePred (· ∈ s)]
    (hs : MeasurableSet s) {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω => if ω ∈ s then f ω else g ω) := by
  rw [measurable_real_iff]
  intro c
  have h : {ω | c < if ω ∈ s then f ω else g ω} =
      (s ∩ {ω | c < f ω}) ∪ (sᶜ ∩ {ω | c < g ω}) := by
    ext ω; by_cases hω : ω ∈ s <;> simp [hω]
  rw [h]
  exact (hs.inter (measurable_real_iff.mp hf c)).union (hs.compl.inter (measurable_real_iff.mp hg c))

lemma measurable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω => ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact measurable_add_real (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma measurable_iSup_monotone_real {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℝ}
    (hf : ∀ n, Measurable (f n))
    (hbdd : ∀ ω, BddAbove (Set.range (fun n => f n ω))) :
    Measurable (fun ω => ⨆ n, f n ω) := by
  rw [measurable_real_iff]
  intro c
  have h : {ω | c < ⨆ n, f n ω} = ⋃ n : ℕ, {ω | c < f n ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    exact lt_ciSup_iff (hbdd ω)
  rw [h]
  exact MeasurableSet.iUnion fun n => measurable_real_iff.mp (hf n) c

lemma measurable_of_continuous_prod_real {F : ℝ × ℝ → ℝ} (hF : Continuous F) : Measurable F := by
  classical
  rw [measurable_real_iff]
  intro c
  -- Any open set in ℝ × ℝ is a countable union of rational open rectangles (p₁, q₁) × (p₂, q₂).
  let U := F ⁻¹' Set.Ioi c
  have hU : IsOpen U := isOpen_Ioi.preimage hF
  have hUeq : U = ⋃ pq : (ℚ × ℚ) × (ℚ × ℚ),
      if Set.Ioo (pq.1.1 : ℝ) (pq.1.2 : ℝ) ×ˢ Set.Ioo (pq.2.1 : ℝ) (pq.2.2 : ℝ) ⊆ U
      then Set.Ioo (pq.1.1 : ℝ) (pq.1.2 : ℝ) ×ˢ Set.Ioo (pq.2.1 : ℝ) (pq.2.2 : ℝ) else ∅ := by
    ext ⟨x, y⟩
    simp only [Set.mem_iUnion]
    constructor
    · intro hxy
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (x, y) hxy
      obtain ⟨p₁, hp₁1, hp₁2⟩ := exists_rat_btwn (by linarith : x - ε < x)
      obtain ⟨q₁, hq₁1, hq₁2⟩ := exists_rat_btwn (by linarith : x < x + ε)
      obtain ⟨p₂, hp₂1, hp₂2⟩ := exists_rat_btwn (by linarith : y - ε < y)
      obtain ⟨q₂, hq₂1, hq₂2⟩ := exists_rat_btwn (by linarith : y < y + ε)
      refine ⟨((p₁, q₁), (p₂, q₂)), ?_⟩
      have hsub : Set.Ioo (p₁ : ℝ) (q₁ : ℝ) ×ˢ Set.Ioo (p₂ : ℝ) (q₂ : ℝ) ⊆ U := by
        rintro ⟨x', y'⟩ ⟨hx', hy'⟩
        apply hball
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
        exact ⟨⟨by linarith [hx'.1], by linarith [hx'.2]⟩, ⟨by linarith [hy'.1], by linarith [hy'.2]⟩⟩
      rw [if_pos hsub]
      exact ⟨⟨hp₁2, hq₁1⟩, ⟨hp₂2, hq₂1⟩⟩
    · rintro ⟨pq, hmem⟩
      by_cases hsub : Set.Ioo (pq.1.1 : ℝ) (pq.1.2 : ℝ) ×ˢ Set.Ioo (pq.2.1 : ℝ) (pq.2.2 : ℝ) ⊆ U
      · rw [if_pos hsub] at hmem; exact hsub hmem
      · rw [if_neg hsub] at hmem; exact hmem.elim
  change MeasurableSet U
  rw [hUeq]
  refine MeasurableSet.iUnion fun pq => ?_
  by_cases hsub : Set.Ioo (pq.1.1 : ℝ) (pq.1.2 : ℝ) ×ˢ Set.Ioo (pq.2.1 : ℝ) (pq.2.2 : ℝ) ⊆ U
  · rw [if_pos hsub]
    exact (measurableSet_Ioo_real _ _).prod (measurableSet_Ioo_real _ _)
  · rw [if_neg hsub]; exact MeasurableSet.empty

/-- A countably additive sub-probability measure (`prob Set.univ ≤ 1`) on a measurable space `Ω`. -/
structure SubProbMeasure (Ω : Type*) [MeasurableSpace Ω] where
  prob : Set Ω → ℝ
  prob_nonneg : ∀ s, 0 ≤ prob s
  prob_univ_le_one : prob Set.univ ≤ 1
  prob_empty : prob ∅ = 0
  prob_mono : ∀ ⦃s t⦄, MeasurableSet s → MeasurableSet t → s ⊆ t → prob s ≤ prob t
  prob_iUnion : ∀ f : ℕ → Set Ω, (∀ n, MeasurableSet (f n)) →
    Pairwise (Disjoint on f) → HasSum (fun n => prob (f n)) (prob (⋃ n, f n))

/-- A countably additive probability measure (`prob Set.univ = 1`) on a measurable space `Ω`. -/
structure ProbMeasure (Ω : Type*) [MeasurableSpace Ω] extends SubProbMeasure Ω where
  prob_univ : prob Set.univ = 1

/-- Equality of two sub-probability measures on all measurable sets. -/
def SubProbEq {Ω : Type*} [MeasurableSpace Ω] (μ ν : SubProbMeasure Ω) : Prop :=
  ∀ s : Set Ω, MeasurableSet s → μ.prob s = ν.prob s

namespace SubProbMeasure

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

lemma prob_le_univ (μ : SubProbMeasure Ω) {s : Set Ω} (hs : MeasurableSet s) :
    μ.prob s ≤ μ.prob Set.univ :=
  μ.prob_mono hs MeasurableSet.univ (Set.subset_univ s)

lemma prob_le_one (μ : SubProbMeasure Ω) {s : Set Ω} (hs : MeasurableSet s) :
    μ.prob s ≤ 1 :=
  le_trans (μ.prob_le_univ hs) μ.prob_univ_le_one

lemma prob_union (μ : SubProbMeasure Ω) {s t : Set Ω}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hdisj : Disjoint s t) :
    μ.prob (s ∪ t) = μ.prob s + μ.prob t := by
  let f : ℕ → Set Ω := fun n => match n with | 0 => s | 1 => t | _ => ∅
  have hf_meas : ∀ n, MeasurableSet (f n) := by
    intro n; cases n with | zero => exact hs | succ n => cases n with | zero => exact ht | succ _ => exact MeasurableSet.empty
  have hf_disj : Pairwise (Disjoint on f) := by
    intro i j hij
    change Disjoint (f i) (f j)
    cases i with
    | zero => cases j with
      | zero => exact (hij rfl).elim
      | succ j => cases j with | zero => exact hdisj | succ _ => simp [f]
    | succ i => cases i with
      | zero => cases j with
        | zero => exact hdisj.symm
        | succ j => cases j with | zero => exact (hij rfl).elim | succ _ => simp [f]
      | succ _ => simp [f]
  have hsum := μ.prob_iUnion f hf_meas hf_disj
  have hunion : (⋃ n, f n) = s ∪ t := by
    ext x; simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨n, hn⟩
      cases n with
      | zero => exact Or.inl hn
      | succ n => cases n with | zero => exact Or.inr hn | succ _ => exact hn.elim
    · rintro (h | h); exact ⟨0, h⟩; exact ⟨1, h⟩
  rw [hunion] at hsum
  have hfin : HasSum (fun n => μ.prob (f n)) (∑ n ∈ Finset.range 2, μ.prob (f n)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    have hge : 2 ≤ n := by have := Finset.mem_range.not.mp hn; omega
    cases n with
    | zero => omega
    | succ n => cases n with | zero => omega | succ _ => exact μ.prob_empty
  have heq := hsum.unique hfin
  simpa [Finset.sum_range_succ, f] using heq

lemma prob_compl (μ : SubProbMeasure Ω) {s : Set Ω} (hs : MeasurableSet s) :
    μ.prob sᶜ = μ.prob Set.univ - μ.prob s := by
  have h := μ.prob_union hs hs.compl disjoint_compl_right
  rw [Set.union_compl_self] at h
  linarith

lemma prob_diff (μ : SubProbMeasure Ω) {s t : Set Ω}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : t ⊆ s) :
    μ.prob (s \ t) = μ.prob s - μ.prob t := by
  have h := μ.prob_union ht (hs.diff ht) disjoint_sdiff_self_right
  rw [Set.union_diff_cancel hst] at h
  linarith

lemma prob_finset_biUnion (μ : SubProbMeasure Ω) {ι : Type*} (I : Finset ι)
    {f : ι → Set Ω} (hf : ∀ i ∈ I, MeasurableSet (f i))
    (hdisj : (I : Set ι).PairwiseDisjoint f) :
    μ.prob (⋃ i ∈ I, f i) = ∑ i ∈ I, μ.prob (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [μ.prob_empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have ha_m : MeasurableSet (f a) := hf a (Finset.mem_insert_self a s)
    have hs_m : MeasurableSet (⋃ i ∈ s, f i) :=
      MeasurableSet.biUnion s.countable_toSet fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hda : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    rw [μ.prob_union ha_m hs_m hda, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (hdisj.subset (Finset.subset_insert a s))]

lemma prob_union_le (μ : SubProbMeasure Ω) {s t : Set Ω}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    μ.prob (s ∪ t) ≤ μ.prob s + μ.prob t := by
  have h := μ.prob_union hs (ht.diff hs) disjoint_sdiff_self_right
  rw [Set.union_diff_self] at h
  rw [h]
  linarith [μ.prob_mono (ht.diff hs) ht Set.diff_subset]

lemma prob_finset_biUnion_le (μ : SubProbMeasure Ω) {ι : Type*} (I : Finset ι)
    {f : ι → Set Ω} (hf : ∀ i ∈ I, MeasurableSet (f i)) :
    μ.prob (⋃ i ∈ I, f i) ≤ ∑ i ∈ I, μ.prob (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [μ.prob_empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have ha_m : MeasurableSet (f a) := hf a (Finset.mem_insert_self a s)
    have hs_m : MeasurableSet (⋃ i ∈ s, f i) :=
      MeasurableSet.biUnion s.countable_toSet fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact le_trans (μ.prob_union_le ha_m hs_m)
      (add_le_add le_rfl (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma prob_tendsto_iUnion_mono (μ : SubProbMeasure Ω) {s : ℕ → Set Ω}
    (hs : ∀ n, MeasurableSet (s n)) (hmono : Monotone s) :
    Tendsto (fun n => μ.prob (s n)) atTop (𝓝 (μ.prob (⋃ n, s n))) := by
  let d : ℕ → Set Ω := fun n => match n with | 0 => s 0 | k + 1 => s (k + 1) \ s k
  have hd_meas : ∀ n, MeasurableSet (d n) := fun n => by
    cases n with | zero => exact hs 0 | succ k => exact (hs (k + 1)).diff (hs k)
  have hd_disj : Pairwise (Disjoint on d) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (by omega)).symm
    cases j with
    | zero => omega
    | succ k =>
      have hsub : d i ⊆ s k := by
        cases i with
        | zero => exact hmono (Nat.zero_le k)
        | succ i' => exact Set.Subset.trans Set.diff_subset (hmono (by omega))
      exact Set.disjoint_of_subset_left hsub disjoint_sdiff_self_right
  have hunion : (⋃ n, d n) = ⋃ n, s n := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      cases n with | zero => exact ⟨0, hn⟩ | succ k => exact ⟨k + 1, hn.1⟩
    · intro h
      classical
      have hk : x ∈ s (Nat.find h) := Nat.find_spec h
      have hmin : ∀ m < Nat.find h, x ∉ s m := fun m hm => Nat.find_min h hm
      generalize Nat.find h = k at hk hmin
      cases k with
      | zero => exact ⟨0, hk⟩
      | succ k' => exact ⟨k' + 1, hk, hmin k' (Nat.lt_succ_self k')⟩
  have hsum := μ.prob_iUnion d hd_meas hd_disj
  rw [hunion] at hsum
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), μ.prob (d k) = μ.prob (s N) := by
    intro N
    induction N with
    | zero => simp [d]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hdiff := μ.prob_diff (hs (N + 1)) (hs N) (hmono (Nat.le_succ N))
      simp only [d]
      linarith
  have ht := hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine ht.congr fun N => ?_
  simpa [Function.comp_apply] using hpart N

lemma prob_tendsto_iInter_anti (μ : SubProbMeasure Ω) {s : ℕ → Set Ω}
    (hs : ∀ n, MeasurableSet (s n)) (hanti : Antitone s) :
    Tendsto (fun n => μ.prob (s n)) atTop (𝓝 (μ.prob (⋂ n, s n))) := by
  have hcomp := μ.prob_tendsto_iUnion_mono (fun n => (hs n).compl)
    (fun i j hij => Set.compl_subset_compl.mpr (hanti hij))
  rw [← Set.compl_iInter, μ.prob_compl (MeasurableSet.iInter hs)] at hcomp
  have hsub := (tendsto_const_nhds (x := μ.prob Set.univ)).sub hcomp
  rw [sub_sub_cancel] at hsub
  refine hsub.congr fun n => ?_
  rw [μ.prob_compl (hs n), sub_sub_cancel]

/-- Pushforward of a sub-probability measure along a measurable map. -/
def map (μ : SubProbMeasure Ω) (g : Ω → Ω') (hg : Measurable g) : SubProbMeasure Ω' where
  prob s := μ.prob (g ⁻¹' s)
  prob_nonneg s := μ.prob_nonneg _
  prob_univ_le_one := by simpa using μ.prob_univ_le_one
  prob_empty := by simpa using μ.prob_empty
  prob_mono s t hs ht hst := μ.prob_mono (hg hs) (hg ht) (Set.preimage_mono hst)
  prob_iUnion f hf hdisj := by
    rw [Set.preimage_iUnion]
    exact μ.prob_iUnion (fun n => g ⁻¹' f n) (fun n => hg (hf n))
      (fun i j hij => (hdisj hij).preimage g)

/-- Exact dyadic layer-cake partial sum for a `[0, 1]`-valued function `f`. -/
noncomputable def expectApprox (μ : SubProbMeasure Ω) (f : Ω → ℝ) (m : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ m) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), μ.prob {ω | (k : ℝ) / (2 : ℝ) ^ m < f ω}

/-- Exact Lebesgue expectation `∫ f dμ` for measurable `f : Ω → [0, 1]`,
defined as the supremum of dyadic layer-cake approximations `expectApprox μ f m`. -/
noncomputable def expect (μ : SubProbMeasure Ω) (f : Ω → ℝ) : ℝ :=
  ⨆ m : ℕ, expectApprox μ f m

lemma expectApprox_nonneg (μ : SubProbMeasure Ω) (f : Ω → ℝ) (m : ℕ) :
    0 ≤ expectApprox μ f m := by
  unfold expectApprox
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => μ.prob_nonneg _)

lemma expectApprox_le_univ (μ : SubProbMeasure Ω) {f : Ω → ℝ} (hf : Measurable f) (m : ℕ) :
    expectApprox μ f m ≤ μ.prob Set.univ := by
  unfold expectApprox
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  calc (1 / (2 : ℝ) ^ m) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), μ.prob {ω | (k : ℝ) / (2 : ℝ) ^ m < f ω}
      ≤ (1 / (2 : ℝ) ^ m) * ∑ _k ∈ Finset.Icc (1 : ℕ) (2 ^ m), μ.prob Set.univ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
        exact μ.prob_le_univ (measurable_real_iff.mp hf _)
    _ = μ.prob Set.univ := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat]
        field_simp [h2m.ne']

lemma expectApprox_mono_nat (μ : SubProbMeasure Ω) {f : Ω → ℝ} (hf : Measurable f) :
    Monotone (expectApprox μ f) := by
  refine monotone_nat_of_le_succ fun m => ?_
  unfold expectApprox
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hpair : ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ (m + 1)), μ.prob {ω | (j : ℝ) / (2 : ℝ) ^ (m + 1) < f ω} =
      ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m),
        (μ.prob {ω | ((2 * k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) < f ω} +
         μ.prob {ω | ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) < f ω}) := by
    rw [Finset.sum_add_distrib]
    have hdisj : Disjoint ((Finset.Icc (1 : ℕ) (2 ^ m)).image (fun k => 2 * k - 1))
        ((Finset.Icc (1 : ℕ) (2 ^ m)).image (fun k => 2 * k)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨k₂, _, h2⟩ := Finset.mem_image.mp hx2
      have := (Finset.mem_Icc.mp hk₁).1
      omega
    have hunion : Finset.Icc (1 : ℕ) (2 ^ (m + 1)) =
        (Finset.Icc (1 : ℕ) (2 ^ m)).image (fun k => 2 * k - 1) ∪
        (Finset.Icc (1 : ℕ) (2 ^ m)).image (fun k => 2 * k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      rw [hpow]
      constructor
      · rintro ⟨hj1, hj2⟩
        by_cases heven : j % 2 = 0
        · right; exact ⟨j / 2, ⟨by omega, by omega⟩, by omega⟩
        · left; exact ⟨(j + 1) / 2, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> omega
    rw [hunion, Finset.sum_union hdisj, Finset.sum_image, Finset.sum_image]
    · intro a _ b _ h; dsimp only at h; omega
    · intro a ha b hb h
      dsimp only at h
      have := (Finset.mem_Icc.mp (Finset.mem_coe.mp ha)).1
      have := (Finset.mem_Icc.mp (Finset.mem_coe.mp hb)).1
      omega
  rw [hpair]
  have hterm : ∀ k ∈ Finset.Icc (1 : ℕ) (2 ^ m),
      2 * μ.prob {ω | (k : ℝ) / (2 : ℝ) ^ m < f ω} ≤
        μ.prob {ω | ((2 * k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) < f ω} +
        μ.prob {ω | ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) < f ω} := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have heq2 : ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) = (k : ℝ) / (2 : ℝ) ^ m := by
      push_cast; rw [pow_succ]; field_simp [h2m.ne']
    have hle1 : ((2 * k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) ≤ (k : ℝ) / (2 : ℝ) ^ m := by
      rw [← heq2]
      gcongr
      exact_mod_cast (by omega : 2 * k - 1 ≤ 2 * k)
    have hsub : {ω | (k : ℝ) / (2 : ℝ) ^ m < f ω} ⊆
        {ω | ((2 * k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) < f ω} := fun ω hω => lt_of_le_of_lt hle1 hω
    have hmono_k := μ.prob_mono (measurable_real_iff.mp hf _) (measurable_real_iff.mp hf _) hsub
    rw [heq2]
    linarith
  calc (1 / (2 : ℝ) ^ m) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), μ.prob {ω | (k : ℝ) / (2 : ℝ) ^ m < f ω}
      = (1 / (2 : ℝ) ^ (m + 1)) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m),
          (2 * μ.prob {ω | (k : ℝ) / (2 : ℝ) ^ m < f ω}) := by
        rw [← Finset.mul_sum, pow_succ]; field_simp [h2m.ne']
    _ ≤ (1 / (2 : ℝ) ^ (m + 1)) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), _ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)

lemma expectApprox_bddAbove (μ : SubProbMeasure Ω) {f : Ω → ℝ} (hf : Measurable f) :
    BddAbove (Set.range (expectApprox μ f)) := by
  refine ⟨μ.prob Set.univ, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact μ.expectApprox_le_univ hf m

lemma expectApprox_tendsto (μ : SubProbMeasure Ω) {f : Ω → ℝ} (hf : Measurable f) :
    Tendsto (expectApprox μ f) atTop (𝓝 (μ.expect f)) :=
  tendsto_atTop_ciSup (μ.expectApprox_mono_nat hf) (μ.expectApprox_bddAbove hf)

lemma expect_nonneg (μ : SubProbMeasure Ω) {f : Ω → ℝ} (hf : Measurable f) :
    0 ≤ μ.expect f :=
  le_trans (μ.expectApprox_nonneg f 0) (le_ciSup (μ.expectApprox_bddAbove hf) 0)

lemma expect_le_univ (μ : SubProbMeasure Ω) {f : Ω → ℝ} (hf : Measurable f) :
    μ.expect f ≤ μ.prob Set.univ :=
  ciSup_le (μ.expectApprox_le_univ hf)

lemma expect_mono (μ : SubProbMeasure Ω) {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ ω, f ω ≤ g ω) : μ.expect f ≤ μ.expect g := by
  refine ciSup_le fun m => le_trans ?_ (le_ciSup (μ.expectApprox_bddAbove hg) m)
  unfold expectApprox
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
  exact μ.prob_mono (measurable_real_iff.mp hf _) (measurable_real_iff.mp hg _)
    (fun ω hω => lt_of_lt_of_le hω (hfg ω))

lemma expect_congr (μ : SubProbMeasure Ω) {f g : Ω → ℝ} (hfg : ∀ ω, f ω = g ω) :
    μ.expect f = μ.expect g := by
  have heq : f = g := funext hfg
  rw [heq]

lemma expect_map (μ : SubProbMeasure Ω) {g : Ω → Ω'} (hg : Measurable g) (f : Ω' → ℝ) :
    (μ.map g hg).expect f = μ.expect (f ∘ g) := by
  unfold expect expectApprox map
  rfl

lemma expect_indicator (μ : SubProbMeasure Ω) {s : Set Ω} [DecidablePred (· ∈ s)] :
    μ.expect (fun ω => if ω ∈ s then (1 : ℝ) else 0) = μ.prob s := by
  have hterm : ∀ m : ℕ, expectApprox μ (fun ω => if ω ∈ s then (1 : ℝ) else 0) m =
      (1 - 1 / (2 : ℝ) ^ m) * μ.prob s := by
    intro m
    unfold expectApprox
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ m) = insert (2 ^ m) (Finset.Icc (1 : ℕ) (2 ^ m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    have hnotmem : 2 ^ m ∉ Finset.Icc (1 : ℕ) (2 ^ m - 1) := by
      simp only [Finset.mem_Icc]; have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
    rw [hsplit, Finset.sum_insert hnotmem]
    have htop : {ω | ((2 ^ m : ℕ) : ℝ) / (2 : ℝ) ^ m < if ω ∈ s then (1 : ℝ) else 0} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt, Nat.cast_pow,
        Nat.cast_ofNat, div_self h2m.ne']
      split_ifs <;> norm_num
    rw [htop, μ.prob_empty, zero_add]
    have hbot : ∀ k ∈ Finset.Icc (1 : ℕ) (2 ^ m - 1),
        {ω | (k : ℝ) / (2 : ℝ) ^ m < if ω ∈ s then (1 : ℝ) else 0} = s := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2 : k < 2 ^ m := by have := (Finset.mem_Icc.mp hk).2; have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
      have hpos : (0 : ℝ) < (k : ℝ) / (2 : ℝ) ^ m := div_pos (Nat.cast_pos.mpr (by omega)) h2m
      have hlt1 : (k : ℝ) / (2 : ℝ) ^ m < 1 := (div_lt_one h2m).mpr (by exact_mod_cast hk2)
      ext ω
      simp only [Set.mem_setOf_eq]
      by_cases hω : ω ∈ s
      · simp [hω, hlt1]
      · simp [hω, not_lt.mpr hpos.le]
    rw [Finset.sum_congr rfl fun k hk => by rw [hbot k hk]]
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : 2 ^ m - 1 + 1 - 1 = 2 ^ m - 1 := by have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
    rw [hcard, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    field_simp [h2m.ne']
  have ht : Tendsto (expectApprox μ (fun ω => if ω ∈ s then (1 : ℝ) else 0)) atTop (𝓝 (μ.prob s)) := by
    refine Tendsto.congr (fun m => (hterm m).symm) ?_
    have hpow : Tendsto (fun m : ℕ => (1 / (2 : ℝ) ^ m)) atTop (𝓝 0) := by
      simpa [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).mul_const (μ.prob s)
  have hmono : Monotone (expectApprox μ (fun ω => if ω ∈ s then (1 : ℝ) else 0)) := by
    intro m n hmn
    rw [hterm m, hterm n]
    refine mul_le_mul_of_nonneg_right ?_ (μ.prob_nonneg s)
    have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hmn
    have hinv : 1 / (2 : ℝ) ^ n ≤ 1 / (2 : ℝ) ^ m := one_div_le_one_div_of_le (by positivity) hpow
    linarith
  have hbdd : BddAbove (Set.range (expectApprox μ (fun ω => if ω ∈ s then (1 : ℝ) else 0))) := by
    refine ⟨μ.prob s, ?_⟩
    rintro _ ⟨m, rfl⟩
    rw [hterm m]
    have hpos : 0 ≤ 1 / (2 : ℝ) ^ m := by positivity
    nlinarith [μ.prob_nonneg s]
  exact tendsto_nhds_unique (tendsto_atTop_ciSup hmono hbdd) ht

lemma expect_const (μ : SubProbMeasure Ω) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    μ.expect (fun _ => c) = c * μ.prob Set.univ := by
  have hterm : ∀ m : ℕ, |expectApprox μ (fun _ => c) m - c * μ.prob Set.univ| ≤
      (1 / (2 : ℝ) ^ m) * μ.prob Set.univ := by
    intro m
    unfold expectApprox
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    -- Number of k ∈ Icc 1 (2^m) with k / 2^m < c is either 0 (if c = 0) or ⌈2^m c⌉ - 1!
    let S := (Finset.Icc (1 : ℕ) (2 ^ m)).filter (fun k : ℕ => (k : ℝ) / (2 : ℝ) ^ m < c)
    have hsum : ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), μ.prob {ω : Ω | (k : ℝ) / (2 : ℝ) ^ m < c} =
        (S.card : ℝ) * μ.prob Set.univ := by
      have h1 : ∀ k ∈ Finset.Icc (1 : ℕ) (2 ^ m),
          μ.prob {ω : Ω | (k : ℝ) / (2 : ℝ) ^ m < c} =
            if (k : ℝ) / (2 : ℝ) ^ m < c then μ.prob Set.univ else 0 := fun k _ => by
        by_cases h : (k : ℝ) / (2 : ℝ) ^ m < c
        · simp [h]
        · simp [h, μ.prob_empty]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      simp [S]
    rw [hsum, ← mul_assoc]
    have hcard_bounds : c - 1 / (2 : ℝ) ^ m ≤ (S.card : ℝ) / (2 : ℝ) ^ m ∧
        (S.card : ℝ) / (2 : ℝ) ^ m ≤ c := by
      by_cases hc : c = 0
      · subst hc
        have hS0 : S = ∅ := by
          ext k; simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and, not_lt]
          intro _; exact div_nonneg (Nat.cast_nonneg k) h2m.le
        simp [hS0]
      · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
        let K := Nat.ceil (c * (2 : ℝ) ^ m) - 1
        have hK_eq : S = Finset.Icc (1 : ℕ) K := by
          ext k
          simp only [S, Finset.mem_filter, Finset.mem_Icc, K]
          constructor
          · rintro ⟨⟨hk1, _⟩, hlt⟩
            refine ⟨hk1, ?_⟩
            have hlt' : (k : ℝ) < c * (2 : ℝ) ^ m := (div_lt_iff₀ h2m).mp hlt
            have hlt_ceil : k < Nat.ceil (c * (2 : ℝ) ^ m) := Nat.lt_ceil.mpr hlt'
            omega
          · rintro ⟨hk1, hk2⟩
            have hceil_pos : 1 ≤ Nat.ceil (c * (2 : ℝ) ^ m) :=
              Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hc_pos h2m)).ne'
            have hlt_ceil : k < Nat.ceil (c * (2 : ℝ) ^ m) := by omega
            have hlt' : (k : ℝ) < c * (2 : ℝ) ^ m := Nat.lt_ceil.mp hlt_ceil
            have hle2m : k ≤ 2 ^ m := by
              have : (k : ℝ) < (2 : ℝ) ^ m := lt_of_lt_of_le hlt' (by nlinarith)
              exact_mod_cast this.le
            exact ⟨⟨hk1, hle2m⟩, (div_lt_iff₀ h2m).mpr hlt'⟩
        rw [hK_eq, Nat.card_Icc, Nat.add_sub_cancel]
        have hceil_pos : 1 ≤ Nat.ceil (c * (2 : ℝ) ^ m) :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hc_pos h2m)).ne'
        have hK_cast : (K : ℝ) = (Nat.ceil (c * (2 : ℝ) ^ m) : ℝ) - 1 := by
          simp only [K]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
        rw [hK_cast]
        have h1 : c * (2 : ℝ) ^ m ≤ (Nat.ceil (c * (2 : ℝ) ^ m) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (c * (2 : ℝ) ^ m) : ℝ) < c * (2 : ℝ) ^ m + 1 := Nat.ceil_lt_add_one (by positivity)
        constructor
        · rw [le_div_iff₀ h2m]; field_simp [h2m.ne']; linarith
        · rw [div_le_iff₀ h2m]; linarith
    have hdiff : 1 / (2 : ℝ) ^ m * (S.card : ℝ) * μ.prob Set.univ - c * μ.prob Set.univ =
        ((S.card : ℝ) / (2 : ℝ) ^ m - c) * μ.prob Set.univ := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (μ.prob_nonneg Set.univ)]
    refine mul_le_mul_of_nonneg_right ?_ (μ.prob_nonneg Set.univ)
    rw [abs_le]
    exact ⟨by linarith [hcard_bounds.1], by linarith [hcard_bounds.2]⟩
  have ht : Tendsto (expectApprox μ (fun _ => c)) atTop (𝓝 (c * μ.prob Set.univ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow : Tendsto (fun m : ℕ => (1 / (2 : ℝ) ^ m) * μ.prob Set.univ) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ => (1 / (2 : ℝ) ^ m)) atTop (𝓝 0) := by
        simpa [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
      simpa using h0.mul_const (μ.prob Set.univ)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hpow).2 ε hε)
    exact ⟨N, fun m hm => lt_of_le_of_lt (by simpa [Real.dist_eq] using hterm m) (hN m hm)⟩
  exact tendsto_nhds_unique (μ.expectApprox_tendsto measurable_const) ht

/-- Monotone Convergence Theorem for `expect` on `[0, 1]`-valued measurable functions. -/
lemma expect_mct (μ : SubProbMeasure Ω) {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hmono : ∀ ω, Monotone (fun n => f n ω))
    (hlim : ∀ ω, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n => μ.expect (f n)) atTop (𝓝 (μ.expect g)) := by
  have hmono_exp : Monotone (fun n => μ.expect (f n)) := fun i j hij =>
    μ.expect_mono (hf i) (hf j) (fun ω => hmono ω hij)
  have hle_g : ∀ n, μ.expect (f n) ≤ μ.expect g := fun n =>
    μ.expect_mono (hf n) hg (fun ω => ge_of_tendsto (hlim ω) (eventually_atTop.mpr ⟨n, fun m hm => hmono ω hm⟩))
  have hbdd : BddAbove (Set.range (fun n => μ.expect (f n))) := ⟨μ.expect g, by rintro _ ⟨n, rfl⟩; exact hle_g n⟩
  have ht := tendsto_atTop_ciSup hmono_exp hbdd
  have heq : (⨆ n, μ.expect (f n)) = μ.expect g := by
    apply le_antisymm (ciSup_le hle_g)
    refine ciSup_le fun m => ?_
    -- Show expectApprox μ g m = lim_n expectApprox μ (f n) m ≤ ⨆ n, μ.expect (f n).
    have happrox_lim : Tendsto (fun n => expectApprox μ (f n) m) atTop (𝓝 (expectApprox μ g m)) := by
      unfold expectApprox
      refine Tendsto.const_mul _ (tendsto_finset_sum (Finset.Icc (1 : ℕ) (2 ^ m)) fun k _ => ?_)
      have hunion : {ω | (k : ℝ) / (2 : ℝ) ^ m < g ω} = ⋃ n : ℕ, {ω | (k : ℝ) / (2 : ℝ) ^ m < f n ω} := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_iUnion]
        constructor
        · intro hlt
          obtain ⟨n, hn⟩ := eventually_atTop.mp ((tendsto_order.mp (hlim ω)).1 _ hlt)
          exact ⟨n, hn n le_rfl⟩
        · rintro ⟨n, hn⟩
          exact lt_of_lt_of_le hn (ge_of_tendsto (hlim ω) (eventually_atTop.mpr ⟨n, fun j hj => hmono ω hj⟩))
      rw [hunion]
      exact μ.prob_tendsto_iUnion_mono (fun n => measurable_real_iff.mp (hf n) _)
        (fun i j hij ω hω => lt_of_lt_of_le hω (hmono ω hij))
    refine le_of_tendsto happrox_lim (Eventually.of_forall fun n => ?_)
    exact le_trans (le_ciSup (μ.expectApprox_bddAbove (hf n)) m) (le_ciSup hbdd n)
  rwa [heq] at ht

/-- Dyadic step approximation `t_m(ω) = 2^{-m} ∑_{k=1}^{2^m} 1_{f(ω) > k/2^m}`. -/
noncomputable def dyadicStep (f : Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  (1 / (2 : ℝ) ^ m) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m),
    if (k : ℝ) / (2 : ℝ) ^ m < f ω then (1 : ℝ) else 0

omit [MeasurableSpace Ω] in
lemma dyadicStep_bounds {f : Ω → ℝ} {ω : Ω} (hf0 : 0 ≤ f ω) (hf1 : f ω ≤ 1) (m : ℕ) :
    f ω - 1 / (2 : ℝ) ^ m ≤ dyadicStep f m ω ∧ dyadicStep f m ω ≤ f ω := by
  unfold dyadicStep
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  let S := (Finset.Icc (1 : ℕ) (2 ^ m)).filter (fun k : ℕ => (k : ℝ) / (2 : ℝ) ^ m < f ω)
  have hsum : ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), (if (k : ℝ) / (2 : ℝ) ^ m < f ω then (1 : ℝ) else 0) =
      (S.card : ℝ) := by
    rw [← Finset.sum_filter]; simp [S]
  rw [hsum, one_div_mul_eq_div]
  by_cases h0 : f ω = 0
  · rw [h0]
    have hS0 : S = ∅ := by
      ext k; simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro _; rw [h0]; exact div_nonneg (Nat.cast_nonneg k) h2m.le
    simp [hS0]
  · have hpos : 0 < f ω := lt_of_le_of_ne hf0 (Ne.symm h0)
    let K := Nat.ceil (f ω * (2 : ℝ) ^ m) - 1
    have hceil_pos : 1 ≤ Nat.ceil (f ω * (2 : ℝ) ^ m) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hpos h2m)).ne'
    have hK_eq : S = Finset.Icc (1 : ℕ) K := by
      ext k
      simp only [S, Finset.mem_filter, Finset.mem_Icc, K]
      constructor
      · rintro ⟨⟨hk1, _⟩, hlt⟩
        exact ⟨hk1, by have := Nat.lt_ceil.mpr ((div_lt_iff₀ h2m).mp hlt); omega⟩
      · rintro ⟨hk1, hk2⟩
        have hlt' : (k : ℝ) < f ω * (2 : ℝ) ^ m := Nat.lt_ceil.mp (by omega)
        have hle2m : k ≤ 2 ^ m := by
          have : (k : ℝ) < (2 : ℝ) ^ m := lt_of_lt_of_le hlt' (by nlinarith)
          exact_mod_cast this.le
        exact ⟨⟨hk1, hle2m⟩, (div_lt_iff₀ h2m).mpr hlt'⟩
    rw [hK_eq, Nat.card_Icc, Nat.add_sub_cancel]
    have hK_cast : (K : ℝ) = (Nat.ceil (f ω * (2 : ℝ) ^ m) : ℝ) - 1 := by
      simp only [K]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    rw [hK_cast]
    have h1 : f ω * (2 : ℝ) ^ m ≤ (Nat.ceil (f ω * (2 : ℝ) ^ m) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (f ω * (2 : ℝ) ^ m) : ℝ) < f ω * (2 : ℝ) ^ m + 1 := Nat.ceil_lt_add_one (by positivity)
    constructor
    · rw [le_div_iff₀ h2m]; field_simp [h2m.ne']; linarith
    · rw [div_le_iff₀ h2m]; linarith

omit [MeasurableSpace Ω] in
lemma dyadicStep_count_eq {f : Ω → ℝ} {ω : Ω} (m : ℕ) :
    ∃ r : ℕ, r ≤ 2 ^ m ∧ dyadicStep f m ω = (r : ℝ) / (2 : ℝ) ^ m := by
  let S := (Finset.Icc (1 : ℕ) (2 ^ m)).filter (fun k : ℕ => (k : ℝ) / (2 : ℝ) ^ m < f ω)
  refine ⟨S.card, ?_, ?_⟩
  · calc S.card ≤ (Finset.Icc (1 : ℕ) (2 ^ m)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ m := by simp
  · unfold dyadicStep
    rw [← Finset.sum_filter]
    simp [S, div_eq_inv_mul]

lemma expect_add_const_le (μ : SubProbMeasure Ω) {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) {ε : ℝ} (hε : 0 ≤ ε)
    (hfg : ∀ ω, f ω ≤ g ω + ε) (_hf0 : ∀ ω, 0 ≤ f ω) (_hg0 : ∀ ω, 0 ≤ g ω)
    (_hg1 : ∀ ω, g ω ≤ 1) :
    μ.expect f ≤ μ.expect g + ε * μ.prob Set.univ := by
  have hbound : ∀ m : ℕ, expectApprox μ f m ≤
      expectApprox μ g m + (ε + 1 / (2 : ℝ) ^ m) * μ.prob Set.univ := by
    intro m
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    let L := Nat.ceil (ε * (2 : ℝ) ^ m)
    have hL_ge : ε * (2 : ℝ) ^ m ≤ (L : ℝ) := Nat.le_ceil _
    have hL_lt : (L : ℝ) < ε * (2 : ℝ) ^ m + 1 := Nat.ceil_lt_add_one (by positivity)
    unfold expectApprox
    have hsplit : ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), μ.prob {ω | (k : ℝ) / (2 : ℝ) ^ m < f ω} ≤
        (L : ℝ) * μ.prob Set.univ +
        ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), μ.prob {ω | (j : ℝ) / (2 : ℝ) ^ m < g ω} := by
      have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Icc (1 : ℕ) (2 ^ m)) (fun k => k ≤ L)
        (fun k => μ.prob {ω | (k : ℝ) / (2 : ℝ) ^ m < f ω})).symm
      rw [hpart]
      refine add_le_add ?_ ?_
      · calc ∑ k ∈ (Finset.Icc (1 : ℕ) (2 ^ m)).filter (· ≤ L), μ.prob {ω | (k : ℝ) / (2 : ℝ) ^ m < f ω}
            ≤ ∑ _k ∈ (Finset.Icc (1 : ℕ) (2 ^ m)).filter (· ≤ L), μ.prob Set.univ :=
              Finset.sum_le_sum fun k _ => μ.prob_le_univ (measurable_real_iff.mp hf _)
          _ = (((Finset.Icc (1 : ℕ) (2 ^ m)).filter (· ≤ L)).card : ℝ) * μ.prob Set.univ := by simp
          _ ≤ (L : ℝ) * μ.prob Set.univ := by
              refine mul_le_mul_of_nonneg_right ?_ (μ.prob_nonneg Set.univ)
              have hsub : (Finset.Icc (1 : ℕ) (2 ^ m)).filter (· ≤ L) ⊆ Finset.Icc (1 : ℕ) L := fun k hk => by
                have := Finset.mem_filter.mp hk
                exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp this.1).1, this.2⟩
              exact_mod_cast le_trans (Finset.card_le_card hsub) (by simp)
      · let T := (Finset.Icc (1 : ℕ) (2 ^ m)).filter (fun k => ¬ k ≤ L)
        have hstep1 : ∑ k ∈ T, μ.prob {ω | (k : ℝ) / (2 : ℝ) ^ m < f ω} ≤
            ∑ k ∈ T, μ.prob {ω | ((k - L : ℕ) : ℝ) / (2 : ℝ) ^ m < g ω} := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := Finset.mem_filter.mp hk
          have hL_lt_k : L < k := by omega
          refine μ.prob_mono (measurable_real_iff.mp hf _) (measurable_real_iff.mp hg _) fun ω hω => ?_
          have hω' : (k : ℝ) / (2 : ℝ) ^ m < f ω := hω
          have hcast : ((k - L : ℕ) : ℝ) = (k : ℝ) - (L : ℝ) := Nat.cast_sub hL_lt_k.le
          change ((k - L : ℕ) : ℝ) / (2 : ℝ) ^ m < g ω
          rw [hcast, sub_div]
          have hεL : ε ≤ (L : ℝ) / (2 : ℝ) ^ m := (le_div_iff₀ h2m).mpr hL_ge
          linarith [hfg ω]
        have hstep2 : ∑ k ∈ T, μ.prob {ω | ((k - L : ℕ) : ℝ) / (2 : ℝ) ^ m < g ω} =
            ∑ j ∈ T.image (fun k => k - L), μ.prob {ω | (j : ℝ) / (2 : ℝ) ^ m < g ω} := by
          rw [Finset.sum_image]
          intro a ha b hb h
          dsimp only at h
          have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
          have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
          omega
        have hsub_img : T.image (fun k => k - L) ⊆ Finset.Icc (1 : ℕ) (2 ^ m) := by
          intro j hj
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
          have hk1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
          have hk2 := (Finset.mem_filter.mp hk).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact le_trans hstep1 (hstep2.trans_le
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ => μ.prob_nonneg _))
    calc (1 / (2 : ℝ) ^ m) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), μ.prob {ω | (k : ℝ) / (2 : ℝ) ^ m < f ω}
        ≤ (1 / (2 : ℝ) ^ m) * ((L : ℝ) * μ.prob Set.univ +
            ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), μ.prob {ω | (j : ℝ) / (2 : ℝ) ^ m < g ω}) :=
          mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ = ((L : ℝ) / (2 : ℝ) ^ m) * μ.prob Set.univ + expectApprox μ g m := by
          unfold expectApprox; ring
      _ ≤ (ε + 1 / (2 : ℝ) ^ m) * μ.prob Set.univ + expectApprox μ g m := by
          have hL_div : (L : ℝ) / (2 : ℝ) ^ m ≤ ε + 1 / (2 : ℝ) ^ m := by
            rw [div_le_iff₀ h2m]; field_simp [h2m.ne']; linarith
          have hmul := mul_le_mul_of_nonneg_right hL_div (μ.prob_nonneg Set.univ)
          linarith
      _ = expectApprox μ g m + (ε + 1 / (2 : ℝ) ^ m) * μ.prob Set.univ := by ring
  have ht1 := μ.expectApprox_tendsto hf
  have ht2 : Tendsto (fun m : ℕ => expectApprox μ g m + (ε + 1 / (2 : ℝ) ^ m) * μ.prob Set.univ)
      atTop (𝓝 (μ.expect g + ε * μ.prob Set.univ)) := by
    have hpow : Tendsto (fun m : ℕ => (1 / (2 : ℝ) ^ m)) atTop (𝓝 0) := by
      simpa [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
    have h2 : Tendsto (fun m : ℕ => (ε + 1 / (2 : ℝ) ^ m) * μ.prob Set.univ) atTop (𝓝 (ε * μ.prob Set.univ)) := by
      simpa using ((tendsto_const_nhds (x := ε)).add hpow).mul_const (μ.prob Set.univ)
    exact (μ.expectApprox_tendsto hg).add h2
  exact le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall hbound)

/-- Exact finite-valued expectation formula: if `h` takes values in `{r / N | r ∈ range (N + 1)}`,
then `expect μ h = ∑ r ∈ range (N + 1), (r / N) * μ {h = r / N}`. -/
lemma expect_fin_dyadic (μ : SubProbMeasure Ω) {h : Ω → ℝ} (hh : Measurable h) (m : ℕ)
    (hval : ∀ ω, ∃ r : ℕ, r ≤ 2 ^ m ∧ h ω = (r : ℝ) / (2 : ℝ) ^ m) :
    μ.expect h = ∑ r ∈ Finset.range (2 ^ m + 1),
      ((r : ℝ) / (2 : ℝ) ^ m) * μ.prob {ω | h ω = (r : ℝ) / (2 : ℝ) ^ m} := by
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  let S := ∑ r ∈ Finset.range (2 ^ m + 1),
    ((r : ℝ) / (2 : ℝ) ^ m) * μ.prob {ω | h ω = (r : ℝ) / (2 : ℝ) ^ m}
  let B := ∑ r ∈ Finset.range (2 ^ m + 1),
    (if 1 ≤ r then (1 : ℝ) else 0) * μ.prob {ω | h ω = (r : ℝ) / (2 : ℝ) ^ m}
  have hcalc : ∀ d : ℕ, expectApprox μ h (m + d) = S - (1 / (2 : ℝ) ^ (m + d)) * B := by
    intro d
    unfold expectApprox
    have hlevel : ∀ r : ℕ, MeasurableSet {ω | h ω = (r : ℝ) / (2 : ℝ) ^ m} := fun r =>
      hh (measurableSet_singleton_real _)
    have hdisj : ((Finset.range (2 ^ m + 1) : Set ℕ)).PairwiseDisjoint
        (fun r => {ω | h ω = (r : ℝ) / (2 : ℝ) ^ m}) := by
      intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro ω h1 h2
      have hcast : ((r₁ : ℝ) / (2 : ℝ) ^ m) = ((r₂ : ℝ) / (2 : ℝ) ^ m) := h1.symm.trans h2
      have hreq : (r₁ : ℝ) = (r₂ : ℝ) := by
        have := congrArg (· * (2 : ℝ) ^ m) hcast
        simpa [div_mul_cancel₀ _ h2m.ne'] using this
      exact hne (Nat.cast_injective hreq)
    have hprob_k : ∀ k ∈ Finset.Icc (1 : ℕ) (2 ^ (m + d)),
        μ.prob {ω | (k : ℝ) / (2 : ℝ) ^ (m + d) < h ω} =
          ∑ r ∈ Finset.range (2 ^ m + 1),
            if k < r * 2 ^ d then μ.prob {ω | h ω = (r : ℝ) / (2 : ℝ) ^ m} else 0 := by
      intro k _
      let R := (Finset.range (2 ^ m + 1)).filter (fun r => k < r * 2 ^ d)
      have hset : {ω | (k : ℝ) / (2 : ℝ) ^ (m + d) < h ω} =
          ⋃ r ∈ R, {ω | h ω = (r : ℝ) / (2 : ℝ) ^ m} := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, R, Finset.mem_filter, Finset.mem_range]
        obtain ⟨r, hr_le, hr_eq⟩ := hval ω
        constructor
        · intro hlt
          refine ⟨r, ⟨by omega, ?_⟩, hr_eq⟩
          rw [hr_eq, pow_add, div_lt_div_iff₀ (by positivity) h2m] at hlt
          have hlt' : (k : ℝ) < (r : ℝ) * (2 : ℝ) ^ d := by
            have hmul : (k : ℝ) * (2 : ℝ) ^ m < ((r : ℝ) * (2 : ℝ) ^ d) * (2 : ℝ) ^ m := by linarith
            exact lt_of_mul_lt_mul_right hmul h2m.le
          exact_mod_cast hlt'
        · rintro ⟨r', ⟨_, hkr'⟩, hreq⟩
          rw [hreq, pow_add, div_lt_div_iff₀ (by positivity) h2m]
          have hkr'' : (k : ℝ) < (r' : ℝ) * (2 : ℝ) ^ d := by exact_mod_cast hkr'
          have hmul : (k : ℝ) * (2 : ℝ) ^ m < ((r' : ℝ) * (2 : ℝ) ^ d) * (2 : ℝ) ^ m :=
            mul_lt_mul_of_pos_right hkr'' h2m
          linarith
      rw [hset, μ.prob_finset_biUnion R (fun r _ => hlevel r)
        (hdisj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))), Finset.sum_filter]
    rw [Finset.sum_congr rfl hprob_k, Finset.sum_comm]
    have hinner : ∀ r ∈ Finset.range (2 ^ m + 1),
        ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ (m + d)),
          (if k < r * 2 ^ d then μ.prob {ω | h ω = (r : ℝ) / (2 : ℝ) ^ m} else 0) =
        ((r : ℝ) * (2 : ℝ) ^ d - if 1 ≤ r then (1 : ℝ) else 0) *
          μ.prob {ω | h ω = (r : ℝ) / (2 : ℝ) ^ m} := by
      intro r hr
      have hr_le : r ≤ 2 ^ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      by_cases hr0 : r = 0
      · subst hr0
        simp
      · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
        have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        have hr2d_le : r * 2 ^ d ≤ 2 ^ (m + d) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hr_le
        have hfilt : (Finset.Icc (1 : ℕ) (2 ^ (m + d))).filter (fun k => k < r * 2 ^ d) =
            Finset.Icc (1 : ℕ) (r * 2 ^ d - 1) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
          have : 1 ≤ r * 2 ^ d := Nat.mul_pos hr1 h2d
          omega
        rw [hfilt, Nat.card_Icc, Nat.add_sub_cancel, if_pos hr1]
        have : 1 ≤ r * 2 ^ d := Nat.mul_pos hr1 h2d
        rw [Nat.cast_sub this, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [Finset.sum_congr rfl hinner]
    have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]
    have hA : (1 / (2 : ℝ) ^ (m + d)) * ∑ r ∈ Finset.range (2 ^ m + 1),
        (r : ℝ) * (2 : ℝ) ^ d * μ.prob {ω | h ω = (r : ℝ) / (2 : ℝ) ^ m} = S := by
      simp only [S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pow_add]; field_simp [h2m.ne', h2d.ne']
    rw [hA]
  have ht1 : Tendsto (fun d => expectApprox μ h (m + d)) atTop (𝓝 (μ.expect h)) := by
    have hshift : Tendsto (fun d : ℕ => m + d) atTop atTop := by
      simpa [Nat.add_comm] using tendsto_add_atTop_nat m
    exact (μ.expectApprox_tendsto hh).comp hshift
  have ht2 : Tendsto (fun d => S - (1 / (2 : ℝ) ^ (m + d)) * B) atTop (𝓝 S) := by
    have hpow : Tendsto (fun d : ℕ => (1 / (2 : ℝ) ^ (m + d))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ => (1 / (2 : ℝ) ^ k)) atTop (𝓝 0) := by
        simpa [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
      have hshift : Tendsto (fun d : ℕ => m + d) atTop atTop := by
        simpa [Nat.add_comm] using tendsto_add_atTop_nat m
      exact h0.comp hshift
    simpa using (tendsto_const_nhds (x := S)).sub (hpow.mul_const B)
  exact tendsto_nhds_unique ht1 (ht2.congr fun d => (hcalc d).symm)

lemma dyadicStep_measurable {f : Ω → ℝ} (hf : Measurable f) (m : ℕ) :
    Measurable (dyadicStep f m) := by
  unfold dyadicStep
  refine measurable_const_mul_real _ (measurable_finset_sum_real (Finset.Icc (1 : ℕ) (2 ^ m)) fun k _ => ?_)
  exact measurable_ite_real (measurable_real_iff.mp hf _) measurable_const measurable_const

/-- Finite additivity of `expect` on `[0, 1]`-valued measurable functions with `f + g ≤ 1`. -/
lemma expect_add_fun (μ : SubProbMeasure Ω) {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω) (hfg1 : ∀ ω, f ω + g ω ≤ 1) :
    μ.expect (fun ω => f ω + g ω) = μ.expect f + μ.expect g := by
  have hf1 : ∀ ω, f ω ≤ 1 := fun ω => by linarith [hg0 ω, hfg1 ω]
  have hg1 : ∀ ω, g ω ≤ 1 := fun ω => by linarith [hf0 ω, hfg1 ω]
  -- For every m, dyadicStep f m + dyadicStep g m takes values in {r / 2^m | r ≤ 2^m},
  -- and its expectation equals expect (dyadicStep f m) + expect (dyadicStep g m)!
  have hstep_add : ∀ m : ℕ,
      μ.expect (fun ω => dyadicStep f m ω + dyadicStep g m ω) =
        μ.expect (dyadicStep f m) + μ.expect (dyadicStep g m) := by
    intro m
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    let F := dyadicStep f m
    let G := dyadicStep g m
    have hFm : Measurable F := dyadicStep_measurable hf m
    have hGm : Measurable G := dyadicStep_measurable hg m
    have hFval : ∀ ω, ∃ r : ℕ, r ≤ 2 ^ m ∧ F ω = (r : ℝ) / (2 : ℝ) ^ m := fun ω => dyadicStep_count_eq m
    have hGval : ∀ ω, ∃ r : ℕ, r ≤ 2 ^ m ∧ G ω = (r : ℝ) / (2 : ℝ) ^ m := fun ω => dyadicStep_count_eq m
    have hFGval : ∀ ω, ∃ r : ℕ, r ≤ 2 ^ m ∧ F ω + G ω = (r : ℝ) / (2 : ℝ) ^ m := fun ω => by
      obtain ⟨r₁, _, hr₁⟩ := hFval ω
      obtain ⟨r₂, _, hr₂⟩ := hGval ω
      have hsum_le : F ω + G ω ≤ 1 :=
        le_trans (add_le_add (dyadicStep_bounds (hf0 ω) (hf1 ω) m).2
          (dyadicStep_bounds (hg0 ω) (hg1 ω) m).2) (hfg1 ω)
      have hle2m : r₁ + r₂ ≤ 2 ^ m := by
        rw [hr₁, hr₂, ← add_div, div_le_one h2m] at hsum_le
        have hcast : ((r₁ + r₂ : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast hcast
      exact ⟨r₁ + r₂, hle2m, by rw [hr₁, hr₂, ← add_div]; push_cast; rfl⟩
    rw [μ.expect_fin_dyadic (measurable_add_real hFm hGm) m hFGval,
      μ.expect_fin_dyadic hFm m hFval, μ.expect_fin_dyadic hGm m hGval]
    let A : ℕ → ℕ → Set Ω := fun r₁ r₂ =>
      {ω | F ω = (r₁ : ℝ) / (2 : ℝ) ^ m} ∩ {ω | G ω = (r₂ : ℝ) / (2 : ℝ) ^ m}
    have hA_meas : ∀ r₁ r₂, MeasurableSet (A r₁ r₂) := fun r₁ r₂ =>
      (hFm (measurableSet_singleton_real _)).inter (hGm (measurableSet_singleton_real _))
    -- Express each single-variable level set as a disjoint union of A r₁ r₂!
    have hF_split : ∀ r₁ ∈ Finset.range (2 ^ m + 1),
        μ.prob {ω | F ω = (r₁ : ℝ) / (2 : ℝ) ^ m} =
          ∑ r₂ ∈ Finset.range (2 ^ m + 1), μ.prob (A r₁ r₂) := by
      intro r₁ _
      have hunion : {ω | F ω = (r₁ : ℝ) / (2 : ℝ) ^ m} =
          ⋃ r₂ ∈ Finset.range (2 ^ m + 1), A r₁ r₂ := by
        ext ω; simp only [Set.mem_setOf_eq, Set.mem_iUnion, A, Set.mem_inter_iff, Finset.mem_range]
        constructor
        · intro h1; obtain ⟨r₂, hr₂, h2⟩ := hGval ω; exact ⟨r₂, by omega, h1, h2⟩
        · rintro ⟨_, _, h1, _⟩; exact h1
      rw [hunion]
      refine μ.prob_finset_biUnion _ (fun r₂ _ => hA_meas r₁ r₂) ?_
      intro a _ b _ hab
      change Disjoint _ _
      rw [Set.disjoint_left]; rintro ω ⟨_, ha⟩ ⟨_, hb⟩
      have heq : ((a : ℝ) / (2 : ℝ) ^ m) = ((b : ℝ) / (2 : ℝ) ^ m) := ha.symm.trans hb
      have hcast : (a : ℝ) = (b : ℝ) := by
        have := congrArg (· * (2 : ℝ) ^ m) heq
        simpa [div_mul_cancel₀ _ h2m.ne'] using this
      exact hab (Nat.cast_injective hcast)
    have hG_split : ∀ r₂ ∈ Finset.range (2 ^ m + 1),
        μ.prob {ω | G ω = (r₂ : ℝ) / (2 : ℝ) ^ m} =
          ∑ r₁ ∈ Finset.range (2 ^ m + 1), μ.prob (A r₁ r₂) := by
      intro r₂ _
      have hunion : {ω | G ω = (r₂ : ℝ) / (2 : ℝ) ^ m} =
          ⋃ r₁ ∈ Finset.range (2 ^ m + 1), A r₁ r₂ := by
        ext ω; simp only [Set.mem_setOf_eq, Set.mem_iUnion, A, Set.mem_inter_iff, Finset.mem_range]
        constructor
        · intro h2; obtain ⟨r₁, hr₁, h1⟩ := hFval ω; exact ⟨r₁, by omega, h1, h2⟩
        · rintro ⟨_, _, _, h2⟩; exact h2
      rw [hunion]
      refine μ.prob_finset_biUnion _ (fun r₁ _ => hA_meas r₁ r₂) ?_
      intro a _ b _ hab
      change Disjoint _ _
      rw [Set.disjoint_left]; rintro ω ⟨ha, _⟩ ⟨hb, _⟩
      have heq : ((a : ℝ) / (2 : ℝ) ^ m) = ((b : ℝ) / (2 : ℝ) ^ m) := ha.symm.trans hb
      have hcast : (a : ℝ) = (b : ℝ) := by
        have := congrArg (· * (2 : ℝ) ^ m) heq
        simpa [div_mul_cancel₀ _ h2m.ne'] using this
      exact hab (Nat.cast_injective hcast)
    have hFG_split : ∀ r ∈ Finset.range (2 ^ m + 1),
        μ.prob {ω | F ω + G ω = (r : ℝ) / (2 : ℝ) ^ m} =
          ∑ p ∈ (Finset.range (2 ^ m + 1) ×ˢ Finset.range (2 ^ m + 1)).filter (fun p => p.1 + p.2 = r),
            μ.prob (A p.1 p.2) := by
      intro r _
      let P := (Finset.range (2 ^ m + 1) ×ˢ Finset.range (2 ^ m + 1)).filter (fun p => p.1 + p.2 = r)
      have hunion : {ω | F ω + G ω = (r : ℝ) / (2 : ℝ) ^ m} = ⋃ p ∈ P, A p.1 p.2 := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, P, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range, A, Set.mem_inter_iff]
        constructor
        · intro hsum
          obtain ⟨r₁, hr₁, h1⟩ := hFval ω
          obtain ⟨r₂, hr₂, h2⟩ := hGval ω
          refine ⟨(r₁, r₂), ⟨⟨by omega, by omega⟩, ?_⟩, h1, h2⟩
          rw [h1, h2, ← add_div] at hsum
          have hcast : (r₁ : ℝ) + (r₂ : ℝ) = (r : ℝ) := by
            have := congrArg (· * (2 : ℝ) ^ m) hsum
            simpa [div_mul_cancel₀ _ h2m.ne'] using this
          exact_mod_cast hcast
        · rintro ⟨⟨r₁, r₂⟩, ⟨_, hadd⟩, h1, h2⟩
          rw [h1, h2, ← add_div, ← hadd]; push_cast; rfl
      rw [hunion]
      refine μ.prob_finset_biUnion P (fun p _ => hA_meas p.1 p.2) ?_
      intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Set.disjoint_left]; rintro ω ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
      have heq1 : (p₁.1 : ℝ) = (p₂.1 : ℝ) := by
        have := congrArg (· * (2 : ℝ) ^ m) (h1a.symm.trans h2a)
        simpa [div_mul_cancel₀ _ h2m.ne'] using this
      have heq2 : (p₁.2 : ℝ) = (p₂.2 : ℝ) := by
        have := congrArg (· * (2 : ℝ) ^ m) (h1b.symm.trans h2b)
        simpa [div_mul_cancel₀ _ h2m.ne'] using this
      exact hne (Prod.ext (Nat.cast_injective heq1) (Nat.cast_injective heq2))
    have hA_zero : ∀ r₁ ∈ Finset.range (2 ^ m + 1), ∀ r₂ ∈ Finset.range (2 ^ m + 1),
        2 ^ m < r₁ + r₂ → μ.prob (A r₁ r₂) = 0 := by
      intro r₁ _ r₂ _ hgt
      have hemp : A r₁ r₂ = ∅ := by
        ext ω; simp only [A, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩
        have hsum_le : F ω + G ω ≤ 1 :=
          le_trans (add_le_add (dyadicStep_bounds (hf0 ω) (hf1 ω) m).2
            (dyadicStep_bounds (hg0 ω) (hg1 ω) m).2) (hfg1 ω)
        rw [h1, h2, ← add_div, div_le_one h2m] at hsum_le
        have : r₁ + r₂ ≤ 2 ^ m := by exact_mod_cast (by push_cast; linarith : ((r₁ + r₂ : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ))
        omega
      rw [hemp, μ.prob_empty]
    -- Now both sides equal ∑_{r₁} ∑_{r₂} ((r₁ + r₂) / 2^m) * μ.prob (A r₁ r₂)!
    have hLHS : ∑ r ∈ Finset.range (2 ^ m + 1),
        ((r : ℝ) / (2 : ℝ) ^ m) * μ.prob {ω | F ω + G ω = (r : ℝ) / (2 : ℝ) ^ m} =
        ∑ p ∈ Finset.range (2 ^ m + 1) ×ˢ Finset.range (2 ^ m + 1),
          (((p.1 : ℝ) + (p.2 : ℝ)) / (2 : ℝ) ^ m) * μ.prob (A p.1 p.2) := by
      calc ∑ r ∈ Finset.range (2 ^ m + 1),
            ((r : ℝ) / (2 : ℝ) ^ m) * μ.prob {ω | F ω + G ω = (r : ℝ) / (2 : ℝ) ^ m}
          = ∑ r ∈ Finset.range (2 ^ m + 1),
              ∑ p ∈ (Finset.range (2 ^ m + 1) ×ˢ Finset.range (2 ^ m + 1)).filter (fun p => p.1 + p.2 = r),
                (((p.1 : ℝ) + (p.2 : ℝ)) / (2 : ℝ) ^ m) * μ.prob (A p.1 p.2) := by
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [hFG_split r hr, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hpr : p.1 + p.2 = r := (Finset.mem_filter.mp hp).2
            rw [← hpr]; push_cast; rfl
        _ = ∑ p ∈ (Finset.range (2 ^ m + 1) ×ˢ Finset.range (2 ^ m + 1)).filter (fun p => p.1 + p.2 ≤ 2 ^ m),
              (((p.1 : ℝ) + (p.2 : ℝ)) / (2 : ℝ) ^ m) * μ.prob (A p.1 p.2) := by
            rw [← Finset.sum_biUnion]
            · congr 1; ext p
              simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_product]
              constructor
              · rintro ⟨r, hr, hp, hpr⟩; exact ⟨hp, by omega⟩
              · rintro ⟨hp, hle⟩; exact ⟨p.1 + p.2, by omega, hp, rfl⟩
            · intro r₁ _ r₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]; intro p hp1 hp2
              exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
        _ = ∑ p ∈ Finset.range (2 ^ m + 1) ×ˢ Finset.range (2 ^ m + 1),
              (((p.1 : ℝ) + (p.2 : ℝ)) / (2 : ℝ) ^ m) * μ.prob (A p.1 p.2) := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hpnot => ?_
            have hgt : 2 ^ m < p.1 + p.2 := by
              have := Finset.mem_filter.not.mp hpnot
              push_neg at this; exact this hp
            obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
            rw [hA_zero p.1 hp1 p.2 hp2 hgt, mul_zero]
    rw [hLHS, Finset.sum_product]
    simp_rw [add_div, add_mul, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
      rw [hF_split r₁ hr₁, Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
      rw [hG_split r₂ hr₂, Finset.mul_sum]
  -- Sandwich f + g between dyadicStep f m + dyadicStep g m and dyadicStep f m + dyadicStep g m + 2/2^m!
  have hclose : ∀ m : ℕ,
      |μ.expect (fun ω => f ω + g ω) - (μ.expect f + μ.expect g)| ≤
        (4 / (2 : ℝ) ^ m) * μ.prob Set.univ := by
    intro m
    have hFm := dyadicStep_measurable hf m
    have hGm := dyadicStep_measurable hg m
    have hF0 : ∀ ω, 0 ≤ dyadicStep f m ω := fun ω => by
      obtain ⟨r, _, hr⟩ := dyadicStep_count_eq (f := f) (ω := ω) m; rw [hr]; positivity
    have hG0 : ∀ ω, 0 ≤ dyadicStep g m ω := fun ω => by
      obtain ⟨r, _, hr⟩ := dyadicStep_count_eq (f := g) (ω := ω) m; rw [hr]; positivity
    have hF1 : ∀ ω, dyadicStep f m ω ≤ 1 := fun ω => le_trans (dyadicStep_bounds (hf0 ω) (hf1 ω) m).2 (hf1 ω)
    have hG1 : ∀ ω, dyadicStep g m ω ≤ 1 := fun ω => le_trans (dyadicStep_bounds (hg0 ω) (hg1 ω) m).2 (hg1 ω)
    have hFG1 : ∀ ω, dyadicStep f m ω + dyadicStep g m ω ≤ 1 := fun ω =>
      le_trans (add_le_add (dyadicStep_bounds (hf0 ω) (hf1 ω) m).2 (dyadicStep_bounds (hg0 ω) (hg1 ω) m).2) (hfg1 ω)
    have h1 : μ.expect (dyadicStep f m) ≤ μ.expect f :=
      μ.expect_mono hFm hf fun ω => (dyadicStep_bounds (hf0 ω) (hf1 ω) m).2
    have h2 : μ.expect f ≤ μ.expect (dyadicStep f m) + (1 / (2 : ℝ) ^ m) * μ.prob Set.univ :=
      μ.expect_add_const_le hf hFm (by positivity) (fun ω => by linarith [(dyadicStep_bounds (hf0 ω) (hf1 ω) m).1])
        hf0 hF0 hF1
    have h3 : μ.expect (dyadicStep g m) ≤ μ.expect g :=
      μ.expect_mono hGm hg fun ω => (dyadicStep_bounds (hg0 ω) (hg1 ω) m).2
    have h4 : μ.expect g ≤ μ.expect (dyadicStep g m) + (1 / (2 : ℝ) ^ m) * μ.prob Set.univ :=
      μ.expect_add_const_le hg hGm (by positivity) (fun ω => by linarith [(dyadicStep_bounds (hg0 ω) (hg1 ω) m).1])
        hg0 hG0 hG1
    have h5 : μ.expect (fun ω => dyadicStep f m ω + dyadicStep g m ω) ≤ μ.expect (fun ω => f ω + g ω) :=
      μ.expect_mono (measurable_add_real hFm hGm) (measurable_add_real hf hg) fun ω =>
        add_le_add (dyadicStep_bounds (hf0 ω) (hf1 ω) m).2 (dyadicStep_bounds (hg0 ω) (hg1 ω) m).2
    have h6 : μ.expect (fun ω => f ω + g ω) ≤
        μ.expect (fun ω => dyadicStep f m ω + dyadicStep g m ω) + (2 / (2 : ℝ) ^ m) * μ.prob Set.univ :=
      μ.expect_add_const_le (measurable_add_real hf hg) (measurable_add_real hFm hGm) (by positivity)
        (fun ω => by
          have hb1 := (dyadicStep_bounds (hf0 ω) (hf1 ω) m).1
          have hb2 := (dyadicStep_bounds (hg0 ω) (hg1 ω) m).1
          have h2eq : (2 : ℝ) / (2 : ℝ) ^ m = 1 / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ m := by ring
          linarith)
        (fun ω => add_nonneg (hf0 ω) (hg0 ω)) (fun ω => add_nonneg (hF0 ω) (hG0 ω)) hFG1
    rw [hstep_add m] at h5 h6
    rw [abs_le]
    have hpu : 0 ≤ μ.prob Set.univ := μ.prob_nonneg Set.univ
    have hinv_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ m := by positivity
    have h4' : (4 / (2 : ℝ) ^ m) * μ.prob Set.univ = 4 * ((1 / (2 : ℝ) ^ m) * μ.prob Set.univ) := by ring
    have h2' : (2 / (2 : ℝ) ^ m) * μ.prob Set.univ = 2 * ((1 / (2 : ℝ) ^ m) * μ.prob Set.univ) := by ring
    have hnn : 0 ≤ (1 / (2 : ℝ) ^ m) * μ.prob Set.univ := mul_nonneg hinv_pos.le hpu
    constructor <;> linarith only [h1, h2, h3, h4, h4', h5, h6, h2', hnn]
  have hzero : |μ.expect (fun ω => f ω + g ω) - (μ.expect f + μ.expect g)| ≤ 0 := by
    have ht : Tendsto (fun m : ℕ => (4 / (2 : ℝ) ^ m) * μ.prob Set.univ) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ => (1 / (2 : ℝ) ^ m)) atTop (𝓝 0) := by
        simpa [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
      simpa [div_eq_mul_inv] using (h0.const_mul 4).mul_const (μ.prob Set.univ)
    exact ge_of_tendsto ht (Eventually.of_forall hclose)
  have heq0 : |μ.expect (fun ω => f ω + g ω) - (μ.expect f + μ.expect g)| = 0 :=
    le_antisymm hzero (abs_nonneg _)
  linarith [abs_eq_zero.mp heq0]

lemma expect_finset_sum_fun (μ : SubProbMeasure Ω) {ι : Type*} (I : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ I, Measurable (f i))
    (hf0 : ∀ i ∈ I, ∀ ω, 0 ≤ f i ω) (hsum1 : ∀ ω, ∑ i ∈ I, f i ω ≤ 1) :
    μ.expect (fun ω => ∑ i ∈ I, f i ω) = ∑ i ∈ I, μ.expect (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using μ.expect_const (c := 0) le_rfl zero_le_one
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : Measurable (fun ω => ∑ i ∈ s, f i ω) :=
      measurable_finset_sum_real s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfa0 : ∀ ω, 0 ≤ f a ω := hf0 a (Finset.mem_insert_self a s)
    have hfs0 : ∀ ω, 0 ≤ ∑ i ∈ s, f i ω := fun ω =>
      Finset.sum_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi) ω
    have hsum1' : ∀ ω, f a ω + ∑ i ∈ s, f i ω ≤ 1 := fun ω => by
      simpa [Finset.sum_insert ha] using hsum1 ω
    rw [μ.expect_add_fun hfa hfs hfa0 hfs0 hsum1',
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
        (fun ω => by linarith [hfa0 ω, hsum1' ω])]

lemma expect_const_mul_fun (μ : SubProbMeasure Ω) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {f : Ω → ℝ} (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∀ ω, f ω ≤ 1) :
    μ.expect (fun ω => c * f ω) = c * μ.expect f := by
  -- First prove for dyadic rationals k / 2^n by induction/sum, then sandwich c between k/2^n and (k+1)/2^n!
  have hdiv_pow2 : ∀ (n : ℕ) (g : Ω → ℝ), Measurable g → (∀ ω, 0 ≤ g ω) → (∀ ω, g ω ≤ 1) →
      μ.expect (fun ω => (1 / (2 : ℝ) ^ n) * g ω) = (1 / (2 : ℝ) ^ n) * μ.expect g := by
    intro n
    induction n with
    | zero => intro g _ _ _; simp
    | succ n ih =>
      intro g hg hg0 hg1
      have hhalf : μ.expect (fun ω => (1 / 2 : ℝ) * g ω) = (1 / 2 : ℝ) * μ.expect g := by
        have hadd := μ.expect_add_fun (measurable_const_mul_real (1 / 2) hg)
          (measurable_const_mul_real (1 / 2) hg)
          (fun ω => by linarith [hg0 ω]) (fun ω => by linarith [hg0 ω])
          (fun ω => by linarith [hg1 ω])
        have heq : (fun ω => (1 / 2 : ℝ) * g ω + (1 / 2 : ℝ) * g ω) = g := by ext ω; ring
        rw [heq] at hadd
        linarith
      have heq2 : (fun ω => (1 / (2 : ℝ) ^ (n + 1)) * g ω) =
          fun ω => (1 / (2 : ℝ) ^ n) * ((1 / 2 : ℝ) * g ω) := by
        ext ω; rw [pow_succ]; ring
      rw [heq2, ih _ (measurable_const_mul_real (1 / 2) hg) (fun ω => by linarith [hg0 ω])
        (fun ω => by linarith [hg1 ω]), hhalf, pow_succ]
      ring
  have hdyad : ∀ (n k : ℕ), k ≤ 2 ^ n →
      μ.expect (fun ω => ((k : ℝ) / (2 : ℝ) ^ n) * f ω) = ((k : ℝ) / (2 : ℝ) ^ n) * μ.expect f := by
    intro n k hk
    have hsum_eq : (fun ω => ((k : ℝ) / (2 : ℝ) ^ n) * f ω) =
        fun ω => ∑ _i ∈ Finset.range k, (1 / (2 : ℝ) ^ n) * f ω := by
      ext ω; simp [div_eq_mul_inv]; ring
    rw [hsum_eq, μ.expect_finset_sum_fun (Finset.range k)
      (fun _ _ => measurable_const_mul_real _ hf)
      (fun _ _ ω => mul_nonneg (by positivity) (hf0 ω))
      (fun ω => by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hk_le : (k : ℝ) / (2 : ℝ) ^ n ≤ 1 := (div_le_one h2n).mpr (by exact_mod_cast hk)
        calc (k : ℝ) * (1 / (2 : ℝ) ^ n * f ω) = ((k : ℝ) / (2 : ℝ) ^ n) * f ω := by ring
          _ ≤ 1 * 1 := mul_le_mul hk_le (hf1 ω) (hf0 ω) zero_le_one
          _ = 1 := one_mul 1)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hdiv_pow2 n f hf hf0 hf1]
    ring
  -- Sandwich c between ⌊c * 2^n⌋ / 2^n and (⌊c * 2^n⌋ + 1) / 2^n!
  have hclose : ∀ n : ℕ, |μ.expect (fun ω => c * f ω) - c * μ.expect f| ≤ (1 / (2 : ℝ) ^ n) * μ.prob Set.univ := by
    intro n
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    let k := Nat.floor (c * (2 : ℝ) ^ n)
    have hk_le : k ≤ 2 ^ n := by
      have h1 : (k : ℝ) ≤ c * (2 : ℝ) ^ n := Nat.floor_le (by positivity)
      have h2 : c * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hc1 h2n.le
      have h3 : (k : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h3
    have hk_low : (k : ℝ) / (2 : ℝ) ^ n ≤ c := (div_le_iff₀ h2n).mpr (Nat.floor_le (by positivity))
    have hk_high : c ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ n := by
      rw [le_div_iff₀ h2n]; exact le_of_lt (Nat.lt_floor_add_one _)
    have hlow_exp : ((k : ℝ) / (2 : ℝ) ^ n) * μ.expect f ≤ μ.expect (fun ω => c * f ω) := by
      rw [← hdyad n k hk_le]
      exact μ.expect_mono (measurable_const_mul_real _ hf) (measurable_const_mul_real _ hf)
        (fun ω => mul_le_mul_of_nonneg_right hk_low (hf0 ω))
    have hhigh_exp : μ.expect (fun ω => c * f ω) ≤
        ((k : ℝ) / (2 : ℝ) ^ n) * μ.expect f + (1 / (2 : ℝ) ^ n) * μ.prob Set.univ := by
      rw [← hdyad n k hk_le]
      refine μ.expect_add_const_le (measurable_const_mul_real _ hf) (measurable_const_mul_real _ hf)
        (by positivity) (fun ω => ?_) (fun ω => mul_nonneg hc0 (hf0 ω))
        (fun ω => mul_nonneg (by positivity) (hf0 ω))
        (fun ω => by
          have hk1 : (k : ℝ) / (2 : ℝ) ^ n ≤ 1 := le_trans hk_low hc1
          exact le_trans (mul_le_mul hk1 (hf1 ω) (hf0 ω) zero_le_one) (by norm_num))
      have hc_gap : c - (k : ℝ) / (2 : ℝ) ^ n ≤ 1 / (2 : ℝ) ^ n := by
        rw [add_div] at hk_high; linarith
      have hmul : (c - (k : ℝ) / (2 : ℝ) ^ n) * f ω ≤ (1 / (2 : ℝ) ^ n) * 1 :=
        mul_le_mul hc_gap (hf1 ω) (hf0 ω) (by positivity)
      linarith
    have hExp_bounds : 0 ≤ μ.expect f ∧ μ.expect f ≤ μ.prob Set.univ :=
      ⟨μ.expect_nonneg hf, μ.expect_le_univ hf⟩
    rw [abs_le]
    have hc_gap : c - (k : ℝ) / (2 : ℝ) ^ n ≤ 1 / (2 : ℝ) ^ n := by
      rw [add_div] at hk_high; linarith
    have hdiff_le : (c - (k : ℝ) / (2 : ℝ) ^ n) * μ.expect f ≤ (1 / (2 : ℝ) ^ n) * μ.prob Set.univ :=
      mul_le_mul hc_gap hExp_bounds.2 hExp_bounds.1 (by positivity)
    have hdiff_nn : 0 ≤ (c - (k : ℝ) / (2 : ℝ) ^ n) * μ.expect f :=
      mul_nonneg (by linarith) hExp_bounds.1
    constructor <;> linarith only [hlow_exp, hhigh_exp, hdiff_le, hdiff_nn]
  have hzero : |μ.expect (fun ω => c * f ω) - c * μ.expect f| ≤ 0 := by
    have ht : Tendsto (fun n : ℕ => (1 / (2 : ℝ) ^ n) * μ.prob Set.univ) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => (1 / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
        simpa [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
      simpa using h0.mul_const (μ.prob Set.univ)
    exact ge_of_tendsto ht (Eventually.of_forall hclose)
  linarith [abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _))]

lemma expect_probEq {μ ν : SubProbMeasure Ω} (h : SubProbEq μ ν) {f : Ω → ℝ} (hf : Measurable f) :
    μ.expect f = ν.expect f := by
  unfold expect expectApprox
  congr 1; ext m; congr 1
  refine Finset.sum_congr rfl fun k _ => h _ (measurable_real_iff.mp hf _)

/-- Sum of two sub-probability measures whose total masses sum to at most `1`. -/
def add (μ ν : SubProbMeasure Ω) (hsum : μ.prob Set.univ + ν.prob Set.univ ≤ 1) :
    SubProbMeasure Ω where
  prob s := μ.prob s + ν.prob s
  prob_nonneg s := add_nonneg (μ.prob_nonneg s) (ν.prob_nonneg s)
  prob_univ_le_one := hsum
  prob_empty := by simp [μ.prob_empty, ν.prob_empty]
  prob_mono s t hs ht hst := add_le_add (μ.prob_mono hs ht hst) (ν.prob_mono hs ht hst)
  prob_iUnion f hf hdisj := (μ.prob_iUnion f hf hdisj).add (ν.prob_iUnion f hf hdisj)

lemma expect_add_measure (μ ν : SubProbMeasure Ω) (hsum : μ.prob Set.univ + ν.prob Set.univ ≤ 1)
    {f : Ω → ℝ} (hf : Measurable f) :
    (μ.add ν hsum).expect f = μ.expect f + ν.expect f := by
  have ht1 := (μ.add ν hsum).expectApprox_tendsto hf
  have ht2 := (μ.expectApprox_tendsto hf).add (ν.expectApprox_tendsto hf)
  have heq : ∀ m, expectApprox (μ.add ν hsum) f m = expectApprox μ f m + expectApprox ν f m := by
    intro m
    simp only [expectApprox, add, Finset.sum_add_distrib, mul_add]
  exact tendsto_nhds_unique ht1 (ht2.congr fun m => (heq m).symm)

/-- Common-minorant expectation bound for a single draw: if `μ = τ + σ₁` and `ν = τ + σ₂`
with `σ₁(univ) ≤ m` and `σ₂(univ) ≤ m`, then `|E_μ[f] - E_ν[f]| ≤ m`. -/
lemma expect_minorant_bound {μ ν τ σ₁ σ₂ : SubProbMeasure Ω} {m : ℝ}
    (hs1 : τ.prob Set.univ + σ₁.prob Set.univ ≤ 1)
    (hs2 : τ.prob Set.univ + σ₂.prob Set.univ ≤ 1)
    (hμ : SubProbEq μ (τ.add σ₁ hs1)) (hν : SubProbEq ν (τ.add σ₂ hs2))
    (hm1 : σ₁.prob Set.univ ≤ m) (hm2 : σ₂.prob Set.univ ≤ m)
    {f : Ω → ℝ} (hf : Measurable f) :
    |μ.expect f - ν.expect f| ≤ m := by
  rw [expect_probEq hμ hf, expect_probEq hν hf, expect_add_measure τ σ₁ hs1 hf,
    expect_add_measure τ σ₂ hs2 hf]
  have h1 : 0 ≤ σ₁.expect f ∧ σ₁.expect f ≤ m :=
    ⟨σ₁.expect_nonneg hf, le_trans (σ₁.expect_le_univ hf) hm1⟩
  have h2 : 0 ≤ σ₂.expect f ∧ σ₂.expect f ≤ m :=
    ⟨σ₂.expect_nonneg hf, le_trans (σ₂.expect_le_univ hf) hm2⟩
  rw [abs_le]
  constructor <;> linarith

/-- Sub-probability measure weighted by a measurable `[0, 1]`-valued density `w`. -/
noncomputable def withDensity (μ : SubProbMeasure Ω) (w : Ω → ℝ) (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) : SubProbMeasure Ω where
  prob s := by
    classical
    exact μ.expect (fun x => if x ∈ s then w x else 0)
  prob_nonneg s := by
    classical
    by_cases hs : MeasurableSet s
    · exact μ.expect_nonneg (measurable_ite_real hs hw measurable_const)
    · unfold expect
      by_cases hbdd : BddAbove (Set.range (expectApprox μ (fun x => if x ∈ s then w x else 0)))
      · exact le_trans (μ.expectApprox_nonneg _ 0) (le_ciSup hbdd 0)
      · simp [Real.iSup_of_not_bddAbove hbdd]
  prob_univ_le_one := by
    rw [μ.expect_congr (g := w) fun x => by simp]
    exact le_trans (μ.expect_le_univ hw) μ.prob_univ_le_one
  prob_empty := by
    rw [μ.expect_congr (g := fun _ => 0) fun x => by simp]
    simpa using μ.expect_const (c := 0) le_rfl zero_le_one
  prob_mono s t hs ht hst := by
    classical
    refine μ.expect_mono (measurable_ite_real hs hw measurable_const)
      (measurable_ite_real ht hw measurable_const) fun x => ?_
    by_cases hxs : x ∈ s
    · simp [hxs, hst hxs]
    · by_cases hxt : x ∈ t <;> simp [hxs, hxt, hw0 x]
  prob_iUnion f hf hdisj := by
    classical
    -- Partial sums ∑_{k < N} 1_{f k} * w increase monotonically to 1_{⋃ k, f k} * w!
    let g : ℕ → Ω → ℝ := fun N x => ∑ k ∈ Finset.range N, if x ∈ f k then w x else 0
    have hg_meas : ∀ N, Measurable (g N) := fun N =>
      measurable_finset_sum_real _ fun k _ => measurable_ite_real (hf k) hw measurable_const
    have hg_mono : ∀ x, Monotone (fun N => g N x) := fun x =>
      monotone_nat_of_le_succ fun N => by
        simp only [g, Finset.sum_range_succ]
        have hnn : 0 ≤ if x ∈ f N then w x else 0 := by split_ifs <;> [exact hw0 x; exact le_rfl]
        linarith
    have hg_le1 : ∀ N x, g N x ≤ 1 := fun N x => by
      by_cases hex : ∃ k ∈ Finset.range N, x ∈ f k
      · obtain ⟨k, hk, hxk⟩ := hex
        have hsingle : g N x = w x := by
          simp only [g]
          rw [Finset.sum_eq_single k]
          · simp [hxk]
          · intro j hj hjk
            have hnot : x ∉ f j := Set.disjoint_left.mp (hdisj hjk.symm) hxk
            simp [hnot]
          · intro hk'; exact (hk' hk).elim
        rw [hsingle]; exact hw1 x
      · push_neg at hex
        have hzero : g N x = 0 := by
          simp only [g]
          exact Finset.sum_eq_zero fun k hk => by simp [hex k hk]
        rw [hzero]; exact zero_le_one
    have hg_lim : ∀ x, Tendsto (fun N => g N x) atTop
        (𝓝 (if x ∈ ⋃ n, f n then w x else 0)) := fun x => by
      by_cases hx : x ∈ ⋃ n, f n
      · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
        rw [if_pos hx]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (k + 1)] with N hN
        simp only [g]
        symm
        rw [Finset.sum_eq_single k]
        · simp [hxk]
        · intro j _ hjk
          have hnot : x ∉ f j := Set.disjoint_left.mp (hdisj hjk.symm) hxk
          simp [hnot]
        · intro hk'; exact (hk' (Finset.mem_range.mpr (by omega))).elim
      · rw [if_neg hx]
        refine tendsto_const_nhds.congr fun N => ?_
        symm
        simp only [g]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hnot : x ∉ f k := fun h => hx (Set.mem_iUnion.mpr ⟨k, h⟩)
        simp [hnot]
    have hmct := μ.expect_mct hg_meas (measurable_ite_real (MeasurableSet.iUnion hf) hw measurable_const)
      hg_mono hg_lim
    have hpart : ∀ N, μ.expect (g N) = ∑ k ∈ Finset.range N,
        μ.expect (fun x => if x ∈ f k then w x else 0) := fun N =>
      μ.expect_finset_sum_fun (Finset.range N)
        (fun k _ => measurable_ite_real (hf k) hw measurable_const)
        (fun k _ x => by split_ifs <;> [exact hw0 x; exact le_rfl])
        (hg_le1 N)
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => μ.expect_nonneg (measurable_ite_real (hf k) hw measurable_const))]
    exact hmct.congr hpart

/-- Measurability of slice probabilities `x ↦ ν.prob {y | (x, y) ∈ A}` for every product-measurable
set `A`, proved by Dynkin's `π-λ` theorem (`MeasurableSpace.induction_on_inter`). -/
lemma measurable_prod_slice (ν : SubProbMeasure Ω') {A : Set (Ω × Ω')} (hA : MeasurableSet A) :
    Measurable (fun x : Ω => ν.prob {y : Ω' | (x, y) ∈ A}) := by
  let C : ∀ s : Set (Ω × Ω'), MeasurableSet s → Prop :=
    fun s _ => Measurable (fun x : Ω => ν.prob {y : Ω' | (x, y) ∈ s})
  refine MeasurableSpace.induction_on_inter (C := C)
    (s := Set.image2 (· ×ˢ ·) {s : Set Ω | MeasurableSet s} {t : Set Ω' | MeasurableSet t})
    generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_ A hA
  · -- Empty set
    dsimp only [C]
    have h0 : (fun x : Ω => ν.prob {y : Ω' | (x, y) ∈ (∅ : Set (Ω × Ω'))}) = fun _ => 0 := by
      ext x; simpa using ν.prob_empty
    rw [h0]; exact measurable_const
  · -- Measurable rectangles s ×ˢ t
    rintro _ ⟨s, hs, t, ht, rfl⟩
    dsimp only [C]
    change MeasurableSet s at hs
    classical
    have heq : (fun x : Ω => ν.prob {y : Ω' | (x, y) ∈ s ×ˢ t}) =
        fun x => if x ∈ s then ν.prob t else 0 := by
      ext x
      by_cases hx : x ∈ s
      · simp [hx]
      · simp [hx, ν.prob_empty]
    rw [heq]
    exact measurable_ite_real hs measurable_const measurable_const
  · -- Complements
    intro s hs ih
    dsimp only [C] at ih ⊢
    have heq : (fun x : Ω => ν.prob {y : Ω' | (x, y) ∈ sᶜ}) =
        fun x => ν.prob Set.univ - ν.prob {y : Ω' | (x, y) ∈ s} := by
      ext x
      have hslice_m : MeasurableSet {y : Ω' | (x, y) ∈ s} :=
        (measurable_const.prodMk measurable_id) hs
      have hcompl : {y : Ω' | (x, y) ∈ sᶜ} = ({y : Ω' | (x, y) ∈ s})ᶜ := rfl
      rw [hcompl, ν.prob_compl hslice_m]
    rw [heq]
    exact measurable_sub_real measurable_const ih
  · -- Countable pairwise-disjoint unions
    intro f hdisj hf ih
    dsimp only [C] at ih ⊢
    have hslice_m : ∀ n x, MeasurableSet {y : Ω' | (x, y) ∈ f n} := fun n x =>
      (measurable_const.prodMk measurable_id) (hf n)
    have hpart_mono : ∀ x, Monotone (fun N => ∑ k ∈ Finset.range N, ν.prob {y | (x, y) ∈ f k}) :=
      fun x => monotone_nat_of_le_succ fun N => by
        rw [Finset.sum_range_succ]; linarith [ν.prob_nonneg {y | (x, y) ∈ f N}]
    have hpart_lim : ∀ x, Tendsto (fun N => ∑ k ∈ Finset.range N, ν.prob {y | (x, y) ∈ f k})
        atTop (𝓝 (ν.prob {y | (x, y) ∈ ⋃ n, f n})) := fun x => by
      have hunion : {y : Ω' | (x, y) ∈ ⋃ n, f n} = ⋃ n, {y : Ω' | (x, y) ∈ f n} := by
        ext y; simp
      rw [hunion]
      have hdisj_x : Pairwise (Disjoint on fun n => {y : Ω' | (x, y) ∈ f n}) := by
        intro i j hij
        change Disjoint _ _
        rw [Set.disjoint_left]; intro y h1 h2
        exact Set.disjoint_left.mp (hdisj hij) h1 h2
      exact (ν.prob_iUnion _ (fun n => hslice_m n x) hdisj_x).tendsto_sum_nat
    have hbdd : ∀ x, BddAbove (Set.range (fun N => ∑ k ∈ Finset.range N, ν.prob {y | (x, y) ∈ f k})) :=
      fun x => ⟨ν.prob {y | (x, y) ∈ ⋃ n, f n}, by
        rintro _ ⟨N, rfl⟩
        exact ge_of_tendsto (hpart_lim x) (eventually_atTop.mpr ⟨N, fun M hM => hpart_mono x hM⟩)⟩
    have heq : (fun x : Ω => ν.prob {y : Ω' | (x, y) ∈ ⋃ n, f n}) =
        fun x => ⨆ N : ℕ, ∑ k ∈ Finset.range N, ν.prob {y | (x, y) ∈ f k} := by
      ext x
      exact tendsto_nhds_unique (hpart_lim x) (tendsto_atTop_ciSup (hpart_mono x) (hbdd x))
    rw [heq]
    exact measurable_iSup_monotone_real
      (fun N => measurable_finset_sum_real _ fun k _ => ih k) hbdd

/-- Product of two sub-probability measures defined via Tonelli's iterated expectation. -/
noncomputable def prod (μ : SubProbMeasure Ω) (ν : SubProbMeasure Ω') :
    SubProbMeasure (Ω × Ω') where
  prob A := μ.expect (fun x => ν.prob {y | (x, y) ∈ A})
  prob_nonneg A := by
    by_cases hA : MeasurableSet A
    · exact μ.expect_nonneg (measurable_prod_slice ν hA)
    · unfold expect
      by_cases hbdd : BddAbove (Set.range (expectApprox μ (fun x => ν.prob {y | (x, y) ∈ A})))
      · exact le_trans (μ.expectApprox_nonneg _ 0) (le_ciSup hbdd 0)
      · simp [Real.iSup_of_not_bddAbove hbdd]
  prob_univ_le_one := by
    have heq : (fun x : Ω => ν.prob {y : Ω' | (x, y) ∈ (Set.univ : Set (Ω × Ω'))}) =
        fun _ => ν.prob Set.univ := by ext x; simp
    rw [heq, μ.expect_const (ν.prob_nonneg Set.univ) ν.prob_univ_le_one]
    exact mul_le_one₀ ν.prob_univ_le_one (μ.prob_nonneg Set.univ) μ.prob_univ_le_one
  prob_empty := by
    have heq : (fun x : Ω => ν.prob {y : Ω' | (x, y) ∈ (∅ : Set (Ω × Ω'))}) = fun _ => 0 := by
      ext x; simpa using ν.prob_empty
    rw [heq]; simpa using μ.expect_const (c := 0) le_rfl zero_le_one
  prob_mono A B hA hB hAB := by
    refine μ.expect_mono (measurable_prod_slice ν hA) (measurable_prod_slice ν hB) fun x => ?_
    exact ν.prob_mono ((measurable_const.prodMk measurable_id) hA)
      ((measurable_const.prodMk measurable_id) hB) (fun y hy => hAB hy)
  prob_iUnion f hf hdisj := by
    let g : ℕ → Ω → ℝ := fun N x => ∑ k ∈ Finset.range N, ν.prob {y | (x, y) ∈ f k}
    have hg_meas : ∀ N, Measurable (g N) := fun N =>
      measurable_finset_sum_real _ fun k _ => measurable_prod_slice ν (hf k)
    have hg_mono : ∀ x, Monotone (fun N => g N x) := fun x =>
      monotone_nat_of_le_succ fun N => by
        simp only [g, Finset.sum_range_succ]; linarith [ν.prob_nonneg {y | (x, y) ∈ f N}]
    have hg_le1 : ∀ N x, g N x ≤ 1 := fun N x => by
      simp only [g]
      have hdisj_x : ((Finset.range N : Set ℕ)).PairwiseDisjoint (fun k => {y | (x, y) ∈ f k}) := by
        intro i _ j _ hij; change Disjoint _ _; rw [Set.disjoint_left]; intro y h1 h2
        exact Set.disjoint_left.mp (hdisj hij) h1 h2
      have hsum_eq := ν.prob_finset_biUnion (Finset.range N)
        (fun k _ => show MeasurableSet {y : Ω' | (x, y) ∈ f k} from
          (measurable_const.prodMk measurable_id) (hf k)) hdisj_x
      rw [← hsum_eq]
      exact ν.prob_le_one (MeasurableSet.biUnion (Finset.range N).countable_toSet
        fun k _ => (measurable_const.prodMk measurable_id) (hf k))
    have hg_lim : ∀ x, Tendsto (fun N => g N x) atTop (𝓝 (ν.prob {y | (x, y) ∈ ⋃ n, f n})) :=
      fun x => by
        have hunion : {y : Ω' | (x, y) ∈ ⋃ n, f n} = ⋃ n, {y : Ω' | (x, y) ∈ f n} := by ext y; simp
        rw [hunion]
        have hdisj_x : Pairwise (Disjoint on fun n => {y : Ω' | (x, y) ∈ f n}) := by
          intro i j hij; change Disjoint _ _; rw [Set.disjoint_left]; intro y h1 h2
          exact Set.disjoint_left.mp (hdisj hij) h1 h2
        exact (ν.prob_iUnion _ (fun n => (measurable_const.prodMk measurable_id) (hf n)) hdisj_x).tendsto_sum_nat
    have hmct := μ.expect_mct hg_meas (measurable_prod_slice ν (MeasurableSet.iUnion hf)) hg_mono hg_lim
    have hpart : ∀ N, μ.expect (g N) = ∑ k ∈ Finset.range N,
        μ.expect (fun x => ν.prob {y | (x, y) ∈ f k}) := fun N =>
      μ.expect_finset_sum_fun (Finset.range N) (fun k _ => measurable_prod_slice ν (hf k))
        (fun k _ x => ν.prob_nonneg _) (hg_le1 N)
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => μ.expect_nonneg (measurable_prod_slice ν (hf k)))]
    exact hmct.congr hpart

lemma prod_rect (μ : SubProbMeasure Ω) (ν : SubProbMeasure Ω')
    {s : Set Ω} {t : Set Ω'} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (μ.prod ν).prob (s ×ˢ t) = μ.prob s * ν.prob t := by
  classical
  change μ.expect (fun x => ν.prob {y | (x, y) ∈ s ×ˢ t}) = μ.prob s * ν.prob t
  have heq : (fun x => ν.prob {y | (x, y) ∈ s ×ˢ t}) =
      fun x => ν.prob t * (if x ∈ s then (1 : ℝ) else 0) := by
    ext x
    by_cases hx : x ∈ s
    · simp [hx]
    · simp [hx, ν.prob_empty]
  rw [heq, μ.expect_const_mul_fun (ν.prob_nonneg t) (ν.prob_le_one ht)
    (measurable_ite_real hs measurable_const measurable_const)
    (fun x => by split_ifs <;> norm_num) (fun x => by split_ifs <;> norm_num),
    μ.expect_indicator, mul_comm]

lemma prod_univ (μ : SubProbMeasure Ω) (ν : SubProbMeasure Ω') :
    (μ.prod ν).prob Set.univ = μ.prob Set.univ * ν.prob Set.univ := by
  rw [← Set.univ_prod_univ]
  exact μ.prod_rect ν MeasurableSet.univ MeasurableSet.univ

/-- Tonelli/Fubini theorem for `expect` on product sub-probability measures. -/
lemma expect_prod (μ : SubProbMeasure Ω) (ν : SubProbMeasure Ω') {f : Ω × Ω' → ℝ}
    (hf : Measurable f) :
    (μ.prod ν).expect f = μ.expect (fun x => ν.expect (fun y => f (x, y))) := by
  have hmeas_inner : ∀ m, Measurable (fun x => expectApprox ν (fun y => f (x, y)) m) := fun m => by
    unfold expectApprox
    refine measurable_const_mul_real _ (measurable_finset_sum_real (Finset.Icc (1 : ℕ) (2 ^ m)) fun k _ => ?_)
    exact measurable_prod_slice ν (measurable_real_iff.mp hf _)
  have hmeas_exp : Measurable (fun x => ν.expect (fun y => f (x, y))) := by
    refine measurable_iSup_monotone_real hmeas_inner
      (fun x => ν.expectApprox_bddAbove (hf.comp (measurable_const.prodMk measurable_id)))
  have hstep : ∀ m : ℕ, expectApprox (μ.prod ν) f m =
      μ.expect (fun x => expectApprox ν (fun y => f (x, y)) m) := by
    intro m
    unfold expectApprox
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hsum_inner : (fun x => (1 / (2 : ℝ) ^ m) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m),
        ν.prob {y | (k : ℝ) / (2 : ℝ) ^ m < f (x, y)}) =
        fun x => ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m),
          (1 / (2 : ℝ) ^ m) * ν.prob {y | (k : ℝ) / (2 : ℝ) ^ m < f (x, y)} := by
      ext x; rw [Finset.mul_sum]
    rw [hsum_inner, μ.expect_finset_sum_fun (Finset.Icc (1 : ℕ) (2 ^ m))
      (f := fun k x => (1 / (2 : ℝ) ^ m) * ν.prob {y | (k : ℝ) / (2 : ℝ) ^ m < f (x, y)})
      (fun k _ => measurable_const_mul_real (1 / (2 : ℝ) ^ m) (measurable_prod_slice ν (measurable_real_iff.mp hf _)))
      (fun k _ x => mul_nonneg (by positivity) (ν.prob_nonneg _))
      (fun x => by
        calc ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 / (2 : ℝ) ^ m) * ν.prob {y | (k : ℝ) / (2 : ℝ) ^ m < f (x, y)}
            ≤ ∑ _k ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 / (2 : ℝ) ^ m) * 1 := by
              refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact ν.prob_le_one ((measurable_const.prodMk measurable_id) (measurable_real_iff.mp hf _))
          _ = 1 := by
              simp only [mul_one, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
                Nat.cast_pow, Nat.cast_ofNat]
              field_simp [h2m.ne'])]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [μ.expect_const_mul_fun (c := 1 / (2 : ℝ) ^ m)
      (f := fun x => ν.prob {y | (k : ℝ) / (2 : ℝ) ^ m < f (x, y)}) (by positivity)
      (by have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num); exact div_le_one_of_le₀ this (by positivity))
      (measurable_prod_slice ν (measurable_real_iff.mp hf _))
      (fun x => ν.prob_nonneg _)
      (fun x => ν.prob_le_one ((measurable_const.prodMk measurable_id) (measurable_real_iff.mp hf _)))]
    rfl
  have ht1 := (μ.prod ν).expectApprox_tendsto hf
  have ht2 := μ.expect_mct hmeas_inner hmeas_exp
    (fun x => ν.expectApprox_mono_nat (hf.comp (measurable_const.prodMk measurable_id)))
    (fun x => ν.expectApprox_tendsto (hf.comp (measurable_const.prodMk measurable_id)))
  exact tendsto_nhds_unique ht1 (ht2.congr fun m => (hstep m).symm)

lemma measurable_expect_slice (ν : SubProbMeasure Ω') {f : Ω × Ω' → ℝ} (hf : Measurable f) :
    Measurable (fun x => ν.expect (fun y => f (x, y))) := by
  refine measurable_iSup_monotone_real
    (fun m => by
      unfold expectApprox
      exact measurable_const_mul_real _ (measurable_finset_sum_real (Finset.Icc (1 : ℕ) (2 ^ m)) fun k _ =>
        measurable_prod_slice ν (measurable_real_iff.mp hf _)))
    (fun x => ν.expectApprox_bddAbove (hf.comp (measurable_const.prodMk measurable_id)))

/-- Dirac probability measure at a point `a : Ω`. -/
noncomputable def dirac (a : Ω) : SubProbMeasure Ω where
  prob s := by classical exact if a ∈ s then 1 else 0
  prob_nonneg s := by classical split_ifs <;> norm_num
  prob_univ_le_one := by classical simp
  prob_empty := by classical simp
  prob_mono s t _ _ hst := by
    classical
    by_cases ha : a ∈ s
    · simp [ha, hst ha]
    · split_ifs <;> norm_num
  prob_iUnion f _ hdisj := by
    classical
    by_cases ha : a ∈ ⋃ n, f n
    · obtain ⟨k, hka⟩ := Set.mem_iUnion.mp ha
      rw [if_pos ha]
      have hsingle : HasSum (fun n => if a ∈ f n then (1 : ℝ) else 0) (if a ∈ f k then (1 : ℝ) else 0) :=
        hasSum_ite_eq k _ |>.congr_fun fun n => by
          by_cases hnk : n = k
          · subst hnk; simp
          · have hnot : a ∉ f n := Set.disjoint_left.mp (hdisj (Ne.symm hnk)) hka
            simp [hnk, hnot]
      simpa [hka] using hsingle
    · rw [if_neg ha]
      have h0 : (fun n => if a ∈ f n then (1 : ℝ) else 0) = fun _ => 0 := by
        ext n; have hnot : a ∉ f n := fun h => ha (Set.mem_iUnion.mpr ⟨n, h⟩); simp [hnot]
      rw [h0]; exact hasSum_zero

lemma measurable_finCons {n : ℕ} :
    Measurable (fun p : Ω × (Fin n → Ω) => Fin.cons (α := fun _ => Ω) p.1 p.2) := by
  rw [measurable_pi_iff]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using measurable_fst
  · simpa using (measurable_pi_apply j).comp measurable_snd

/-- `n`-fold i.i.d. product sub-probability measure `μ^{⊗ n}` on `Fin n → Ω`. -/
noncomputable def iidSubProb (μ : SubProbMeasure Ω) : (n : ℕ) → SubProbMeasure (Fin n → Ω)
  | 0 => dirac Fin.elim0
  | n + 1 => (μ.prod (iidSubProb μ n)).map (fun p => Fin.cons (α := fun _ => Ω) p.1 p.2) measurable_finCons

lemma iidSubProb_univ (μ : SubProbMeasure Ω) (n : ℕ) :
    (iidSubProb μ n).prob Set.univ = (μ.prob Set.univ) ^ n := by
  induction n with
  | zero => classical simp [iidSubProb, dirac]
  | succ n ih =>
    change (μ.prod (iidSubProb μ n)).prob Set.univ = (μ.prob Set.univ) ^ (n + 1)
    rw [prod_univ, ih, pow_succ']

lemma iidSubProb_pi_const (μ : SubProbMeasure Ω) (n : ℕ) {A : Set Ω} (hA : MeasurableSet A) :
    (iidSubProb μ n).prob {X : Fin n → Ω | ∀ i : Fin n, X i ∈ A} = (μ.prob A) ^ n := by
  induction n with
  | zero =>
    have huniv : {X : Fin 0 → Ω | ∀ i : Fin 0, X i ∈ A} = Set.univ := by ext X; simp
    rw [huniv, pow_zero]
    classical simp [iidSubProb, dirac]
  | succ n ih =>
    have hpre : (fun p : Ω × (Fin n → Ω) => Fin.cons (α := fun _ => Ω) p.1 p.2) ⁻¹'
        {X : Fin (n + 1) → Ω | ∀ i, X i ∈ A} =
        A ×ˢ {Y : Fin n → Ω | ∀ j : Fin n, Y j ∈ A} := by
      ext ⟨x, Y⟩
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_prod, Fin.forall_fin_succ,
        Fin.cons_zero, Fin.cons_succ]
    have hY_meas : MeasurableSet {Y : Fin n → Ω | ∀ j : Fin n, Y j ∈ A} := by
      have : {Y : Fin n → Ω | ∀ j : Fin n, Y j ∈ A} = ⋂ j : Fin n, (fun Y : Fin n → Ω => Y j) ⁻¹' A := by
        ext Y; simp
      rw [this]; exact MeasurableSet.iInter fun j => (measurable_pi_apply j) hA
    change (μ.prod (iidSubProb μ n)).prob
      ((fun p : Ω × (Fin n → Ω) => Fin.cons (α := fun _ => Ω) p.1 p.2) ⁻¹' {X | ∀ i, X i ∈ A}) =
      (μ.prob A) ^ (n + 1)
    rw [hpre, prod_rect μ (iidSubProb μ n) hA hY_meas, ih, pow_succ']

/-- `n`-fold i.i.d. common-minorant telescoping bound: if probability measures `μ, ν` share a
common minorant `τ` with remainder masses `≤ m`, then for every measurable `φ : (Fin n → Ω) → [0, 1]`,
`|E_{μ^{⊗ n}}[φ] - E_{ν^{⊗ n}}[φ]| ≤ n * m`. -/
lemma expect_iidSubProb_minorant_bound {μ ν τ σ₁ σ₂ : SubProbMeasure Ω} {m : ℝ}
    (hμ1 : μ.prob Set.univ = 1) (hν1 : ν.prob Set.univ = 1)
    (hs1 : τ.prob Set.univ + σ₁.prob Set.univ ≤ 1)
    (hs2 : τ.prob Set.univ + σ₂.prob Set.univ ≤ 1)
    (hμ : SubProbEq μ (τ.add σ₁ hs1)) (hν : SubProbEq ν (τ.add σ₂ hs2))
    (hm1 : σ₁.prob Set.univ ≤ m) (hm2 : σ₂.prob Set.univ ≤ m)
    (n : ℕ) {φ : (Fin n → Ω) → ℝ} (hφ : Measurable φ) :
    |(iidSubProb μ n).expect φ - (iidSubProb ν n).expect φ| ≤ (n : ℝ) * m := by
  induction n with
  | zero =>
    simp [iidSubProb]
  | succ n ih =>
    let F : Ω × (Fin n → Ω) → ℝ := fun p => φ (Fin.cons (α := fun _ => Ω) p.1 p.2)
    have hcomp : Measurable F := hφ.comp measurable_finCons
    change |((μ.prod (iidSubProb μ n)).map _ measurable_finCons).expect φ -
      ((ν.prod (iidSubProb ν n)).map _ measurable_finCons).expect φ| ≤ ((n + 1 : ℕ) : ℝ) * m
    rw [expect_map, expect_map]
    change |(μ.prod (iidSubProb μ n)).expect F - (ν.prod (iidSubProb ν n)).expect F| ≤
      ((n + 1 : ℕ) : ℝ) * m
    rw [expect_prod μ (iidSubProb μ n) hcomp, expect_prod ν (iidSubProb ν n) hcomp]
    let gμ : Ω → ℝ := fun x => (iidSubProb μ n).expect (fun Y => F (x, Y))
    let gν : Ω → ℝ := fun x => (iidSubProb ν n).expect (fun Y => F (x, Y))
    have hgμ_m : Measurable gμ := measurable_expect_slice (iidSubProb μ n) hcomp
    have hgν_m : Measurable gν := measurable_expect_slice (iidSubProb ν n) hcomp
    have htri : |μ.expect gμ - ν.expect gν| ≤ |μ.expect gμ - μ.expect gν| + |μ.expect gν - ν.expect gν| := by
      have : μ.expect gμ - ν.expect gν = (μ.expect gμ - μ.expect gν) + (μ.expect gν - ν.expect gν) := by ring
      rw [this]; exact abs_add_le _ _
    have hpart2 : |μ.expect gν - ν.expect gν| ≤ m :=
      expect_minorant_bound hs1 hs2 hμ hν hm1 hm2 hgν_m
    have hpart1 : |μ.expect gμ - μ.expect gν| ≤ (n : ℝ) * m := by
      have hpw : ∀ x : Ω, |gμ x - gν x| ≤ (n : ℝ) * m := fun x =>
        ih (hcomp.comp (measurable_const.prodMk measurable_id))
      have hm_nonneg : 0 ≤ m := le_trans (σ₁.prob_nonneg Set.univ) hm1
      have hnm_nonneg : 0 ≤ (n : ℝ) * m := mul_nonneg (Nat.cast_nonneg n) hm_nonneg
      have hgμ0 : ∀ x, 0 ≤ gμ x := fun x =>
        (iidSubProb μ n).expect_nonneg (hcomp.comp (measurable_const.prodMk measurable_id))
      have hgν0 : ∀ x, 0 ≤ gν x := fun x =>
        (iidSubProb ν n).expect_nonneg (hcomp.comp (measurable_const.prodMk measurable_id))
      have hgμ1 : ∀ x, gμ x ≤ 1 := fun x =>
        le_trans ((iidSubProb μ n).expect_le_univ (hcomp.comp (measurable_const.prodMk measurable_id)))
          (by rw [iidSubProb_univ, hμ1, one_pow])
      have hgν1 : ∀ x, gν x ≤ 1 := fun x =>
        le_trans ((iidSubProb ν n).expect_le_univ (hcomp.comp (measurable_const.prodMk measurable_id)))
          (by rw [iidSubProb_univ, hν1, one_pow])
      rw [abs_le]
      constructor
      · have hle := μ.expect_add_const_le hgν_m hgμ_m hnm_nonneg
          (fun x => by linarith [(abs_le.mp (hpw x)).1]) hgν0 hgμ0 hgμ1
        rw [hμ1, mul_one] at hle; linarith
      · have hle := μ.expect_add_const_le hgμ_m hgν_m hnm_nonneg
          (fun x => by linarith [(abs_le.mp (hpw x)).2]) hgμ0 hgν0 hgν1
        rw [hμ1, mul_one] at hle; linarith
    push_cast
    linarith

end SubProbMeasure

end BorelAndProb

/-! ### Section 3B: Measure Uniqueness, Carathéodory `probMeasureOfCDF`, `pareto1`, `stdNormal` & `O(N)` Invariance -/

section MeasuresAndInvariance

open SubProbMeasure

section UniquenessAndProductAlgebra

variable {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']

lemma SubProbEq.refl (μ : SubProbMeasure Ω) : SubProbEq μ μ := fun _ _ => rfl

lemma SubProbEq.symm {μ ν : SubProbMeasure Ω} (h : SubProbEq μ ν) : SubProbEq ν μ :=
  fun s hs => (h s hs).symm

lemma SubProbEq.trans {μ ν ρ : SubProbMeasure Ω} (h1 : SubProbEq μ ν) (h2 : SubProbEq ν ρ) :
    SubProbEq μ ρ := fun s hs => (h1 s hs).trans (h2 s hs)

lemma SubProbEq.expect_eq {μ ν : SubProbMeasure Ω} (h : SubProbEq μ ν)
    {f : Ω → ℝ} (hf : Measurable f) : μ.expect f = ν.expect f := by
  unfold SubProbMeasure.expect SubProbMeasure.expectApprox
  congr 1; ext m; congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  exact h _ (measurable_real_iff.mp hf _)

lemma SubProbEq.map {μ ν : SubProbMeasure Ω} (h : SubProbEq μ ν)
    {g : Ω → Ω'} (hg : Measurable g) : SubProbEq (μ.map g hg) (ν.map g hg) :=
  fun s hs => h (g ⁻¹' s) (hg hs)

lemma SubProbMeasure.map_comp (μ : SubProbMeasure Ω) {g : Ω → Ω'} {h : Ω' → Ω''}
    (hg : Measurable g) (hh : Measurable h) :
    SubProbEq ((μ.map g hg).map h hh) (μ.map (h ∘ g) (hh.comp hg)) :=
  fun _ _ => rfl

lemma SubProbMeasure.map_id (μ : SubProbMeasure Ω) :
    SubProbEq (μ.map id measurable_id) μ :=
  fun _ _ => rfl

lemma SubProbMeasure.map_congr (μ : SubProbMeasure Ω) {f g : Ω → Ω'}
    (hf : Measurable f) (hg : Measurable g) (hfg : ∀ x, f x = g x) :
    SubProbEq (μ.map f hf) (μ.map g hg) := by
  intro s _
  have : f = g := funext hfg
  subst this
  rfl

/-- Dynkin's `π-λ` uniqueness theorem for sub-probability measures. -/
lemma SubProbMeasure.ext_of_piSystem {μ ν : SubProbMeasure Ω} {C : Set (Set Ω)}
    (hm : (inferInstance : MeasurableSpace Ω) = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C)
    (huniv : μ.prob Set.univ = ν.prob Set.univ)
    (hC : ∀ s ∈ C, μ.prob s = ν.prob s) : SubProbEq μ ν := by
  let P : ∀ s : Set Ω, MeasurableSet s → Prop := fun s _ => μ.prob s = ν.prob s
  intro s hs
  refine MeasurableSpace.induction_on_inter (C := P) hm hpi ?_ ?_ ?_ ?_ s hs
  · exact μ.prob_empty.trans ν.prob_empty.symm
  · intro t ht; exact hC t ht
  · intro t ht ih
    dsimp only [P] at ih ⊢
    rw [μ.prob_compl ht, ν.prob_compl ht, huniv, ih]
  · intro f hdisj hf ih
    dsimp only [P] at ih ⊢
    have h1 := μ.prob_iUnion f hf hdisj
    have h2 := ν.prob_iUnion f hf hdisj
    have heq : (fun n => μ.prob (f n)) = (fun n => ν.prob (f n)) := funext ih
    rw [heq] at h1
    exact h1.unique h2

lemma SubProbMeasure.ext_of_Iic {μ ν : SubProbMeasure ℝ}
    (huniv : μ.prob Set.univ = ν.prob Set.univ)
    (hIic : ∀ c : ℝ, μ.prob (Set.Iic c) = ν.prob (Set.Iic c)) : SubProbEq μ ν := by
  refine SubProbMeasure.ext_of_piSystem borelReal_eq_generateFrom_Iic ?_ huniv ?_
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact ⟨min a b, by ext x; simp⟩
  · rintro _ ⟨c, rfl⟩
    exact hIic c

lemma SubProbMeasure.ext_of_Ioo {μ ν : SubProbMeasure ℝ}
    (hIoo : ∀ a b : ℝ, μ.prob (Set.Ioo a b) = ν.prob (Set.Ioo a b)) : SubProbEq μ ν := by
  have huniv : μ.prob Set.univ = ν.prob Set.univ := by
    have hu : (Set.univ : Set ℝ) = ⋃ n : ℕ, Set.Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
      ext x
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Ioo, true_iff]
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      exact ⟨n, by linarith [(abs_lt.mp hn).1], by linarith [(abs_lt.mp hn).2]⟩
    have hmono : Monotone (fun n : ℕ => Set.Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1)) := by
      intro i j hij x hx
      have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 := μ.prob_tendsto_iUnion_mono (fun n => measurableSet_Ioo_real _ _) hmono
    have h2 := ν.prob_tendsto_iUnion_mono (fun n => measurableSet_Ioo_real _ _) hmono
    rw [← hu] at h1 h2
    exact tendsto_nhds_unique h1 (h2.congr fun n => (hIoo _ _).symm)
  refine SubProbMeasure.ext_of_piSystem borelReal_eq_generateFrom_Ioo ?_ huniv ?_
  · rintro _ ⟨a₁, b₁, rfl⟩ _ ⟨a₂, b₂, rfl⟩ _
    exact ⟨max a₁ a₂, min b₁ b₂, by ext x; simp [and_assoc, and_left_comm]⟩
  · rintro _ ⟨a, b, rfl⟩
    exact hIoo a b

lemma SubProbMeasure.ext_of_prod {μ ν : SubProbMeasure (Ω × Ω')}
    (hrect : ∀ s : Set Ω, MeasurableSet s → ∀ t : Set Ω', MeasurableSet t →
      μ.prob (s ×ˢ t) = ν.prob (s ×ˢ t)) : SubProbEq μ ν := by
  have huniv : μ.prob Set.univ = ν.prob Set.univ := by
    rw [← Set.univ_prod_univ]
    exact hrect Set.univ MeasurableSet.univ Set.univ MeasurableSet.univ
  refine SubProbMeasure.ext_of_piSystem generateFrom_prod.symm isPiSystem_prod huniv ?_
  rintro _ ⟨s, hs, t, ht, rfl⟩
  exact hrect s hs t ht

/-- Slice of a product sub-probability measure fixing the second set `t`. -/
def SubProbMeasure.sliceLeft (μ : SubProbMeasure (Ω × Ω')) {t : Set Ω'} (ht : MeasurableSet t) :
    SubProbMeasure Ω where
  prob s := μ.prob (s ×ˢ t)
  prob_nonneg s := μ.prob_nonneg _
  prob_univ_le_one := μ.prob_le_one (MeasurableSet.univ.prod ht)
  prob_empty := by simpa using μ.prob_empty
  prob_mono s₁ s₂ hs₁ hs₂ h12 := μ.prob_mono (hs₁.prod ht) (hs₂.prod ht) (Set.prod_mono h12 Subset.rfl)
  prob_iUnion f hf hdisj := by
    have hunion : (⋃ n, f n) ×ˢ t = ⋃ n, (f n ×ˢ t) := by
      ext ⟨x, y⟩; simp
    rw [hunion]
    refine μ.prob_iUnion (fun n => f n ×ˢ t) (fun n => (hf n).prod ht) ?_
    intro i j hij
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨hx1, _⟩ ⟨hx2, _⟩
    exact Set.disjoint_left.mp (hdisj hij) hx1 hx2

/-- Slice of a product sub-probability measure fixing the first set `s`. -/
def SubProbMeasure.sliceRight (μ : SubProbMeasure (Ω × Ω')) {s : Set Ω} (hs : MeasurableSet s) :
    SubProbMeasure Ω' where
  prob t := μ.prob (s ×ˢ t)
  prob_nonneg t := μ.prob_nonneg _
  prob_univ_le_one := μ.prob_le_one (hs.prod MeasurableSet.univ)
  prob_empty := by simpa using μ.prob_empty
  prob_mono t₁ t₂ ht₁ ht₂ h12 := μ.prob_mono (hs.prod ht₁) (hs.prod ht₂) (Set.prod_mono Subset.rfl h12)
  prob_iUnion f hf hdisj := by
    have hunion : s ×ˢ (⋃ n, f n) = ⋃ n, (s ×ˢ f n) := by
      ext ⟨x, y⟩; simp
    rw [hunion]
    refine μ.prob_iUnion (fun n => s ×ˢ f n) (fun n => hs.prod (hf n)) ?_
    intro i j hij
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨_, hy1⟩ ⟨_, hy2⟩
    exact Set.disjoint_left.mp (hdisj hij) hy1 hy2

lemma SubProbMeasure.ext_of_Ioo_prod {μ ν : SubProbMeasure (ℝ × ℝ)}
    (hrect : ∀ a b c d : ℝ, μ.prob (Set.Ioo a b ×ˢ Set.Ioo c d) = ν.prob (Set.Ioo a b ×ˢ Set.Ioo c d)) :
    SubProbEq μ ν := by
  have h1 : ∀ s : Set ℝ, MeasurableSet s → ∀ c d : ℝ,
      μ.prob (s ×ˢ Set.Ioo c d) = ν.prob (s ×ˢ Set.Ioo c d) := fun s hs c d =>
    SubProbMeasure.ext_of_Ioo (μ := μ.sliceLeft (measurableSet_Ioo_real c d))
      (ν := ν.sliceLeft (measurableSet_Ioo_real c d)) (fun a b => hrect a b c d) s hs
  refine SubProbMeasure.ext_of_prod fun s hs t ht => ?_
  exact SubProbMeasure.ext_of_Ioo (μ := μ.sliceRight hs) (ν := ν.sliceRight hs)
    (fun c d => h1 s hs c d) t ht

lemma SubProbMeasure.prod_congr {μ₁ μ₂ : SubProbMeasure Ω} {ν₁ ν₂ : SubProbMeasure Ω'}
    (hμ : SubProbEq μ₁ μ₂) (hν : SubProbEq ν₁ ν₂) :
    SubProbEq (μ₁.prod ν₁) (μ₂.prod ν₂) := by
  refine SubProbMeasure.ext_of_prod fun s hs t ht => ?_
  rw [prod_rect _ _ hs ht, prod_rect _ _ hs ht, hμ s hs, hν t ht]

lemma SubProbMeasure.prod_map (μ : SubProbMeasure Ω) (ν : SubProbMeasure Ω')
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {f : Ω → Ω₁} {g : Ω' → Ω₂} (hf : Measurable f) (hg : Measurable g) :
    SubProbEq ((μ.map f hf).prod (ν.map g hg))
      ((μ.prod ν).map (Prod.map f g) (hf.prodMap hg)) := by
  refine SubProbMeasure.ext_of_prod fun s hs t ht => ?_
  rw [prod_rect _ _ hs ht]
  change μ.prob (f ⁻¹' s) * ν.prob (g ⁻¹' t) = (μ.prod ν).prob (Prod.map f g ⁻¹' (s ×ˢ t))
  have hpre : Prod.map f g ⁻¹' (s ×ˢ t) = (f ⁻¹' s) ×ˢ (g ⁻¹' t) := by ext ⟨x, y⟩; simp
  rw [hpre, prod_rect _ _ (hf hs) (hg ht)]

lemma SubProbMeasure.prod_comm (μ : SubProbMeasure Ω) (ν : SubProbMeasure Ω') :
    SubProbEq ((μ.prod ν).map Prod.swap measurable_swap) (ν.prod μ) := by
  refine SubProbMeasure.ext_of_prod fun s hs t ht => ?_
  rw [prod_rect _ _ hs ht]
  change (μ.prod ν).prob (Prod.swap ⁻¹' (s ×ˢ t)) = ν.prob s * μ.prob t
  have hpre : Prod.swap ⁻¹' (s ×ˢ t) = t ×ˢ s := by ext ⟨x, y⟩; simp
  rw [hpre, prod_rect _ _ ht hs, mul_comm]

lemma measurable_prodAssoc :
    Measurable (fun p : (Ω × Ω') × Ω'' => (p.1.1, (p.1.2, p.2))) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

lemma SubProbMeasure.prod_assoc (μ : SubProbMeasure Ω) (ν : SubProbMeasure Ω')
    (ρ : SubProbMeasure Ω'') :
    SubProbEq (((μ.prod ν).prod ρ).map (fun p => (p.1.1, (p.1.2, p.2))) measurable_prodAssoc)
      (μ.prod (ν.prod ρ)) := by
  refine SubProbMeasure.ext_of_prod fun s hs A hA => ?_
  -- Fix s, compare slices in Ω' × Ω''!
  let L : SubProbMeasure (Ω' × Ω'') :=
    (((μ.prod ν).prod ρ).map (fun p => (p.1.1, (p.1.2, p.2))) measurable_prodAssoc).sliceRight hs
  let R : SubProbMeasure (Ω' × Ω'') := (μ.prod (ν.prod ρ)).sliceRight hs
  exact SubProbMeasure.ext_of_prod (μ := L) (ν := R) (fun t ht u hu => by
    change ((μ.prod ν).prod ρ).prob ((fun p : (Ω × Ω') × Ω'' => (p.1.1, (p.1.2, p.2))) ⁻¹' (s ×ˢ (t ×ˢ u))) =
      (μ.prod (ν.prod ρ)).prob (s ×ˢ (t ×ˢ u))
    have hpre : (fun p : (Ω × Ω') × Ω'' => (p.1.1, (p.1.2, p.2))) ⁻¹' (s ×ˢ (t ×ˢ u)) =
        (s ×ˢ t) ×ˢ u := by ext ⟨⟨x, y⟩, z⟩; simp [and_assoc]
    rw [hpre, prod_rect _ _ (hs.prod ht) hu, prod_rect _ _ hs ht, prod_rect _ _ hs (ht.prod hu),
      prod_rect _ _ ht hu, mul_assoc]) A hA

lemma measurable_finSplit {n : ℕ} :
    Measurable (fun v : Fin (n + 1) → Ω => (v 0, Fin.tail v)) := by
  refine (measurable_pi_apply 0).prodMk ?_
  rw [measurable_pi_iff]
  intro j
  exact measurable_pi_apply j.succ

/-- Uniqueness on `Fin N → Ω` from agreement on all measurable cylinder boxes `{v | ∀ i, v i ∈ s i}`. -/
lemma SubProbMeasure.ext_of_pi_fin {N : ℕ} {μ ν : SubProbMeasure (Fin N → Ω)}
    (hbox : ∀ s : Fin N → Set Ω, (∀ i, MeasurableSet (s i)) →
      μ.prob {v | ∀ i, v i ∈ s i} = ν.prob {v | ∀ i, v i ∈ s i}) : SubProbEq μ ν := by
  induction N with
  | zero =>
    intro A _
    by_cases hA : (Fin.elim0 : Fin 0 → Ω) ∈ A
    · have h1 : A = {v : Fin 0 → Ω | ∀ i : Fin 0, v i ∈ (Set.univ : Set Ω)} := by
        ext v; have hv : v = Fin.elim0 := funext fun i => i.elim0; subst hv; simp [hA]
      rw [h1]; exact hbox (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
    · have h0 : A = ∅ := by
        ext v; have hv : v = Fin.elim0 := funext fun i => i.elim0; subst hv; simp [hA]
      rw [h0, μ.prob_empty, ν.prob_empty]
  | succ n ih =>
    let μ' := μ.map (fun v : Fin (n + 1) → Ω => (v 0, Fin.tail v)) measurable_finSplit
    let ν' := ν.map (fun v : Fin (n + 1) → Ω => (v 0, Fin.tail v)) measurable_finSplit
    have hprod : SubProbEq μ' ν' := by
      refine SubProbMeasure.ext_of_prod fun A hA B hB => ?_
      exact ih (μ := μ'.sliceRight hA) (ν := ν'.sliceRight hA) (fun s hs => by
        change μ.prob ((fun v : Fin (n + 1) → Ω => (v 0, Fin.tail v)) ⁻¹' (A ×ˢ {w | ∀ j, w j ∈ s j})) =
          ν.prob ((fun v : Fin (n + 1) → Ω => (v 0, Fin.tail v)) ⁻¹' (A ×ˢ {w | ∀ j, w j ∈ s j}))
        let t : Fin (n + 1) → Set Ω := Fin.cons (α := fun _ => Set Ω) A s
        have ht_m : ∀ i, MeasurableSet (t i) := Fin.cases hA hs
        have hpre : (fun v : Fin (n + 1) → Ω => (v 0, Fin.tail v)) ⁻¹' (A ×ˢ {w | ∀ j, w j ∈ s j}) =
            {v | ∀ i, v i ∈ t i} := by
          ext v
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_setOf_eq, Fin.forall_fin_succ,
            t, Fin.cons_zero, Fin.cons_succ, Fin.tail]
        rw [hpre]
        exact hbox t ht_m) B hB
    intro E hE
    have hinv : (fun v : Fin (n + 1) → Ω => Fin.cons (α := fun _ => Ω) (v 0) (Fin.tail v)) = id := by
      ext v i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]
    have hpre : E = (fun v : Fin (n + 1) → Ω => (v 0, Fin.tail v)) ⁻¹'
        ((fun p : Ω × (Fin n → Ω) => Fin.cons (α := fun _ => Ω) p.1 p.2) ⁻¹' E) := by
      ext v
      have := congrFun hinv v
      simpa [Set.mem_preimage] using congrArg (· ∈ E) this.symm
    rw [hpre]
    exact hprod _ (measurable_finCons hE)

lemma SubProbMeasure.iidSubProb_box (μ : SubProbMeasure Ω) {N : ℕ}
    {s : Fin N → Set Ω} (hs : ∀ i, MeasurableSet (s i)) :
    (iidSubProb μ N).prob {v | ∀ i, v i ∈ s i} = ∏ i : Fin N, μ.prob (s i) := by
  induction N with
  | zero =>
    have huniv : {v : Fin 0 → Ω | ∀ i, v i ∈ s i} = Set.univ := by ext v; simp
    rw [huniv, Finset.univ_eq_empty, Finset.prod_empty]
    classical simp [iidSubProb, dirac]
  | succ n ih =>
    have hpre : (fun p : Ω × (Fin n → Ω) => Fin.cons (α := fun _ => Ω) p.1 p.2) ⁻¹'
        {v : Fin (n + 1) → Ω | ∀ i, v i ∈ s i} =
        s 0 ×ˢ {w : Fin n → Ω | ∀ j : Fin n, w j ∈ s j.succ} := by
      ext ⟨x, w⟩
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_prod, Fin.forall_fin_succ,
        Fin.cons_zero, Fin.cons_succ]
    have hB_meas : MeasurableSet {w : Fin n → Ω | ∀ j : Fin n, w j ∈ s j.succ} := by
      have : {w : Fin n → Ω | ∀ j : Fin n, w j ∈ s j.succ} =
          ⋂ j : Fin n, (fun w : Fin n → Ω => w j) ⁻¹' s j.succ := by ext w; simp
      rw [this]; exact MeasurableSet.iInter fun j => (measurable_pi_apply j) (hs j.succ)
    change (μ.prod (iidSubProb μ n)).prob _ = ∏ i : Fin (n + 1), μ.prob (s i)
    rw [hpre, prod_rect _ _ (hs 0) hB_meas, ih (fun j => hs j.succ), Fin.prod_univ_succ]

lemma measurable_perm_fin {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Measurable (fun v : Fin N → Ω => fun i : Fin N => v (σ i)) := by
  rw [measurable_pi_iff]
  intro i
  exact measurable_pi_apply (σ i)

/-- Coordinate permutation invariance of `iidSubProb μ N`. -/
lemma SubProbMeasure.iidSubProb_perm (μ : SubProbMeasure Ω) {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    SubProbEq ((iidSubProb μ N).map (fun v i => v (σ i)) (measurable_perm_fin σ))
      (iidSubProb μ N) := by
  refine SubProbMeasure.ext_of_pi_fin fun s hs => ?_
  change (iidSubProb μ N).prob ((fun v : Fin N → Ω => fun i => v (σ i)) ⁻¹' {v | ∀ i, v i ∈ s i}) =
    (iidSubProb μ N).prob {v | ∀ i, v i ∈ s i}
  have hpre : (fun v : Fin N → Ω => fun i => v (σ i)) ⁻¹' {v | ∀ i, v i ∈ s i} =
      {v | ∀ j, v j ∈ s (σ.symm j)} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    constructor
    · intro h j; simpa using h (σ.symm j)
    · intro h i; simpa using h (σ i)
  rw [hpre, iidSubProb_box μ (fun j => hs (σ.symm j)), iidSubProb_box μ hs]
  exact Equiv.prod_comp σ.symm (fun i => μ.prob (s i))

/-- Coordinatewise pushforward of `iidSubProb μ N` along a map `g : Ω → Ω'`. -/
lemma SubProbMeasure.iidSubProb_map_all (μ : SubProbMeasure Ω) {N : ℕ}
    {g : Ω → Ω'} (hg : Measurable g) :
    SubProbEq ((iidSubProb μ N).map (fun v i => g (v i))
      (measurable_pi_iff.mpr fun i => hg.comp (measurable_pi_apply i)))
      (iidSubProb (μ.map g hg) N) := by
  refine SubProbMeasure.ext_of_pi_fin fun s hs => ?_
  change (iidSubProb μ N).prob ((fun v : Fin N → Ω => fun i => g (v i)) ⁻¹' {v | ∀ i, v i ∈ s i}) =
    (iidSubProb (μ.map g hg) N).prob {v | ∀ i, v i ∈ s i}
  have hpre : (fun v : Fin N → Ω => fun i => g (v i)) ⁻¹' {v | ∀ i, v i ∈ s i} =
      {v | ∀ i, v i ∈ g ⁻¹' s i} := by ext v; simp
  rw [hpre, iidSubProb_box μ (fun i => hg (hs i)), iidSubProb_box (μ.map g hg) hs]
  rfl

/-- Applying a `μ`-preserving map `g` to coordinate `0` preserves `iidSubProb μ (n + 1)`. -/
lemma SubProbMeasure.iidSubProb_map_zero {μ : SubProbMeasure Ω} {n : ℕ}
    {g : Ω → Ω} (hg : Measurable g) (hinv : SubProbEq (μ.map g hg) μ) :
    SubProbEq ((iidSubProb μ (n + 1)).map
      (fun v => Fin.cons (α := fun _ => Ω) (g (v 0)) (Fin.tail v))
      (measurable_finCons.comp ((hg.comp (measurable_pi_apply 0)).prodMk
        (measurable_pi_iff.mpr fun j => measurable_pi_apply j.succ))))
      (iidSubProb μ (n + 1)) := by
  refine SubProbMeasure.ext_of_pi_fin fun s hs => ?_
  change (iidSubProb μ (n + 1)).prob
    ((fun v : Fin (n + 1) → Ω => Fin.cons (α := fun _ => Ω) (g (v 0)) (Fin.tail v)) ⁻¹'
      {v | ∀ i, v i ∈ s i}) = (iidSubProb μ (n + 1)).prob {v | ∀ i, v i ∈ s i}
  let t : Fin (n + 1) → Set Ω := Fin.cons (α := fun _ => Set Ω) (g ⁻¹' s 0) (fun j => s j.succ)
  have ht_m : ∀ i, MeasurableSet (t i) := Fin.cases (hg (hs 0)) (fun j => hs j.succ)
  have hpre : (fun v : Fin (n + 1) → Ω => Fin.cons (α := fun _ => Ω) (g (v 0)) (Fin.tail v)) ⁻¹'
      {v | ∀ i, v i ∈ s i} = {v | ∀ i, v i ∈ t i} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Fin.forall_fin_succ,
      Fin.cons_zero, Fin.cons_succ, Fin.tail, t]
  rw [hpre, iidSubProb_box μ ht_m, iidSubProb_box μ hs, Fin.prod_univ_succ, Fin.prod_univ_succ]
  congr 1
  exact hinv (s 0) (hs 0)

/-- Applying a `(μ.prod μ)`-preserving 2D map `T` to a distinct pair of coordinates `(i, j)`. -/
def applyPair {N : ℕ} (T : Ω × Ω → Ω × Ω) (i j : Fin N) (v : Fin N → Ω) : Fin N → Ω :=
  fun k => if k = i then (T (v i, v j)).1 else if k = j then (T (v i, v j)).2 else v k

lemma measurable_applyPair {N : ℕ} {T : Ω × Ω → Ω × Ω} (hT : Measurable T) (i j : Fin N) :
    Measurable (applyPair T i j) := by
  rw [measurable_pi_iff]
  intro k
  change Measurable (fun v : Fin N → Ω => if k = i then (T (v i, v j)).1 else if k = j then (T (v i, v j)).2 else v k)
  by_cases hki : k = i
  · simp_rw [if_pos hki]
    exact measurable_fst.comp (hT.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j)))
  · by_cases hkj : k = j
    · simp_rw [if_neg hki, if_pos hkj]
      exact measurable_snd.comp (hT.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j)))
    · simp_rw [if_neg hki, if_neg hkj]
      exact measurable_pi_apply k

/-- Applying a `(μ.prod μ)`-preserving map `T` to coordinates `(0, 1)` preserves `iidSubProb μ (m + 2)`. -/
lemma SubProbMeasure.iidSubProb_map_pair_zero_one {μ : SubProbMeasure Ω} {m : ℕ}
    {T : Ω × Ω → Ω × Ω} (hT : Measurable T)
    (hinv : SubProbEq ((μ.prod μ).map T hT) (μ.prod μ)) :
    SubProbEq ((iidSubProb μ (m + 2)).map (applyPair T 0 1) (measurable_applyPair hT 0 1))
      (iidSubProb μ (m + 2)) := by
  let cons2 : (Ω × Ω) × (Fin m → Ω) → (Fin (m + 2) → Ω) :=
    fun p => Fin.cons (α := fun _ => Ω) p.1.1 (Fin.cons (α := fun _ => Ω) p.1.2 p.2)
  have hcons2_m : Measurable cons2 :=
    measurable_finCons.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_finCons.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hiid2 : SubProbEq (((μ.prod μ).prod (iidSubProb μ m)).map cons2 hcons2_m)
      (iidSubProb μ (m + 2)) := by
    let g2 : Ω × (Ω × (Fin m → Ω)) → (Fin (m + 2) → Ω) :=
      fun q => Fin.cons (α := fun _ => Ω) q.1 (Fin.cons (α := fun _ => Ω) q.2.1 q.2.2)
    have hg2_m : Measurable g2 :=
      measurable_finCons.comp (measurable_fst.prodMk (measurable_finCons.comp measurable_snd))
    have hassoc := prod_assoc μ μ (iidSubProb μ m)
    have hstep1 := SubProbEq.map hassoc hg2_m
    have hstep2 : SubProbEq ((μ.prod (μ.prod (iidSubProb μ m))).map g2 hg2_m)
        (iidSubProb μ (m + 2)) := by
      have hpm := (prod_map μ (μ.prod (iidSubProb μ m)) measurable_id measurable_finCons).symm
      have hpm2 := SubProbEq.map hpm (g := fun p : Ω × (Fin (m + 1) → Ω) => Fin.cons (α := fun _ => Ω) p.1 p.2)
        measurable_finCons
      refine (SubProbEq.trans ?_ (SubProbEq.trans hpm2 ?_))
      · exact fun _ _ => rfl
      · exact (prod_congr (map_id μ) (SubProbEq.refl _)).map measurable_finCons
    exact hstep1.trans hstep2
  have hcomm : ∀ p : (Ω × Ω) × (Fin m → Ω),
      (applyPair T 0 1 ∘ cons2) p = (cons2 ∘ Prod.map T id) p := by
    rintro ⟨⟨x, y⟩, w⟩
    ext k
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun r => ?_) j) k
    · simp [applyPair, cons2]
    · simp [applyPair, cons2]
    · have h1 : (r.succ.succ : Fin (m + 2)) ≠ 0 := by intro h; exact absurd (congrArg Fin.val h) (by simp)
      have h2 : (r.succ.succ : Fin (m + 2)) ≠ 1 := by intro h; exact absurd (congrArg Fin.val h) (by simp)
      simp [applyPair, cons2, h1, h2]
  have h1 : SubProbEq ((iidSubProb μ (m + 2)).map (applyPair T 0 1) (measurable_applyPair hT 0 1))
      ((((μ.prod μ).prod (iidSubProb μ m)).map (Prod.map T id) (hT.prodMap measurable_id)).map cons2 hcons2_m) := by
    refine (hiid2.symm.map (measurable_applyPair hT 0 1)).trans ?_
    exact (map_comp _ _ _).trans ((map_congr _ _ (hcons2_m.comp (hT.prodMap measurable_id)) hcomm).trans (map_comp _ _ _).symm)
  have h2 : SubProbEq (((μ.prod μ).prod (iidSubProb μ m)).map (Prod.map T id) (hT.prodMap measurable_id))
      ((μ.prod μ).prod (iidSubProb μ m)) :=
    (prod_map (μ.prod μ) (iidSubProb μ m) hT measurable_id).symm.trans
      (prod_congr hinv (map_id _))
  exact h1.trans ((h2.map hcons2_m).trans hiid2)

/-- Applying a `(μ.prod μ)`-preserving 2D map `T` to ANY distinct pair `(i, j)` preserves `iidSubProb μ N`. -/
lemma SubProbMeasure.iidSubProb_map_pair {μ : SubProbMeasure Ω} {N : ℕ}
    {T : Ω × Ω → Ω × Ω} (hT : Measurable T)
    (hinv : SubProbEq ((μ.prod μ).map T hT) (μ.prod μ))
    {i j : Fin N} (hij : i ≠ j) :
    SubProbEq ((iidSubProb μ N).map (applyPair T i j) (measurable_applyPair hT i j))
      (iidSubProb μ N) := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push_neg at hlt
    have hi := i.isLt; have hj := j.isLt
    exact hij (Fin.ext (by omega))
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 2 := ⟨N - 2, by omega⟩
  -- Build a permutation σ of Fin (m + 2) with σ 0 = i and σ 1 = j.
  let e₀ : Equiv.Perm (Fin (m + 2)) := Equiv.swap (0 : Fin (m + 2)) i
  let j' : Fin (m + 2) := e₀.symm j
  have hj'0 : j' ≠ 0 := by
    intro h
    have : j = e₀ 0 := by simpa [j'] using congrArg e₀ h
    rw [Equiv.swap_apply_left] at this
    exact hij this.symm
  let e₁ : Equiv.Perm (Fin (m + 2)) := Equiv.swap (1 : Fin (m + 2)) j'
  let σ : Equiv.Perm (Fin (m + 2)) := e₁.trans e₀
  have h01 : (0 : Fin (m + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)
  have hσ0 : σ 0 = i := by
    simp only [σ, Equiv.trans_apply, e₁, Equiv.swap_apply_of_ne_of_ne h01 hj'0.symm, e₀, Equiv.swap_apply_left]
  have hσ1 : σ 1 = j := by
    simp only [σ, Equiv.trans_apply, e₁, Equiv.swap_apply_left, j', Equiv.apply_symm_apply]
  -- Conjugate applyPair T 0 1 by σ!
  let permσ : (Fin (m + 2) → Ω) → (Fin (m + 2) → Ω) := fun v k => v (σ k)
  let permσInv : (Fin (m + 2) → Ω) → (Fin (m + 2) → Ω) := fun v k => v (σ.symm k)
  have hconj : ∀ v : Fin (m + 2) → Ω,
      applyPair T i j v = (permσInv ∘ (applyPair T 0 1 ∘ permσ)) v := by
    intro v; ext k
    simp only [Function.comp_apply, permσInv, permσ, applyPair, hσ0, hσ1]
    by_cases hki : k = i
    · have h0 : σ.symm k = 0 := by rw [hki, ← hσ0, Equiv.symm_apply_apply]
      rw [h0, hki]; simp
    · by_cases hkj : k = j
      · have h1 : σ.symm k = 1 := by rw [hkj, ← hσ1, Equiv.symm_apply_apply]
        rw [h1, hkj, if_neg hij.symm]; simp [h01.symm]
      · have hne0 : σ.symm k ≠ 0 := fun h => hki (by rw [← hσ0, ← h, Equiv.apply_symm_apply])
        have hne1 : σ.symm k ≠ 1 := fun h => hkj (by rw [← hσ1, ← h, Equiv.apply_symm_apply])
        simp [hki, hkj, hne0, hne1]
  have hstep1 := iidSubProb_perm μ σ
  have hstep2 := iidSubProb_map_pair_zero_one (μ := μ) (m := m) hT hinv
  have hstep3 := iidSubProb_perm μ σ.symm
  have hchain : SubProbEq (((((iidSubProb μ (m + 2)).map permσ (measurable_perm_fin σ)).map
      (applyPair T 0 1) (measurable_applyPair hT 0 1)).map permσInv (measurable_perm_fin σ.symm)))
      (iidSubProb μ (m + 2)) :=
    (((hstep1.map (measurable_applyPair hT 0 1)).trans hstep2).map (measurable_perm_fin σ.symm)).trans hstep3
  refine SubProbEq.trans ?_ hchain
  have hm_mid : Measurable (applyPair T 0 1 ∘ permσ) := (measurable_applyPair hT 0 1).comp (measurable_perm_fin σ)
  refine (map_congr _ _ ((measurable_perm_fin σ.symm).comp hm_mid) hconj).trans ?_
  exact (map_comp _ hm_mid (measurable_perm_fin σ.symm)).symm.trans
    ((map_comp _ (measurable_perm_fin σ) (measurable_applyPair hT 0 1)).symm.map (measurable_perm_fin σ.symm))

end UniquenessAndProductAlgebra

section CaratheodoryCDF

/-! #### Pure-`ℝ` Carathéodory construction `probMeasureOfCDF` for continuous CDFs -/

private lemma summable_of_nonneg_bdd_range {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    {B : ℝ} (hB : ∀ N, ∑ k ∈ Finset.range N, f k ≤ B) :
    Summable f ∧ ∑' n, f n ≤ B := by
  have hmono : Monotone (fun N : ℕ => ∑ k ∈ Finset.range N, f k) :=
    monotone_nat_of_le_succ fun N => by rw [Finset.sum_range_succ]; linarith [hf0 N]
  have hbdd : BddAbove (Set.range (fun N : ℕ => ∑ k ∈ Finset.range N, f k)) :=
    ⟨B, by rintro _ ⟨N, rfl⟩; exact hB N⟩
  have ht := tendsto_atTop_ciSup hmono hbdd
  have hhas : HasSum f (⨆ N : ℕ, ∑ k ∈ Finset.range N, f k) :=
    (hasSum_iff_tendsto_nat_of_nonneg hf0 _).mpr ht
  refine ⟨hhas.summable, ?_⟩
  rw [hhas.tsum_eq]
  exact ciSup_le hB

private lemma hasSum_finset_sum_le {f : ℕ → ℝ} {L : ℝ} (hL : HasSum f L)
    (hf0 : ∀ n, 0 ≤ f n) (S : Finset ℕ) : ∑ n ∈ S, f n ≤ L := by
  let N := S.sup id + 1
  have hsub : S ⊆ Finset.range N := fun n hn =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  have hmono : Monotone (fun M : ℕ => ∑ k ∈ Finset.range M, f k) :=
    monotone_nat_of_le_succ fun M => by rw [Finset.sum_range_succ]; linarith [hf0 M]
  have hle_L : ∑ k ∈ Finset.range N, f k ≤ L :=
    ge_of_tendsto hL.tendsto_sum_nat (eventually_atTop.mpr ⟨N, fun M hM => hmono hM⟩)
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf0 _) hle_L

/-- Valid countable half-open interval cover sums of a set `s ⊆ ℝ` for CDF `F`. -/
private def cdfCoverSums (F : ℝ → ℝ) (s : Set ℝ) : Set ℝ :=
  {r : ℝ | ∃ a b : ℕ → ℝ, s ⊆ ⋃ n, Set.Ioc (a n) (b n) ∧
    HasSum (fun n => max 0 (F (b n) - F (a n))) r}

/-- Outer measure on `ℝ` induced by a continuous CDF `F`. -/
private noncomputable def cdfOuter (F : ℝ → ℝ) (s : Set ℝ) : ℝ :=
  sInf (cdfCoverSums F s)

private lemma cdfCoverSums_one_mem {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) (s : Set ℝ) :
    (1 : ℝ) ∈ cdfCoverSums F s := by
  let a : ℕ → ℝ := fun k => if k % 2 = 0 then ((k / 2 : ℕ) : ℝ) else -((k / 2 : ℕ) : ℝ) - 1
  let b : ℕ → ℝ := fun k => a k + 1
  refine ⟨a, b, ?_, ?_⟩
  · intro x _
    simp only [Set.mem_iUnion, Set.mem_Ioc]
    by_cases hx : 0 < x
    · let n := Nat.ceil x - 1
      refine ⟨2 * n, ?_⟩
      have hceil_pos : 1 ≤ Nat.ceil x := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx).ne'
      have h1 : (n : ℝ) < x := by
        have hlt : n < Nat.ceil x := by omega
        exact Nat.lt_ceil.mp hlt
      have h2 : x ≤ (n : ℝ) + 1 := by
        have hcast : (n : ℝ) + 1 = (Nat.ceil x : ℝ) := by
          simp only [n]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]; ring
        rw [hcast]; exact Nat.le_ceil x
      have hmod : (2 * n) % 2 = 0 := by omega
      have hdiv : (2 * n) / 2 = n := by omega
      simp only [b, a, hmod, ↓reduceIte, hdiv]
      exact ⟨h1, h2⟩
    · push_neg at hx
      let n := Nat.floor (-x)
      refine ⟨2 * n + 1, ?_⟩
      have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * n + 1) / 2 = n := by omega
      simp only [b, a, hmod, ↓reduceIte, hdiv]
      have h1 : (n : ℝ) ≤ -x := Nat.floor_le (by linarith)
      have h2 : -x < (n : ℝ) + 1 := Nat.lt_floor_add_one (-x)
      exact ⟨by linarith, by linarith⟩
  · have hnonneg : ∀ k : ℕ, 0 ≤ max 0 (F (b k) - F (a k)) := fun k => le_max_left _ _
    have hmax_eq : ∀ k : ℕ, max 0 (F (b k) - F (a k)) = F (b k) - F (a k) := fun k =>
      max_eq_right (sub_nonneg.mpr (hmono (by simp only [b]; linarith)))
    have h2N : ∀ N : ℕ, ∑ k ∈ Finset.range (2 * N), max 0 (F (b k) - F (a k)) =
        F (N : ℝ) - F (-(N : ℝ)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        have h2s : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
        rw [h2s, Finset.sum_range_succ, Finset.sum_range_succ, ih, hmax_eq, hmax_eq]
        have h1 : a (2 * N) = (N : ℝ) := by simp [a]
        have h2 : b (2 * N) = (N : ℝ) + 1 := by simp [b, h1]
        have h3 : a (2 * N + 1) = -(N : ℝ) - 1 := by
          have hm : (2 * N + 1) % 2 ≠ 0 := by omega
          have hd : (2 * N + 1) / 2 = N := by omega
          simp [a, hm, hd]
        have h4 : b (2 * N + 1) = -(N : ℝ) := by simp [b, h3]
        rw [h1, h2, h3, h4]
        push_cast; ring
    have hF01 : ∀ x : ℝ, 0 ≤ F x ∧ F x ≤ 1 := fun x =>
      ⟨le_of_tendsto hbot (eventually_atBot.mpr ⟨x, fun y hy => hmono hy⟩),
       ge_of_tendsto htop (eventually_atTop.mpr ⟨x, fun y hy => hmono hy⟩)⟩
    have hmono_part : Monotone (fun M : ℕ => ∑ k ∈ Finset.range M, max 0 (F (b k) - F (a k))) :=
      monotone_nat_of_le_succ fun M => by rw [Finset.sum_range_succ]; linarith [hnonneg M]
    have hbdd_part : ∀ M : ℕ, ∑ k ∈ Finset.range M, max 0 (F (b k) - F (a k)) ≤ 1 := fun M => by
      have hle : M ≤ 2 * M := by omega
      calc ∑ k ∈ Finset.range M, max 0 (F (b k) - F (a k))
          ≤ ∑ k ∈ Finset.range (2 * M), max 0 (F (b k) - F (a k)) := hmono_part hle
        _ = F (M : ℝ) - F (-(M : ℝ)) := h2N M
        _ ≤ 1 := by linarith [(hF01 (M : ℝ)).2, (hF01 (-(M : ℝ))).1]
    have ht_even : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (2 * N), max 0 (F (b k) - F (a k)))
        atTop (𝓝 1) := by
      simp_rw [h2N]
      have h1 : Tendsto (fun N : ℕ => F (N : ℝ)) atTop (𝓝 1) := htop.comp tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun N : ℕ => F (-(N : ℝ))) atTop (𝓝 0) :=
        hbot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      simpa using h1.sub h2
    have hsup := tendsto_atTop_ciSup hmono_part ⟨1, by rintro _ ⟨M, rfl⟩; exact hbdd_part M⟩
    have hsub := hsup.comp (tendsto_atTop_mono (fun N => by omega : ∀ N : ℕ, N ≤ 2 * N) tendsto_id)
    have heq1 : (⨆ M : ℕ, ∑ k ∈ Finset.range M, max 0 (F (b k) - F (a k))) = 1 :=
      tendsto_nhds_unique hsub ht_even
    rw [heq1] at hsup
    exact (hasSum_iff_tendsto_nat_of_nonneg hnonneg 1).mpr hsup

private lemma cdfCoverSums_bddBelow (F : ℝ → ℝ) (s : Set ℝ) : BddBelow (cdfCoverSums F s) :=
  ⟨0, by rintro r ⟨a, b, _, hr⟩; exact hr.nonneg fun n => le_max_left _ _⟩

private lemma cdfOuter_nonneg {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) (s : Set ℝ) :
    0 ≤ cdfOuter F s :=
  le_csInf ⟨1, cdfCoverSums_one_mem hmono hbot htop s⟩ (by rintro _ ⟨_, _, _, hr⟩; exact hr.nonneg fun _ => le_max_left _ _)

private lemma cdfOuter_le_one {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) (s : Set ℝ) :
    cdfOuter F s ≤ 1 :=
  csInf_le (cdfCoverSums_bddBelow F s) (cdfCoverSums_one_mem hmono hbot htop s)

private lemma cdfOuter_empty {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) :
    cdfOuter F ∅ = 0 := by
  apply le_antisymm _ (cdfOuter_nonneg hmono hbot htop ∅)
  refine csInf_le (cdfCoverSums_bddBelow F ∅) ⟨fun _ => 0, fun _ => 0, Set.empty_subset _, ?_⟩
  simpa using hasSum_zero

private lemma cdfOuter_mono {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) {s t : Set ℝ} (hst : s ⊆ t) :
    cdfOuter F s ≤ cdfOuter F t := by
  refine le_csInf ⟨1, cdfCoverSums_one_mem hmono hbot htop t⟩ ?_
  rintro r ⟨a, b, hcov, hr⟩
  exact csInf_le (cdfCoverSums_bddBelow F s) ⟨a, b, hst.trans hcov, hr⟩

private lemma cdfOuter_exists_cover {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) (s : Set ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a b : ℕ → ℝ) (r : ℝ), s ⊆ ⋃ n, Set.Ioc (a n) (b n) ∧
      HasSum (fun n => max 0 (F (b n) - F (a n))) r ∧ r < cdfOuter F s + ε := by
  obtain ⟨r, hr_mem, hr_lt⟩ := (csInf_lt_iff (cdfCoverSums_bddBelow F s)
    ⟨1, cdfCoverSums_one_mem hmono hbot htop s⟩).mp (by linarith : cdfOuter F s < cdfOuter F s + ε)
  rcases hr_mem with ⟨a, b, hcov, hsum⟩
  exact ⟨a, b, r, hcov, hsum, hr_lt⟩

/-- Countable subadditivity of `cdfOuter F`. -/
private lemma cdfOuter_iUnion_le {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1))
    {s : ℕ → Set ℝ} {L : ℝ} (hL : HasSum (fun k => cdfOuter F (s k)) L) :
    cdfOuter F (⋃ k, s k) ≤ L := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hcov : ∀ k : ℕ, ∃ (a b : ℕ → ℝ) (r : ℝ), s k ⊆ ⋃ n, Set.Ioc (a n) (b n) ∧
      HasSum (fun n => max 0 (F (b n) - F (a n))) r ∧
      r < cdfOuter F (s k) + ε * (1 / 2 : ℝ) ^ (k + 1) := fun k =>
    cdfOuter_exists_cover hmono hbot htop (s k) (by positivity)
  choose a b r hsub hsum hlt using hcov
  -- Geometric series ∑ ε * (1/2)^(k+1) = ε!
  have hgeom : HasSum (fun k : ℕ => ε * (1 / 2 : ℝ) ^ (k + 1)) ε := by
    have h1 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have h2 : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rw [h2] at h1
    have h3 : (fun k : ℕ => ε * (1 / 2 : ℝ) ^ (k + 1)) = fun k => (ε / 2) * (1 / 2 : ℝ) ^ k := by
      ext k; rw [pow_succ]; ring
    rw [h3]
    simpa [div_mul_cancel₀] using h1.mul_left (ε / 2)
  have hbound_r : ∀ K : ℕ, ∑ k ∈ Finset.range K, r k ≤ L + ε := fun K => by
    calc ∑ k ∈ Finset.range K, r k
        ≤ ∑ k ∈ Finset.range K, (cdfOuter F (s k) + ε * (1 / 2 : ℝ) ^ (k + 1)) :=
          Finset.sum_le_sum fun k _ => (hlt k).le
      _ ≤ L + ε := hasSum_finset_sum_le (hL.add hgeom)
          (fun k => add_nonneg (cdfOuter_nonneg hmono hbot htop _) (by positivity)) (Finset.range K)
  -- Reindex double family (k, n) via Nat.unpair!
  let A : ℕ → ℝ := fun m => a (Nat.unpair m).1 (Nat.unpair m).2
  let B : ℕ → ℝ := fun m => b (Nat.unpair m).1 (Nat.unpair m).2
  let W : ℕ → ℝ := fun m => max 0 (F (B m) - F (A m))
  have hW_bdd : ∀ M : ℕ, ∑ m ∈ Finset.range M, W m ≤ L + ε := by
    intro M
    let S := (Finset.range M).image Nat.unpair
    have hinj : ∀ m₁ ∈ Finset.range M, ∀ m₂ ∈ Finset.range M, Nat.unpair m₁ = Nat.unpair m₂ → m₁ = m₂ :=
      fun m₁ _ m₂ _ h => by simpa using congrArg (fun p : ℕ × ℕ => Nat.pair p.1 p.2) h
    have hsumS : ∑ m ∈ Finset.range M, W m =
        ∑ p ∈ S, max 0 (F (b p.1 p.2) - F (a p.1 p.2)) := by
      rw [Finset.sum_image (fun x hx y hy h => hinj x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) h)]
    rw [hsumS]
    let K := M + 1
    have hSsub : S ⊆ Finset.range K ×ˢ Finset.range K := by
      intro p hp
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
      have hm' := Finset.mem_range.mp hm
      have h1 : (Nat.unpair m).1 ≤ m := Nat.unpair_left_le m
      have h2 : (Nat.unpair m).2 ≤ m := Nat.unpair_right_le m
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    calc ∑ p ∈ S, max 0 (F (b p.1 p.2) - F (a p.1 p.2))
        ≤ ∑ p ∈ Finset.range K ×ˢ Finset.range K, max 0 (F (b p.1 p.2) - F (a p.1 p.2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ => le_max_left _ _
      _ = ∑ k ∈ Finset.range K, ∑ n ∈ Finset.range K, max 0 (F (b k n) - F (a k n)) :=
          Finset.sum_product _ _ _
      _ ≤ ∑ k ∈ Finset.range K, r k :=
          Finset.sum_le_sum fun k _ => hasSum_finset_sum_le (hsum k) (fun _ => le_max_left _ _) _
      _ ≤ L + ε := hbound_r K
  obtain ⟨hW_sum, hW_le⟩ := summable_of_nonneg_bdd_range (fun m => le_max_left _ _) hW_bdd
  have hcov_all : (⋃ k, s k) ⊆ ⋃ m, Set.Ioc (A m) (B m) := by
    intro x hx
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (hsub k hxk)
    refine Set.mem_iUnion.mpr ⟨Nat.pair k n, ?_⟩
    simpa [A, B, Nat.unpair_pair] using hxn
  have hmem : (∑' m, W m) ∈ cdfCoverSums F (⋃ k, s k) := ⟨A, B, hcov_all, hW_sum.hasSum⟩
  exact le_trans (csInf_le (cdfCoverSums_bddBelow F _) hmem) hW_le

private lemma cdfOuter_union_le {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) (s t : Set ℝ) :
    cdfOuter F (s ∪ t) ≤ cdfOuter F s + cdfOuter F t := by
  let f : ℕ → Set ℝ := fun n => match n with | 0 => s | 1 => t | _ => ∅
  have hu : (⋃ n, f n) = s ∪ t := by
    ext x; simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨n, hn⟩; cases n with
      | zero => exact Or.inl hn
      | succ n => cases n with | zero => exact Or.inr hn | succ _ => exact hn.elim
    · rintro (h | h); exact ⟨0, h⟩; exact ⟨1, h⟩
  have hsum : HasSum (fun n => cdfOuter F (f n)) (cdfOuter F s + cdfOuter F t) := by
    have hfin : HasSum (fun n => cdfOuter F (f n)) (∑ n ∈ Finset.range 2, cdfOuter F (f n)) := by
      apply hasSum_sum_of_ne_finset_zero
      intro n hn
      have hge : 2 ≤ n := by have := Finset.mem_range.not.mp hn; omega
      cases n with | zero => omega | succ n => cases n with | zero => omega | succ _ => exact cdfOuter_empty hmono hbot htop
    simpa [Finset.sum_range_succ, f] using hfin
  rw [← hu]
  exact cdfOuter_iUnion_le hmono hbot htop hsum

/-- Carathéodory measurability predicate for `cdfOuter F`. -/
private def IsCarat (F : ℝ → ℝ) (A : Set ℝ) : Prop :=
  ∀ T : Set ℝ, cdfOuter F T = cdfOuter F (T ∩ A) + cdfOuter F (T \ A)

private lemma isCarat_iff {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) (A : Set ℝ) :
    IsCarat F A ↔ ∀ T : Set ℝ, cdfOuter F (T ∩ A) + cdfOuter F (T \ A) ≤ cdfOuter F T := by
  constructor
  · intro h T; exact (h T).ge
  · intro h T
    refine le_antisymm ?_ (h T)
    have hu : T = (T ∩ A) ∪ (T \ A) := (Set.inter_union_diff T A).symm
    conv_lhs => rw [hu]
    exact cdfOuter_union_le hmono hbot htop _ _

private lemma isCarat_empty {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) : IsCarat F ∅ := by
  intro T; simp [cdfOuter_empty hmono hbot htop]

private lemma isCarat_compl {F : ℝ → ℝ} {A : Set ℝ} (hA : IsCarat F A) : IsCarat F Aᶜ := by
  intro T
  have h1 : T ∩ Aᶜ = T \ A := by ext x; simp [Set.mem_diff]
  have h2 : T \ Aᶜ = T ∩ A := by ext x; simp
  rw [h1, h2, add_comm]
  exact hA T

private lemma isCarat_union {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1))
    {A B : Set ℝ} (hA : IsCarat F A) (hB : IsCarat F B) : IsCarat F (A ∪ B) := by
  rw [isCarat_iff hmono hbot htop]
  intro T
  have h1 := hA T
  have h2 := hB (T \ A)
  have h3 : (T \ A) \ B = T \ (A ∪ B) := by ext x; simp [not_or, and_assoc]
  have h4 : T ∩ (A ∪ B) = (T ∩ A) ∪ ((T \ A) ∩ B) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_diff]; tauto
  have h5 := cdfOuter_union_le hmono hbot htop (T ∩ A) ((T \ A) ∩ B)
  rw [← h4] at h5
  rw [h3] at h2
  linarith

private lemma isCarat_diff {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1))
    {A B : Set ℝ} (hA : IsCarat F A) (hB : IsCarat F B) : IsCarat F (A \ B) := by
  have heq : A \ B = (Aᶜ ∪ B)ᶜ := by ext x; simp [not_or]
  rw [heq]
  exact isCarat_compl (isCarat_union hmono hbot htop (isCarat_compl hA) hB)

private lemma isCarat_disjoint_add {F : ℝ → ℝ} {A B : Set ℝ}
    (hA : IsCarat F A) (hdisj : Disjoint A B) (T : Set ℝ) :
    cdfOuter F (T ∩ (A ∪ B)) = cdfOuter F (T ∩ A) + cdfOuter F (T ∩ B) := by
  have h := hA (T ∩ (A ∪ B))
  have h1 : (T ∩ (A ∪ B)) ∩ A = T ∩ A := by ext x; simp; tauto
  have h2 : (T ∩ (A ∪ B)) \ A = T ∩ B := by
    ext x; simp only [Set.mem_diff, Set.mem_inter_iff, Set.mem_union]
    constructor
    · rintro ⟨⟨hxT, hxA | hxB⟩, hnot⟩
      · exact (hnot hxA).elim
      · exact ⟨hxT, hxB⟩
    · rintro ⟨hxT, hxB⟩
      exact ⟨⟨hxT, Or.inr hxB⟩, fun hxA => Set.disjoint_left.mp hdisj hxA hxB⟩
  rw [h1, h2] at h
  exact h

private lemma isCarat_finset_biUnion_add {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1))
    {f : ℕ → Set ℝ} (hf : ∀ n, IsCarat F (f n)) (hdisj : Pairwise (Disjoint on f)) (N : ℕ) (T : Set ℝ) :
    IsCarat F (⋃ k ∈ Finset.range N, f k) ∧
      cdfOuter F (T ∩ ⋃ k ∈ Finset.range N, f k) = ∑ k ∈ Finset.range N, cdfOuter F (T ∩ f k) := by
  induction N with
  | zero =>
    simp [cdfOuter_empty hmono hbot htop, isCarat_empty hmono hbot htop]
  | succ N ih =>
    have hunion : (⋃ k ∈ Finset.range (N + 1), f k) = (⋃ k ∈ Finset.range N, f k) ∪ f N := by
      ext x; simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]
      constructor
      · rintro ⟨k, hk, hxk⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact Or.inl ⟨k, hlt, hxk⟩
        · exact Or.inr hxk
      · rintro (⟨k, hk, hxk⟩ | hxN)
        · exact ⟨k, Nat.lt_succ_of_lt hk, hxk⟩
        · exact ⟨N, Nat.lt_succ_self N, hxN⟩
    have hdisjN : Disjoint (⋃ k ∈ Finset.range N, f k) (f N) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [Set.mem_iUnion, Finset.mem_range] at hx1
      obtain ⟨k, hk, hxk⟩ := hx1
      exact Set.disjoint_left.mp (hdisj (Nat.ne_of_lt hk)) hxk hx2
    rw [hunion, Finset.sum_range_succ]
    exact ⟨isCarat_union hmono hbot htop ih.1 (hf N),
      by rw [isCarat_disjoint_add ih.1 hdisjN T, ih.2]⟩

private lemma isCarat_iUnion_disjoint {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1))
    {f : ℕ → Set ℝ} (hf : ∀ n, IsCarat F (f n)) (hdisj : Pairwise (Disjoint on f)) :
    IsCarat F (⋃ n, f n) ∧ HasSum (fun n => cdfOuter F (f n)) (cdfOuter F (⋃ n, f n)) := by
  have hsum_T : ∀ T : Set ℝ, Summable (fun n => cdfOuter F (T ∩ f n)) ∧
      (∑' n, cdfOuter F (T ∩ f n)) + cdfOuter F (T \ ⋃ n, f n) ≤ cdfOuter F T := by
    intro T
    have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, cdfOuter F (T ∩ f k) + cdfOuter F (T \ ⋃ n, f n) ≤
        cdfOuter F T := fun N => by
      obtain ⟨hCN, haddN⟩ := isCarat_finset_biUnion_add hmono hbot htop hf hdisj N T
      have hsub : T \ (⋃ n, f n) ⊆ T \ (⋃ k ∈ Finset.range N, f k) := by
        intro x ⟨hxT, hnot⟩
        exact ⟨hxT, fun h => hnot (by
          simp only [Set.mem_iUnion, Finset.mem_range] at h
          obtain ⟨k, _, hxk⟩ := h; exact Set.mem_iUnion.mpr ⟨k, hxk⟩)⟩
      have hle := cdfOuter_mono hmono hbot htop hsub
      have hsplit := hCN T
      linarith
    have hbdd : ∀ N : ℕ, ∑ k ∈ Finset.range N, cdfOuter F (T ∩ f k) ≤ cdfOuter F T := fun N => by
      linarith [hpart N, cdfOuter_nonneg hmono hbot htop (T \ ⋃ n, f n)]
    obtain ⟨hsumm, _⟩ := summable_of_nonneg_bdd_range
      (fun n => cdfOuter_nonneg hmono hbot htop _) hbdd
    refine ⟨hsumm, ?_⟩
    have ht := hsumm.hasSum.tendsto_sum_nat.add_const (cdfOuter F (T \ ⋃ n, f n))
    exact le_of_tendsto ht (Eventually.of_forall hpart)
  have hcarat : IsCarat F (⋃ n, f n) := by
    rw [isCarat_iff hmono hbot htop]
    intro T
    obtain ⟨hsumm, hleT⟩ := hsum_T T
    have hsub : cdfOuter F (T ∩ ⋃ n, f n) ≤ ∑' n, cdfOuter F (T ∩ f n) := by
      have hu : T ∩ (⋃ n, f n) = ⋃ n, (T ∩ f n) := Set.inter_iUnion _ _
      rw [hu]
      exact cdfOuter_iUnion_le hmono hbot htop hsumm.hasSum
    linarith
  have hhas : HasSum (fun n => cdfOuter F (f n)) (cdfOuter F (⋃ n, f n)) := by
    obtain ⟨hsumm, hleU⟩ := hsum_T (⋃ n, f n)
    have heq_f : ∀ n, (⋃ k, f k) ∩ f n = f n := fun n =>
      Set.inter_eq_right.mpr (Set.subset_iUnion f n)
    simp_rw [heq_f] at hsumm hleU
    have hdiff0 : cdfOuter F ((⋃ n, f n) \ ⋃ n, f n) = 0 := by
      rw [Set.diff_self]; exact cdfOuter_empty hmono hbot htop
    rw [hdiff0, add_zero] at hleU
    have hgeU := cdfOuter_iUnion_le hmono hbot htop hsumm.hasSum
    have heq : (∑' n, cdfOuter F (f n)) = cdfOuter F (⋃ n, f n) := le_antisymm hleU hgeU
    rw [← heq]; exact hsumm.hasSum
  exact ⟨hcarat, hhas⟩

private lemma isCarat_iUnion {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1))
    {f : ℕ → Set ℝ} (hf : ∀ n, IsCarat F (f n)) : IsCarat F (⋃ n, f n) := by
  let g : ℕ → Set ℝ := fun n => f n \ ⋃ k ∈ Finset.range n, f k
  have hfin : ∀ N : ℕ, IsCarat F (⋃ k ∈ Finset.range N, f k) := fun N => by
    induction N with
    | zero => simpa using isCarat_empty hmono hbot htop
    | succ N ih =>
      have hu : (⋃ k ∈ Finset.range (N + 1), f k) = (⋃ k ∈ Finset.range N, f k) ∪ f N := by
        ext x; simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]
        constructor
        · rintro ⟨k, hk, hxk⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · exact Or.inl ⟨k, hlt, hxk⟩
          · exact Or.inr hxk
        · rintro (⟨k, hk, hxk⟩ | hxN)
          · exact ⟨k, Nat.lt_succ_of_lt hk, hxk⟩
          · exact ⟨N, Nat.lt_succ_self N, hxN⟩
      rw [hu]; exact isCarat_union hmono hbot htop ih (hf N)
  have hg : ∀ n, IsCarat F (g n) := fun n => isCarat_diff hmono hbot htop (hf n) (hfin n)
  have hdisj : Pairwise (Disjoint on g) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (by omega)).symm
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro x hxi hxj
    exact hxj.2 (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hlt, hxi.1⟩)
  have hu : (⋃ n, f n) = ⋃ n, g n := by
    ext x; simp only [Set.mem_iUnion]
    constructor
    · intro h
      classical
      refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
      simp only [Set.mem_iUnion, Finset.mem_range, not_exists]
      intro k hk hxk
      exact Nat.find_min h hk hxk
    · rintro ⟨n, hxn⟩; exact ⟨n, hxn.1⟩
  rw [hu]
  exact (isCarat_iUnion_disjoint hmono hbot htop hg hdisj).1

/-- Every half-line `Set.Iic c` is Carathéodory measurable for `cdfOuter F`. -/
private lemma isCarat_Iic {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) (c : ℝ) :
    IsCarat F (Set.Iic c) := by
  rw [isCarat_iff hmono hbot htop]
  intro T
  refine le_csInf ⟨1, cdfCoverSums_one_mem hmono hbot htop T⟩ ?_
  rintro r ⟨a, b, hcov, hr⟩
  let u : ℕ → ℝ := fun n => max 0 (F (min (b n) c) - F (a n))
  let v : ℕ → ℝ := fun n => max 0 (F (b n) - F (max (a n) c))
  have huv : ∀ n, u n + v n = max 0 (F (b n) - F (a n)) := fun n => by
    simp only [u, v]
    rcases le_total (b n) (a n) with hba | hab
    · have h1 : F (min (b n) c) - F (a n) ≤ 0 := sub_nonpos.mpr (hmono (le_trans (min_le_left _ _) hba))
      have h2 : F (b n) - F (max (a n) c) ≤ 0 := sub_nonpos.mpr (hmono (le_trans hba (le_max_left _ _)))
      have h3 : F (b n) - F (a n) ≤ 0 := sub_nonpos.mpr (hmono hba)
      rw [max_eq_left h1, max_eq_left h2, max_eq_left h3, add_zero]
    · rcases le_total (b n) c with hbc | hcb
      · rw [min_eq_left hbc]
        have h2 : F (b n) - F (max (a n) c) ≤ 0 := sub_nonpos.mpr (hmono (le_trans hbc (le_max_right _ _)))
        rw [max_eq_left h2, add_zero]
      · rcases le_total c (a n) with hca | hac
        · rw [max_eq_left hca]
          have h1 : F (min (b n) c) - F (a n) ≤ 0 := sub_nonpos.mpr (hmono (le_trans (min_le_right _ _) hca))
          rw [max_eq_left h1, zero_add]
        · rw [min_eq_right hcb, max_eq_right hac]
          have h1 : 0 ≤ F c - F (a n) := sub_nonneg.mpr (hmono hac)
          have h2 : 0 ≤ F (b n) - F c := sub_nonneg.mpr (hmono hcb)
          have h3 : 0 ≤ F (b n) - F (a n) := sub_nonneg.mpr (hmono hab)
          rw [max_eq_right h1, max_eq_right h2, max_eq_right h3]
          ring
  have hu_summ : Summable u :=
    Summable.of_nonneg_of_le (fun n => le_max_left _ _)
      (fun n => by linarith [huv n, le_max_left (0 : ℝ) (F (b n) - F (max (a n) c))]) hr.summable
  have hv_summ : Summable v :=
    Summable.of_nonneg_of_le (fun n => le_max_left _ _)
      (fun n => by linarith [huv n, le_max_left (0 : ℝ) (F (min (b n) c) - F (a n))]) hr.summable
  have hcov1 : T ∩ Set.Iic c ⊆ ⋃ n, Set.Ioc (a n) (min (b n) c) := by
    rintro x ⟨hxT, hxc⟩
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (hcov hxT)
    exact Set.mem_iUnion.mpr ⟨n, hxn.1, le_min hxn.2 hxc⟩
  have hcov2 : T \ Set.Iic c ⊆ ⋃ n, Set.Ioc (max (a n) c) (b n) := by
    rintro x ⟨hxT, hxc⟩
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (hcov hxT)
    have hcx : c < x := not_le.mp hxc
    exact Set.mem_iUnion.mpr ⟨n, max_lt hxn.1 hcx, hxn.2⟩
  have h1 : cdfOuter F (T ∩ Set.Iic c) ≤ ∑' n, u n :=
    csInf_le (cdfCoverSums_bddBelow F _) ⟨a, fun n => min (b n) c, hcov1, hu_summ.hasSum⟩
  have h2 : cdfOuter F (T \ Set.Iic c) ≤ ∑' n, v n :=
    csInf_le (cdfCoverSums_bddBelow F _) ⟨fun n => max (a n) c, b, hcov2, hv_summ.hasSum⟩
  have hsum_eq : (∑' n, u n) + (∑' n, v n) = r := by
    have hadd := hu_summ.hasSum.add hv_summ.hasSum
    have heq : (fun n => u n + v n) = fun n => max 0 (F (b n) - F (a n)) := funext huv
    rw [heq] at hadd
    exact hadd.unique hr
  linarith

/-- Every Borel measurable set on `ℝ` is Carathéodory measurable for `cdfOuter F`. -/
private lemma isCarat_of_measurableSet {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1))
    {s : Set ℝ} (hs : MeasurableSet s) : IsCarat F s := by
  rw [borelReal_eq_generateFrom_Iic] at hs
  induction hs with
  | basic u hu =>
    rcases hu with ⟨c, rfl⟩
    exact isCarat_Iic hmono hbot htop c
  | empty => exact isCarat_empty hmono hbot htop
  | compl u _ ih => exact isCarat_compl ih
  | iUnion f _ ih => exact isCarat_iUnion hmono hbot htop ih

/-- Finite open-interval covering inequality used in Heine-Borel lower bound for `cdfOuter`. -/
private lemma cdf_finset_cover_le {F : ℝ → ℝ} (hmono : Monotone F)
    (c d : ℕ → ℝ) (S : Finset ℕ) :
    ∀ x y : ℝ, x ≤ y → Set.Icc x y ⊆ ⋃ n ∈ S, Set.Ioo (c n) (d n) →
      F y - F x ≤ ∑ n ∈ S, max 0 (F (d n) - F (c n)) := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h m ih =>
    intro x y hxy hcov
    have hxmem : x ∈ ⋃ n ∈ S, Set.Ioo (c n) (d n) := hcov ⟨le_rfl, hxy⟩
    simp only [Set.mem_iUnion] at hxmem
    obtain ⟨k, hkS, hcx, hxd⟩ := hxmem
    rcases le_total y (d k) with hyd | hdy
    · have hle : F y - F x ≤ max 0 (F (d k) - F (c k)) :=
        le_trans (sub_le_sub (hmono hyd) (hmono hcx.le)) (le_max_right _ _)
      exact le_trans hle (Finset.single_le_sum (f := fun n => max 0 (F (d n) - F (c n))) (fun n _ => le_max_left _ _) hkS)
    · have hsub : Set.Icc (d k) y ⊆ ⋃ n ∈ S.erase k, Set.Ioo (c n) (d n) := by
        intro z hz
        have hzmem : z ∈ ⋃ n ∈ S, Set.Ioo (c n) (d n) := hcov ⟨le_trans hxd.le hz.1, hz.2⟩
        simp only [Set.mem_iUnion] at hzmem ⊢
        obtain ⟨n, hnS, hcn, hnd⟩ := hzmem
        have hnk : n ≠ k := by rintro rfl; linarith [hz.1]
        exact ⟨n, Finset.mem_erase.mpr ⟨hnk, hnS⟩, hcn, hnd⟩
      have hcard_lt : (S.erase k).card < m := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hkS
      have hrec := ih _ hcard_lt (S.erase k) rfl (d k) y hdy hsub
      have hstep : F (d k) - F x ≤ max 0 (F (d k) - F (c k)) :=
        le_trans (sub_le_sub_left (hmono hcx.le) _) (le_max_right _ _)
      rw [← Finset.add_sum_erase S (fun n => max 0 (F (d n) - F (c n))) hkS]
      linarith

/-- Exact outer measure of half-open intervals `Ioc a b`: `cdfOuter F (Ioc a b) = F b - F a`. -/
private lemma cdfOuter_Ioc {F : ℝ → ℝ} (hmono : Monotone F) (hcont : Continuous F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1))
    {a b : ℝ} (hab : a ≤ b) :
    cdfOuter F (Set.Ioc a b) = F b - F a := by
  apply le_antisymm
  · -- Upper bound: single interval cover
    let c : ℕ → ℝ := fun n => match n with | 0 => a | _ => 0
    let d : ℕ → ℝ := fun n => match n with | 0 => b | _ => 0
    have hcov : Set.Ioc a b ⊆ ⋃ n, Set.Ioc (c n) (d n) := fun x hx => Set.mem_iUnion.mpr ⟨0, hx⟩
    have hsum : HasSum (fun n => max 0 (F (d n) - F (c n))) (F b - F a) := by
      have hfin : HasSum (fun n => max 0 (F (d n) - F (c n)))
          (∑ n ∈ Finset.range 1, max 0 (F (d n) - F (c n))) := by
        apply hasSum_sum_of_ne_finset_zero
        intro n hn
        have hne : n ≠ 0 := by intro h; subst h; simp at hn
        cases n with | zero => exact (hne rfl).elim | succ _ => simp [c, d]
      simpa [c, d, max_eq_right (sub_nonneg.mpr (hmono hab))] using hfin
    exact csInf_le (cdfCoverSums_bddBelow F _) ⟨c, d, hcov, hsum⟩
  · -- Lower bound via Heine-Borel compactness
    by_cases hba : b = a
    · subst hba; rw [sub_self]; exact cdfOuter_nonneg hmono hbot htop _
    have hab_lt : a < b := lt_of_le_of_ne hab (Ne.symm hba)
    refine le_csInf ⟨1, cdfCoverSums_one_mem hmono hbot htop _⟩ ?_
    rintro r ⟨c, d, hcov, hr⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    -- Pick a' ∈ (a, b] with F a' - F a < ε / 2
    obtain ⟨δa, hδa, hFa⟩ := Metric.continuous_iff.mp hcont a (ε / 2) (by linarith)
    let a' := min b (a + δa / 2)
    have ha_lt : a < a' := lt_min hab_lt (by linarith)
    have ha'_le : a' ≤ b := min_le_left _ _
    have hFa' : F a' - F a < ε / 2 := by
      have hd : dist a' a < δa := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ha_lt)]
        have : a' ≤ a + δa / 2 := min_le_right _ _
        linarith
      have := hFa a' hd
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono ha_lt.le))] at this
      exact this
    -- For each n, pick d' n > d n with F (d' n) - F (d n) < ε * (1/2)^(n+2)
    have hd'_ex : ∀ n : ℕ, ∃ y : ℝ, d n < y ∧ F y - F (d n) < ε * (1 / 2 : ℝ) ^ (n + 2) := by
      intro n
      obtain ⟨δn, hδn, hFn⟩ := Metric.continuous_iff.mp hcont (d n) (ε * (1 / 2 : ℝ) ^ (n + 2)) (by positivity)
      refine ⟨d n + δn / 2, by linarith, ?_⟩
      have hd : dist (d n + δn / 2) (d n) < δn := by
        rw [Real.dist_eq, show d n + δn / 2 - d n = δn / 2 by ring, abs_of_pos (by linarith)]
        linarith
      have := hFn (d n + δn / 2) hd
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono (by linarith)))] at this
      exact this
    choose d' hd'_gt hFd' using hd'_ex
    have hcov_open : Set.Icc a' b ⊆ ⋃ n, Set.Ioo (c n) (d' n) := by
      intro x hx
      have hx_ioc : x ∈ Set.Ioc a b := ⟨lt_of_lt_of_le ha_lt hx.1, hx.2⟩
      obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (hcov hx_ioc)
      exact Set.mem_iUnion.mpr ⟨n, hxn.1, lt_of_le_of_lt hxn.2 (hd'_gt n)⟩
    obtain ⟨S, hS⟩ := isCompact_Icc.elim_finite_subcover (fun n => Set.Ioo (c n) (d' n))
      (fun n => isOpen_Ioo) hcov_open
    have hfin := cdf_finset_cover_le hmono c d' S a' b ha'_le hS
    have hterm : ∀ n : ℕ, max 0 (F (d' n) - F (c n)) ≤
        max 0 (F (d n) - F (c n)) + ε * (1 / 2 : ℝ) ^ (n + 2) := fun n => by
      have hpos : 0 ≤ ε * (1 / 2 : ℝ) ^ (n + 2) := by positivity
      have h1 : F (d' n) - F (c n) ≤ F (d n) - F (c n) + ε * (1 / 2 : ℝ) ^ (n + 2) := by
        linarith [hFd' n]
      exact max_le (by linarith [le_max_left (0 : ℝ) (F (d n) - F (c n))])
        (by linarith [le_max_right (0 : ℝ) (F (d n) - F (c n))])
    have hgeom : HasSum (fun n : ℕ => ε * (1 / 2 : ℝ) ^ (n + 2)) (ε / 2) := by
      have h1 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      have h2 : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
      rw [h2] at h1
      have h3 : (fun n : ℕ => ε * (1 / 2 : ℝ) ^ (n + 2)) = fun n => (ε / 4) * (1 / 2 : ℝ) ^ n := by
        ext n; rw [pow_add]; ring
      rw [h3]
      have h4 := h1.mul_left (ε / 4)
      have h5 : ε / 4 * 2 = ε / 2 := by ring
      rwa [h5] at h4
    have hS_sum : ∑ n ∈ S, max 0 (F (d' n) - F (c n)) ≤ r + ε / 2 := by
      calc ∑ n ∈ S, max 0 (F (d' n) - F (c n))
          ≤ ∑ n ∈ S, (max 0 (F (d n) - F (c n)) + ε * (1 / 2 : ℝ) ^ (n + 2)) :=
            Finset.sum_le_sum fun n _ => hterm n
        _ = (∑ n ∈ S, max 0 (F (d n) - F (c n))) + ∑ n ∈ S, ε * (1 / 2 : ℝ) ^ (n + 2) :=
            Finset.sum_add_distrib
        _ ≤ r + ε / 2 :=
            add_le_add (hasSum_finset_sum_le hr (fun _ => le_max_left _ _) S)
              (hasSum_finset_sum_le hgeom (fun _ => by positivity) S)
    linarith

/-- Probability measure on `(ℝ, borelReal)` constructed from a continuous CDF `F`. -/
noncomputable def probMeasureOfCDF (F : ℝ → ℝ) (hmono : Monotone F) (_hcont : Continuous F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) : SubProbMeasure ℝ where
  prob := cdfOuter F
  prob_nonneg s := cdfOuter_nonneg hmono hbot htop s
  prob_univ_le_one := cdfOuter_le_one hmono hbot htop Set.univ
  prob_empty := cdfOuter_empty hmono hbot htop
  prob_mono _ _ _ _ hst := cdfOuter_mono hmono hbot htop hst
  prob_iUnion _ hf hdisj :=
    (isCarat_iUnion_disjoint hmono hbot htop
      (fun n => isCarat_of_measurableSet hmono hbot htop (hf n)) hdisj).2

lemma probMeasureOfCDF_Ioc {F : ℝ → ℝ} (hmono : Monotone F) (hcont : Continuous F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1))
    {a b : ℝ} (hab : a ≤ b) :
    (probMeasureOfCDF F hmono hcont hbot htop).prob (Set.Ioc a b) = F b - F a :=
  cdfOuter_Ioc hmono hcont hbot htop hab

lemma probMeasureOfCDF_Iic {F : ℝ → ℝ} (hmono : Monotone F) (hcont : Continuous F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) (x : ℝ) :
    (probMeasureOfCDF F hmono hcont hbot htop).prob (Set.Iic x) = F x := by
  let μ := probMeasureOfCDF F hmono hcont hbot htop
  have hu : Set.Iic x = ⋃ n : ℕ, Set.Ioc (x - (n : ℝ) - 1) x := by
    ext t; simp only [Set.mem_Iic, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro htx
      obtain ⟨n, hn⟩ := exists_nat_gt (x - t)
      exact ⟨n, by linarith, htx⟩
    · rintro ⟨_, _, htx⟩; exact htx
  have hmono_s : Monotone (fun n : ℕ => Set.Ioc (x - (n : ℝ) - 1) x) := by
    intro i j hij t ht
    have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact ⟨by linarith [ht.1], ht.2⟩
  have h1 := μ.prob_tendsto_iUnion_mono (fun n => measurableSet_Ioc_real _ _) hmono_s
  rw [← hu] at h1
  have h2 : Tendsto (fun n : ℕ => F x - F (x - (n : ℝ) - 1)) atTop (𝓝 (F x)) := by
    have ht_arg : Tendsto (fun n : ℕ => x - (n : ℝ) - 1) atTop atBot := by
      rw [tendsto_atBot]
      intro M
      obtain ⟨N, hN⟩ := exists_nat_gt (x - M - 1)
      refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have : x - M - 1 < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
      linarith
    simpa using (tendsto_const_nhds (x := F x)).sub (hbot.comp ht_arg)
  have hcongr : ∀ n : ℕ, μ.prob (Set.Ioc (x - (n : ℝ) - 1) x) = F x - F (x - (n : ℝ) - 1) := fun n =>
    probMeasureOfCDF_Ioc hmono hcont hbot htop (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact tendsto_nhds_unique h1 (h2.congr fun n => (hcongr n).symm)

lemma probMeasureOfCDF_univ {F : ℝ → ℝ} (hmono : Monotone F) (hcont : Continuous F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) :
    (probMeasureOfCDF F hmono hcont hbot htop).prob Set.univ = 1 := by
  let μ := probMeasureOfCDF F hmono hcont hbot htop
  have hu : (Set.univ : Set ℝ) = ⋃ n : ℕ, Set.Iic (n : ℝ) := by
    ext x; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Iic, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_gt x; exact ⟨n, hn.le⟩
  have hmono_s : Monotone (fun n : ℕ => Set.Iic (n : ℝ)) := by
    intro i j hij x hx
    change x ≤ (j : ℝ)
    exact le_trans (show x ≤ (i : ℝ) from hx) (Nat.cast_le.mpr hij)
  have h1 := μ.prob_tendsto_iUnion_mono (fun n => measurableSet_Iic_real _) hmono_s
  rw [← hu] at h1
  have h2 : Tendsto (fun n : ℕ => F (n : ℝ)) atTop (𝓝 1) := htop.comp tendsto_natCast_atTop_atTop
  exact tendsto_nhds_unique h1 (h2.congr fun n => (probMeasureOfCDF_Iic hmono hcont hbot htop (n : ℝ)).symm)

lemma probMeasureOfCDF_Ioi {F : ℝ → ℝ} (hmono : Monotone F) (hcont : Continuous F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) (x : ℝ) :
    (probMeasureOfCDF F hmono hcont hbot htop).prob (Set.Ioi x) = 1 - F x := by
  have heq : Set.Ioi x = (Set.Iic x)ᶜ := by ext t; simp
  rw [heq, (probMeasureOfCDF F hmono hcont hbot htop).prob_compl (measurableSet_Iic_real x),
    probMeasureOfCDF_univ, probMeasureOfCDF_Iic]

lemma probMeasureOfCDF_singleton {F : ℝ → ℝ} (hmono : Monotone F) (hcont : Continuous F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) (x : ℝ) :
    (probMeasureOfCDF F hmono hcont hbot htop).prob {x} = 0 := by
  let μ := probMeasureOfCDF F hmono hcont hbot htop
  have hi : ({x} : Set ℝ) = ⋂ n : ℕ, Set.Ioc (x - 1 / ((n : ℝ) + 1)) x := by
    ext t; simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_Ioc]
    constructor
    · rintro rfl n; exact ⟨by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity], le_rfl⟩
    · intro h
      apply le_antisymm (h 0).2
      by_contra hlt; push_neg at hlt
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (x - t))
      have hpos : 0 < x - t := sub_pos.mpr hlt
      have hinv : 1 / ((n : ℝ) + 1) < x - t := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hpos).mp (by linarith : 1 / (x - t) < (n : ℝ) + 1)
        linarith
      linarith [(h n).1]
  have hanti : Antitone (fun n : ℕ => Set.Ioc (x - 1 / ((n : ℝ) + 1)) x) := by
    intro i j hij t ht
    have hle : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hij) le_rfl)
    exact ⟨by linarith [ht.1], ht.2⟩
  have h1 := μ.prob_tendsto_iInter_anti (fun n => measurableSet_Ioc_real _ _) hanti
  rw [← hi] at h1
  have harg : Tendsto (fun n : ℕ => x - 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds (x := x)).sub h0
  have h2 : Tendsto (fun n : ℕ => F x - F (x - 1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := F x)).sub (hcont.continuousAt.tendsto.comp harg)
  exact tendsto_nhds_unique h1 (h2.congr fun n =>
    (probMeasureOfCDF_Ioc hmono hcont hbot htop (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])).symm)

lemma probMeasureOfCDF_Ioo {F : ℝ → ℝ} (hmono : Monotone F) (hcont : Continuous F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1))
    {a b : ℝ} (hab : a ≤ b) :
    (probMeasureOfCDF F hmono hcont hbot htop).prob (Set.Ioo a b) = F b - F a := by
  by_cases hba : b = a
  · subst hba; simp [(probMeasureOfCDF F hmono hcont hbot htop).prob_empty]
  have hab_lt : a < b := lt_of_le_of_ne hab (Ne.symm hba)
  have hdiff : Set.Ioo a b = Set.Ioc a b \ {b} := by
    ext x; simp only [Set.mem_Ioo, Set.mem_diff, Set.mem_Ioc, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le⟩, h2.ne⟩
    · rintro ⟨⟨h1, h2⟩, hne⟩; exact ⟨h1, lt_of_le_of_ne h2 hne⟩
  rw [hdiff, (probMeasureOfCDF F hmono hcont hbot htop).prob_diff
      (measurableSet_Ioc_real a b) (measurableSet_singleton_real b) (by intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact ⟨hab_lt, le_rfl⟩),
    probMeasureOfCDF_Ioc hmono hcont hbot htop hab, probMeasureOfCDF_singleton, sub_zero]

lemma probMeasureOfCDF_Iio {F : ℝ → ℝ} (hmono : Monotone F) (hcont : Continuous F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) (x : ℝ) :
    (probMeasureOfCDF F hmono hcont hbot htop).prob (Set.Iio x) = F x := by
  have hdiff : Set.Iio x = Set.Iic x \ {x} := by
    ext t; simp only [Set.mem_Iio, Set.mem_diff, Set.mem_Iic, Set.mem_singleton_iff]
    constructor
    · intro h; exact ⟨h.le, h.ne⟩
    · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h1 h2
  rw [hdiff, (probMeasureOfCDF F hmono hcont hbot htop).prob_diff
      (measurableSet_Iic_real x) (measurableSet_singleton_real x) (by simp),
    probMeasureOfCDF_Iic, probMeasureOfCDF_singleton, sub_zero]

lemma probMeasureOfCDF_Ici {F : ℝ → ℝ} (hmono : Monotone F) (hcont : Continuous F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) (x : ℝ) :
    (probMeasureOfCDF F hmono hcont hbot htop).prob (Set.Ici x) = 1 - F x := by
  have hcompl : Set.Ici x = (Set.Iio x)ᶜ := by ext t; simp
  rw [hcompl, (probMeasureOfCDF F hmono hcont hbot htop).prob_compl (measurableSet_Iio_real x),
    probMeasureOfCDF_univ, probMeasureOfCDF_Iio]

end CaratheodoryCDF

section ParetoAndNormal

/-- Standard `Pareto(1)` CDF: `0` for `x ≤ 1`, `1 - 1 / x` for `x > 1`. -/
noncomputable def paretoCDF (x : ℝ) : ℝ :=
  if x ≤ 1 then 0 else 1 - 1 / x

lemma paretoCDF_eq_max (x : ℝ) : paretoCDF x = 1 - 1 / max 1 x := by
  unfold paretoCDF
  by_cases hx : x ≤ 1
  · rw [if_pos hx, max_eq_left hx]; norm_num
  · rw [if_neg hx, max_eq_right (le_of_not_ge hx)]

lemma paretoCDF_mono : Monotone paretoCDF := by
  intro x y hxy
  rw [paretoCDF_eq_max, paretoCDF_eq_max]
  have h1 : (0 : ℝ) < max 1 x := lt_of_lt_of_le one_pos (le_max_left 1 x)
  have h2 : max 1 x ≤ max 1 y := max_le_max_left 1 hxy
  linarith [one_div_le_one_div_of_le h1 h2]

lemma paretoCDF_continuous : Continuous paretoCDF := by
  have heq : paretoCDF = fun x => 1 - 1 / max 1 x := funext paretoCDF_eq_max
  rw [heq]
  refine continuous_const.sub (continuous_const.div (continuous_const.max continuous_id) fun x => ?_)
  exact (lt_of_lt_of_le one_pos (le_max_left 1 x)).ne'

lemma paretoCDF_tendsto_atBot : Tendsto paretoCDF atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (1 : ℝ)] with x hx
  simp [paretoCDF, hx]

lemma paretoCDF_tendsto_atTop : Tendsto paretoCDF atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => 1 - 1 / x) atTop (𝓝 1) := by
    simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  simp [paretoCDF, not_le.mpr hx]

/-- Exact standard `Pareto(1)` probability measure on `ℝ`. -/
noncomputable def pareto1 : SubProbMeasure ℝ :=
  probMeasureOfCDF paretoCDF paretoCDF_mono paretoCDF_continuous
    paretoCDF_tendsto_atBot paretoCDF_tendsto_atTop

lemma pareto1_univ : pareto1.prob Set.univ = 1 :=
  probMeasureOfCDF_univ _ _ _ _

lemma pareto1_Iic (x : ℝ) : pareto1.prob (Set.Iic x) = paretoCDF x :=
  probMeasureOfCDF_Iic _ _ _ _ x

lemma pareto1_Ioi (x : ℝ) : pareto1.prob (Set.Ioi x) = 1 / max 1 x := by
  rw [pareto1, probMeasureOfCDF_Ioi, paretoCDF_eq_max]; ring

lemma pareto1_Ioi_of_ge_one {x : ℝ} (hx : 1 ≤ x) : pareto1.prob (Set.Ioi x) = 1 / x := by
  rw [pareto1_Ioi, max_eq_right hx]

lemma pareto1_Ioi_of_le_one {x : ℝ} (hx : x ≤ 1) : pareto1.prob (Set.Ioi x) = 1 := by
  rw [pareto1_Ioi, max_eq_left hx, div_one]

lemma pareto1_Ici_of_ge_one {x : ℝ} (hx : 1 ≤ x) : pareto1.prob (Set.Ici x) = 1 / x := by
  rw [pareto1, probMeasureOfCDF_Ici, paretoCDF_eq_max, max_eq_right hx]; ring

/-- Exact standard normal `N(0, 1)` probability measure on `ℝ`. -/
noncomputable def stdNormal : SubProbMeasure ℝ :=
  probMeasureOfCDF normalCDF normalCDF_strictMono.monotone normalCDF_continuous
    normalCDF_tendsto_atBot normalCDF_tendsto_atTop

lemma stdNormal_univ : stdNormal.prob Set.univ = 1 :=
  probMeasureOfCDF_univ _ _ _ _

lemma stdNormal_Iic (x : ℝ) : stdNormal.prob (Set.Iic x) = normalCDF x :=
  probMeasureOfCDF_Iic _ _ _ _ x

lemma stdNormal_Ioi (x : ℝ) : stdNormal.prob (Set.Ioi x) = 1 - normalCDF x :=
  probMeasureOfCDF_Ioi _ _ _ _ x

lemma stdNormal_Ioc {a b : ℝ} (hab : a ≤ b) :
    stdNormal.prob (Set.Ioc a b) = normalCDF b - normalCDF a :=
  probMeasureOfCDF_Ioc _ _ _ _ hab

lemma stdNormal_Ioo {a b : ℝ} (hab : a ≤ b) :
    stdNormal.prob (Set.Ioo a b) = normalCDF b - normalCDF a :=
  probMeasureOfCDF_Ioo _ _ _ _ hab

lemma stdNormal_singleton (x : ℝ) : stdNormal.prob {x} = 0 :=
  probMeasureOfCDF_singleton _ _ _ _ x

/-- Reflection invariance of `stdNormal`: `-Z ~ Z`. -/
lemma stdNormal_neg :
    SubProbEq (stdNormal.map (fun x : ℝ => -x) (measurable_of_continuous_real continuous_neg))
      stdNormal := by
  refine SubProbMeasure.ext_of_Iic ?_ fun c => ?_
  · exact stdNormal_univ.trans stdNormal_univ.symm
  · change stdNormal.prob ((fun x : ℝ => -x) ⁻¹' Set.Iic c) = stdNormal.prob (Set.Iic c)
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iic c = Set.Ici (-c) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]; constructor <;> intro h <;> linarith
    rw [hpre, stdNormal, probMeasureOfCDF_Ici, probMeasureOfCDF_Iic, normalCDF_neg]
    ring

/-- Standard i.i.d. `N`-dimensional Gaussian probability measure `N(0, I_N)` on `Fin N → ℝ`. -/
noncomputable def stdNormalPi (N : ℕ) : SubProbMeasure (Fin N → ℝ) :=
  iidSubProb stdNormal N

lemma stdNormalPi_univ (N : ℕ) : (stdNormalPi N).prob Set.univ = 1 := by
  rw [stdNormalPi, iidSubProb_univ, stdNormal_univ, one_pow]

end ParetoAndNormal

section OrthogonalInvariance

/-! #### Exact Riemann Integral Representation & `O(N)` Rotational Invariance of `stdNormalPi` -/

lemma riemannInt_eq_zero_of_eq_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h0 : ∀ x ∈ Set.Icc a b, f x = 0) :
    riemannInt f a b = 0 := by
  rw [riemannInt_congr hab h0, riemannInt_const, zero_mul]

lemma riemannInt_extend_zero {f : ℝ → ℝ} {a b A B : ℝ} (hAa : A ≤ a) (hab : a ≤ b) (hBb : b ≤ B)
    (hf : Continuous f) (h0 : ∀ x : ℝ, x < a ∨ b < x → f x = 0) :
    riemannInt f A B = riemannInt f a b := by
  have h1 : riemannInt f A a = 0 := by
    refine riemannInt_eq_zero_of_eq_zero hAa fun x hx => ?_
    by_cases hxa : x = a
    · rw [hxa]
      have hseq : Tendsto (fun n : ℕ => a - 1 / ((n : ℝ) + 1)) atTop (𝓝 a) := by
        simpa using (tendsto_const_nhds (x := a)).sub tendsto_one_div_add_atTop_nhds_zero_nat
      have hflim : Tendsto (fun n : ℕ => f (a - 1 / ((n : ℝ) + 1))) atTop (𝓝 (f a)) :=
        hf.continuousAt.tendsto.comp hseq
      have hzero : Tendsto (fun n : ℕ => f (a - 1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr fun n => (h0 _ (Or.inl ?_)).symm
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      exact tendsto_nhds_unique hflim hzero
    · exact h0 x (Or.inl (lt_of_le_of_ne hx.2 hxa))
  have h2 : riemannInt f b B = 0 := by
    refine riemannInt_eq_zero_of_eq_zero hBb fun x hx => ?_
    by_cases hxb : x = b
    · rw [hxb]
      have hseq : Tendsto (fun n : ℕ => b + 1 / ((n : ℝ) + 1)) atTop (𝓝 b) := by
        simpa using (tendsto_const_nhds (x := b)).add tendsto_one_div_add_atTop_nhds_zero_nat
      have hflim : Tendsto (fun n : ℕ => f (b + 1 / ((n : ℝ) + 1))) atTop (𝓝 (f b)) :=
        hf.continuousAt.tendsto.comp hseq
      have hzero : Tendsto (fun n : ℕ => f (b + 1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr fun n => (h0 _ (Or.inr ?_)).symm
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      exact tendsto_nhds_unique hflim hzero
    · exact h0 x (Or.inr (lt_of_le_of_ne hx.1 (Ne.symm hxb)))
  rw [← riemannInt_split hAa (le_trans hab hBb) hf.continuousOn,
    ← riemannInt_split hab hBb hf.continuousOn, h1, h2, zero_add, add_zero]

/-- Exact Riemann integral formula for `stdNormal.expect g` on compactly supported continuous
`[0, 1]`-valued `g : ℝ → ℝ`. -/
lemma stdNormal_expect_continuous {g : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hg_cont : Continuous g) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hsupp : ∀ x, R ≤ |x| → g x = 0) :
    stdNormal.expect g = riemannInt (fun x => g x * gaussWeight x / gaussZ) (-R) R := by
  have hg_meas : Measurable g := measurable_of_continuous_real hg_cont
  have hR_le : -R ≤ R := by linarith
  have h2R_pos : 0 < 2 * R := by linarith
  have hfg_cont : Continuous (fun x => g x * gaussWeight x / gaussZ) :=
    (hg_cont.mul gaussWeight_continuous).div_const gaussZ
  have hg_uc : UniformContinuousOn g (Set.Icc (-R) R) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
  have hw_uc : UniformContinuousOn (fun x => gaussWeight x / gaussZ) (Set.Icc (-R) R) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (gaussWeight_continuous.div_const gaussZ).continuousOn
  -- Show |stdNormal.expect g - riemannInt ...| ≤ ε for every ε > 0!
  refine eq_of_forall_dist_le fun ε hε => ?_
  rw [Real.dist_eq]
  obtain ⟨δ₁, hδ₁, huc₁⟩ := Metric.uniformContinuousOn_iff.mp hg_uc (ε / 3) (by linarith)
  obtain ⟨δ₂, hδ₂, huc₂⟩ := Metric.uniformContinuousOn_iff.mp hw_uc (ε / (6 * R)) (by positivity)
  have hriem := unifSum_tendsto hR_le hfg_cont.continuousOn
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hriem (ε / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * R / min δ₁ δ₂)
  let N := max (max N₁ N₂) 1
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_ge1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN_ge2 : N₂ ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hmesh_lt : 2 * R / (N : ℝ) < min δ₁ δ₂ := by
    have hmin_pos : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
    have hN_gt : 2 * R / min δ₁ δ₂ < (N : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hN_ge2)
    rw [div_lt_iff₀ hNr]
    have := (div_lt_iff₀ hmin_pos).mp hN_gt
    linarith
  have hmesh_δ₁ : 2 * R / (N : ℝ) < δ₁ := lt_of_lt_of_le hmesh_lt (min_le_left _ _)
  have hmesh_δ₂ : 2 * R / (N : ℝ) < δ₂ := lt_of_lt_of_le hmesh_lt (min_le_right _ _)
  -- Partition [-R, R] into N subintervals I_k = Ioc (x_k) (x_{k+1})
  let xpt : ℕ → ℝ := fun k => -R + (k : ℝ) * (2 * R) / (N : ℝ)
  have hxpt_step : ∀ k : ℕ, xpt (k + 1) - xpt k = 2 * R / (N : ℝ) := fun k => by
    simp only [xpt]; push_cast; ring
  have hxpt_mono : ∀ k : ℕ, xpt k ≤ xpt (k + 1) := fun k => by
    linarith [hxpt_step k, div_pos h2R_pos hNr]
  have hxpt_0 : xpt 0 = -R := by simp [xpt]
  have hxpt_N : xpt N = R := by simp only [xpt]; field_simp [hNr.ne']; ring
  have hxpt_mem : ∀ k ≤ N, xpt k ∈ Set.Icc (-R) R := fun k hk => by
    have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    simp only [xpt, Set.mem_Icc]
    constructor
    · linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg k) h2R_pos.le) hNr.le]
    · have h1 : (k : ℝ) * (2 * R) / (N : ℝ) ≤ 2 * R := by
        rw [div_le_iff₀ hNr]; exact mul_le_mul_of_nonneg_right hk' h2R_pos.le |> fun h => by linarith
      linarith
  -- Step function s(x) = ∑_{k < N} if x ∈ Ioc (xpt k) (xpt (k+1)) then g (xpt (k+1)) else 0
  classical
  let s : ℝ → ℝ := fun x =>
    ∑ k ∈ Finset.range N, if x ∈ Set.Ioc (xpt k) (xpt (k + 1)) then g (xpt (k + 1)) else 0
  have hs_meas : Measurable s :=
    measurable_finset_sum_real _ fun k _ =>
      measurable_ite_real (measurableSet_Ioc_real _ _) measurable_const measurable_const
  have hIoc_disj : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ →
      Disjoint (Set.Ioc (xpt k₁) (xpt (k₁ + 1))) (Set.Ioc (xpt k₂) (xpt (k₂ + 1))) := by
    intro k₁ k₂ hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact (this k₂ k₁ hne.symm (by omega)).symm
    rw [Set.disjoint_left]
    intro x h1 h2
    have hle : xpt (k₁ + 1) ≤ xpt k₂ := by
      simp only [xpt]
      have hcast : ((k₁ + 1 : ℕ) : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast (by omega : k₁ + 1 ≤ k₂)
      have hmul : ((k₁ + 1 : ℕ) : ℝ) * (2 * R) / (N : ℝ) ≤ (k₂ : ℝ) * (2 * R) / (N : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcast h2R_pos.le) hNr.le
      linarith
    linarith [h1.2, h2.1]
  have hs_range : ∀ x : ℝ, 0 ≤ s x ∧ s x ≤ 1 := fun x => by
    constructor
    · exact Finset.sum_nonneg fun k _ => by split_ifs <;> [exact hg0 _; exact le_rfl]
    · by_cases hex : ∃ k ∈ Finset.range N, x ∈ Set.Ioc (xpt k) (xpt (k + 1))
      · obtain ⟨k, hk, hxk⟩ := hex
        have hsingle : s x = g (xpt (k + 1)) := by
          simp only [s]
          rw [Finset.sum_eq_single k]
          · simp [hxk]
          · intro j _ hjk
            have hnot : x ∉ Set.Ioc (xpt j) (xpt (j + 1)) :=
              Set.disjoint_left.mp (hIoc_disj k j hjk.symm) hxk
            simp [hnot]
          · intro hk'; exact (hk' hk).elim
        rw [hsingle]; exact hg1 _
      · push_neg at hex
        have h0 : s x = 0 := Finset.sum_eq_zero fun k hk => by simp [hex k hk]
        rw [h0]; exact zero_le_one
  -- Pointwise bound |g x - s x| ≤ ε / 3 everywhere on ℝ!
  have hgs_diff : ∀ x : ℝ, |g x - s x| ≤ ε / 3 := by
    intro x
    by_cases hx : x ∈ Set.Ioc (-R) R
    · -- Find unique k < N with x ∈ Ioc (xpt k) (xpt (k+1))
      have hex : ∃ k ∈ Finset.range N, x ∈ Set.Ioc (xpt k) (xpt (k + 1)) := by
        let K := Nat.ceil ((x + R) * (N : ℝ) / (2 * R)) - 1
        have hxR_pos : 0 < x + R := by linarith [hx.1]
        have harg_pos : 0 < (x + R) * (N : ℝ) / (2 * R) := by positivity
        have hceil_pos : 1 ≤ Nat.ceil ((x + R) * (N : ℝ) / (2 * R)) :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr harg_pos).ne'
        have harg_le : (x + R) * (N : ℝ) / (2 * R) ≤ (N : ℝ) := by
          rw [div_le_iff₀ h2R_pos]
          have : x + R ≤ 2 * R := by linarith [hx.2]
          have := mul_le_mul_of_nonneg_right this hNr.le
          linarith
        have hceil_le : Nat.ceil ((x + R) * (N : ℝ) / (2 * R)) ≤ N := Nat.ceil_le.mpr harg_le
        refine ⟨K, Finset.mem_range.mpr (by omega), ?_, ?_⟩
        · have hlt : K < Nat.ceil ((x + R) * (N : ℝ) / (2 * R)) := by omega
          have hlt' : (K : ℝ) < (x + R) * (N : ℝ) / (2 * R) := Nat.lt_ceil.mp hlt
          simp only [xpt]
          have h1 : (K : ℝ) * (2 * R) < (x + R) * (N : ℝ) := (lt_div_iff₀ h2R_pos).mp hlt'
          have h2 : (K : ℝ) * (2 * R) / (N : ℝ) < x + R := (div_lt_iff₀ hNr).mpr h1
          linarith
        · have hK1 : ((K + 1 : ℕ) : ℝ) = (Nat.ceil ((x + R) * (N : ℝ) / (2 * R)) : ℝ) := by
            have : K + 1 = Nat.ceil ((x + R) * (N : ℝ) / (2 * R)) := by omega
            exact_mod_cast this
          have hge : (x + R) * (N : ℝ) / (2 * R) ≤ ((K + 1 : ℕ) : ℝ) := by
            rw [hK1]; exact Nat.le_ceil _
          simp only [xpt]
          have h1 : (x + R) * (N : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * (2 * R) := (div_le_iff₀ h2R_pos).mp hge
          have h2 : x + R ≤ ((K + 1 : ℕ) : ℝ) * (2 * R) / (N : ℝ) := (le_div_iff₀ hNr).mpr h1
          linarith
      obtain ⟨k, hk, hxk⟩ := hex
      have hsingle : s x = g (xpt (k + 1)) := by
        simp only [s]
        rw [Finset.sum_eq_single k]
        · simp [hxk]
        · intro j _ hjk
          have hnot : x ∉ Set.Ioc (xpt j) (xpt (j + 1)) :=
            Set.disjoint_left.mp (hIoc_disj k j hjk.symm) hxk
          simp [hnot]
        · intro hk'; exact (hk' hk).elim
      rw [hsingle]
      have hk_lt : k < N := Finset.mem_range.mp hk
      have hdist : dist x (xpt (k + 1)) < δ₁ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxk.2)]
        have : xpt (k + 1) - x < xpt (k + 1) - xpt k := by linarith [hxk.1]
        linarith [hxpt_step k]
      exact le_of_lt (by simpa [Real.dist_eq] using huc₁ x ⟨hx.1.le, hx.2⟩ (xpt (k + 1)) (hxpt_mem (k + 1) hk_lt) hdist)
    · -- Outside Ioc (-R) R, both g x = 0 and s x = 0!
      have hg0x : g x = 0 := by
        apply hsupp
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
        rcases hx with hle | hgt
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hs0x : s x = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk_lt : k < N := Finset.mem_range.mp hk
        have hnot : x ∉ Set.Ioc (xpt k) (xpt (k + 1)) := fun hxk => hx ⟨by
          have := (hxpt_mem k hk_lt.le).1; linarith [hxk.1],
          le_trans hxk.2 (hxpt_mem (k + 1) hk_lt).2⟩
        simp [hnot]
      rw [hg0x, hs0x, sub_zero, abs_zero]
      linarith
  -- Step 1: |stdNormal.expect g - stdNormal.expect s| ≤ ε / 3
  have hpart1 : |stdNormal.expect g - stdNormal.expect s| ≤ ε / 3 := by
    rw [abs_le]; constructor
    · have hle := stdNormal.expect_add_const_le hs_meas hg_meas (by linarith : 0 ≤ ε / 3)
        (fun x => by linarith [(abs_le.mp (hgs_diff x)).1]) (fun x => (hs_range x).1) hg0 hg1
      rw [stdNormal_univ, mul_one] at hle; linarith
    · have hle := stdNormal.expect_add_const_le hg_meas hs_meas (by linarith : 0 ≤ ε / 3)
        (fun x => by linarith [(abs_le.mp (hgs_diff x)).2]) hg0 (fun x => (hs_range x).1) (fun x => (hs_range x).2)
      rw [stdNormal_univ, mul_one] at hle; linarith
  -- Compute stdNormal.expect s explicitly!
  have hs_exp : stdNormal.expect s = ∑ k ∈ Finset.range N,
      g (xpt (k + 1)) * (riemannInt gaussWeight (xpt k) (xpt (k + 1)) / gaussZ) := by
    have hsum := stdNormal.expect_finset_sum_fun (Finset.range N)
      (f := fun k x => if x ∈ Set.Ioc (xpt k) (xpt (k + 1)) then g (xpt (k + 1)) else 0)
      (fun k _ => measurable_ite_real (measurableSet_Ioc_real _ _) measurable_const measurable_const)
      (fun k _ x => by dsimp only; split_ifs <;> [exact hg0 _; exact le_rfl])
      (fun x => (hs_range x).2)
    rw [show s = fun x => ∑ k ∈ Finset.range N, if x ∈ Set.Ioc (xpt k) (xpt (k + 1)) then g (xpt (k + 1)) else 0 from rfl, hsum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    have heq_f : (fun x => if x ∈ Set.Ioc (xpt k) (xpt (k + 1)) then g (xpt (k + 1)) else 0) =
        fun x => g (xpt (k + 1)) * (if x ∈ Set.Ioc (xpt k) (xpt (k + 1)) then (1 : ℝ) else 0) := by
      ext x; split_ifs <;> ring
    rw [heq_f, stdNormal.expect_const_mul_fun (hg0 _) (hg1 _)
        (measurable_ite_real (measurableSet_Ioc_real _ _) measurable_const measurable_const)
        (fun x => by split_ifs <;> norm_num) (fun x => by split_ifs <;> norm_num),
      stdNormal.expect_indicator, stdNormal_Ioc (hxpt_mono k), normalCDF_sub (hxpt_mono k)]
  -- Step 2: compare stdNormal.expect s with right-endpoint Riemann sum = unifSum!
  have hright_eq_left : (2 * R / (N : ℝ)) * ∑ k ∈ Finset.range N,
      (g (xpt (k + 1)) * gaussWeight (xpt (k + 1)) / gaussZ) =
      unifSum (fun x => g x * gaussWeight x / gaussZ) (-R) R N := by
    unfold unifSum
    have h2R : R - -R = 2 * R := by ring
    rw [h2R]
    congr 1
    -- Shift sum index: f(xpt N) = f(R) = 0 and f(xpt 0) = f(-R) = 0!
    have htele := Finset.sum_range_sub (fun k => g (xpt k) * gaussWeight (xpt k) / gaussZ) N
    have h0 : g (xpt 0) = 0 := by rw [hxpt_0]; exact hsupp (-R) (by rw [abs_neg, abs_of_pos hR])
    have hN0 : g (xpt N) = 0 := by rw [hxpt_N]; exact hsupp R (by rw [abs_of_pos hR])
    rw [hN0, h0] at htele
    simp only [zero_mul, zero_div, sub_self] at htele
    have hsub := Finset.sum_sub_distrib (s := Finset.range N)
      (f := fun k => g (xpt (k + 1)) * gaussWeight (xpt (k + 1)) / gaussZ)
      (g := fun k => g (xpt k) * gaussWeight (xpt k) / gaussZ)
    rw [hsub] at htele
    have heq_sum : ∑ k ∈ Finset.range N, g (xpt (k + 1)) * gaussWeight (xpt (k + 1)) / gaussZ =
        ∑ k ∈ Finset.range N, g (xpt k) * gaussWeight (xpt k) / gaussZ := sub_eq_zero.mp htele
    rw [heq_sum]
  have hpart2 : |stdNormal.expect s - unifSum (fun x => g x * gaussWeight x / gaussZ) (-R) R N| ≤ ε / 3 := by
    rw [hs_exp, ← hright_eq_left, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.range N, (g (xpt (k + 1)) * (riemannInt gaussWeight (xpt k) (xpt (k + 1)) / gaussZ) -
            2 * R / (N : ℝ) * (g (xpt (k + 1)) * gaussWeight (xpt (k + 1)) / gaussZ))|
        ≤ ∑ k ∈ Finset.range N, |g (xpt (k + 1)) * (riemannInt gaussWeight (xpt k) (xpt (k + 1)) / gaussZ) -
            2 * R / (N : ℝ) * (g (xpt (k + 1)) * gaussWeight (xpt (k + 1)) / gaussZ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range N, (ε / (3 * (N : ℝ))) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_lt : k < N := Finset.mem_range.mp hk
          have hfac : g (xpt (k + 1)) * (riemannInt gaussWeight (xpt k) (xpt (k + 1)) / gaussZ) -
              2 * R / (N : ℝ) * (g (xpt (k + 1)) * gaussWeight (xpt (k + 1)) / gaussZ) =
              g (xpt (k + 1)) * (riemannInt (fun t => gaussWeight t / gaussZ - gaussWeight (xpt (k + 1)) / gaussZ)
                (xpt k) (xpt (k + 1))) := by
            have h1 : riemannInt (fun t => gaussWeight t / gaussZ) (xpt k) (xpt (k + 1)) =
                riemannInt gaussWeight (xpt k) (xpt (k + 1)) / gaussZ := by
              have hc := riemannInt_const_mul (gaussZ⁻¹) (hxpt_mono k) gaussWeight_continuous.continuousOn
              simpa [div_eq_inv_mul] using hc
            rw [riemannInt_sub (hxpt_mono k) (gaussWeight_continuous.div_const gaussZ).continuousOn continuousOn_const,
              h1, riemannInt_const, hxpt_step k]
            ring
          rw [hfac, abs_mul, abs_of_nonneg (hg0 _)]
          have hint_le : |riemannInt (fun t => gaussWeight t / gaussZ - gaussWeight (xpt (k + 1)) / gaussZ)
              (xpt k) (xpt (k + 1))| ≤ (ε / (6 * R)) * (2 * R / (N : ℝ)) := by
            calc |riemannInt _ (xpt k) (xpt (k + 1))|
                ≤ riemannInt (fun t => |gaussWeight t / gaussZ - gaussWeight (xpt (k + 1)) / gaussZ|)
                    (xpt k) (xpt (k + 1)) :=
                  riemannInt_abs_le (hxpt_mono k) ((gaussWeight_continuous.div_const gaussZ).sub continuous_const).continuousOn
              _ ≤ riemannInt (fun _ => ε / (6 * R)) (xpt k) (xpt (k + 1)) := by
                  refine riemannInt_mono (hxpt_mono k)
                    (continuous_abs.comp ((gaussWeight_continuous.div_const gaussZ).sub continuous_const)).continuousOn
                    continuousOn_const fun t ht => le_of_lt ?_
                  have htm : t ∈ Set.Icc (-R) R :=
                    ⟨le_trans (hxpt_mem k hk_lt.le).1 ht.1, le_trans ht.2 (hxpt_mem (k + 1) hk_lt).2⟩
                  have hd : dist t (xpt (k + 1)) < δ₂ := by
                    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
                    linarith [ht.1, hxpt_step k]
                  simpa [Real.dist_eq] using huc₂ t htm (xpt (k + 1)) (hxpt_mem (k + 1) hk_lt) hd
              _ = (ε / (6 * R)) * (2 * R / (N : ℝ)) := by rw [riemannInt_const, hxpt_step k]
          have hcalc : (ε / (6 * R)) * (2 * R / (N : ℝ)) = ε / (3 * (N : ℝ)) := by
            field_simp [hR.ne', hNr.ne']; ring
          calc g (xpt (k + 1)) * |riemannInt _ (xpt k) (xpt (k + 1))|
              ≤ 1 * ((ε / (6 * R)) * (2 * R / (N : ℝ))) :=
                mul_le_mul (hg1 _) hint_le (abs_nonneg _) zero_le_one
            _ = ε / (3 * (N : ℝ)) := by rw [one_mul, hcalc]
      _ = ε / 3 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hNr.ne']
  -- Step 3: |unifSum ... - riemannInt ...| < ε / 3
  have hpart3 : |unifSum (fun x => g x * gaussWeight x / gaussZ) (-R) R N -
      riemannInt (fun x => g x * gaussWeight x / gaussZ) (-R) R| ≤ ε / 3 :=
    le_of_lt (by simpa [Real.dist_eq] using hN₁ N hN_ge1)
  have htri : |stdNormal.expect g - riemannInt (fun x => g x * gaussWeight x / gaussZ) (-R) R| ≤
      |stdNormal.expect g - stdNormal.expect s| +
      |stdNormal.expect s - unifSum (fun x => g x * gaussWeight x / gaussZ) (-R) R N| +
      |unifSum (fun x => g x * gaussWeight x / gaussZ) (-R) R N -
        riemannInt (fun x => g x * gaussWeight x / gaussZ) (-R) R| := by
    have h1 : stdNormal.expect g - riemannInt (fun x => g x * gaussWeight x / gaussZ) (-R) R =
        (stdNormal.expect g - stdNormal.expect s) +
        ((stdNormal.expect s - unifSum (fun x => g x * gaussWeight x / gaussZ) (-R) R N) +
         (unifSum (fun x => g x * gaussWeight x / gaussZ) (-R) R N -
           riemannInt (fun x => g x * gaussWeight x / gaussZ) (-R) R)) := by ring
    rw [h1]
    have ha := abs_add_le (stdNormal.expect g - stdNormal.expect s)
      ((stdNormal.expect s - unifSum (fun x => g x * gaussWeight x / gaussZ) (-R) R N) +
       (unifSum (fun x => g x * gaussWeight x / gaussZ) (-R) R N -
         riemannInt (fun x => g x * gaussWeight x / gaussZ) (-R) R))
    have hb := abs_add_le (stdNormal.expect s - unifSum (fun x => g x * gaussWeight x / gaussZ) (-R) R N)
      (unifSum (fun x => g x * gaussWeight x / gaussZ) (-R) R N -
        riemannInt (fun x => g x * gaussWeight x / gaussZ) (-R) R)
    linarith
  linarith

/-- Exact 2D Riemann integral formula for `(stdNormal.prod stdNormal).expect h` on compactly
supported continuous `[0, 1]`-valued `h : ℝ × ℝ → ℝ`. -/
lemma stdNormal_prod_expect_continuous {h : ℝ × ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hh_cont : Continuous h) (hh0 : ∀ p, 0 ≤ h p) (hh1 : ∀ p, h p ≤ 1)
    (hsupp : ∀ p : ℝ × ℝ, R ≤ |p.1| ∨ R ≤ |p.2| → h p = 0) :
    (stdNormal.prod stdNormal).expect h =
      riemannInt (fun x => riemannInt (fun y => h (x, y) * gaussWeight x * gaussWeight y / (gaussZ * gaussZ)) (-R) R) (-R) R := by
  have hh_meas : Measurable h := measurable_of_continuous_prod_real hh_cont
  rw [expect_prod stdNormal stdNormal hh_meas]
  let G : ℝ → ℝ := fun x => stdNormal.expect (fun y => h (x, y))
  have hG_eq : ∀ x : ℝ, G x = riemannInt (fun y => h (x, y) * gaussWeight y / gaussZ) (-R) R := fun x =>
    stdNormal_expect_continuous hR (hh_cont.comp (continuous_const.prodMk continuous_id))
      (fun y => hh0 (x, y)) (fun y => hh1 (x, y)) (fun y hy => hsupp (x, y) (Or.inr hy))
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let M := |x₀| + 1
    have hcontOn : ContinuousOn (fun p : ℝ × ℝ => h p * gaussWeight p.2 / gaussZ)
        (Set.Icc (-M) M ×ˢ Set.Icc (-R) R) :=
      ((hh_cont.mul (gaussWeight_continuous.comp continuous_snd)).div_const gaussZ).continuousOn
    have hc := continuousOn_riemannInt_param (by linarith : -R ≤ R) hcontOn
    have hG_eq' : G = fun x => riemannInt (fun y => h (x, y) * gaussWeight y / gaussZ) (-R) R :=
      funext hG_eq
    rw [hG_eq']
    refine hc.continuousAt (Icc_mem_nhds ?_ ?_)
    · simp only [M]; linarith [neg_abs_le x₀]
    · simp only [M]; linarith [le_abs_self x₀]
  have hG0 : ∀ x, 0 ≤ G x := fun x =>
    stdNormal.expect_nonneg (measurable_of_continuous_real (hh_cont.comp (continuous_const.prodMk continuous_id)))
  have hG1 : ∀ x, G x ≤ 1 := fun x =>
    le_trans (stdNormal.expect_le_univ (measurable_of_continuous_real (hh_cont.comp (continuous_const.prodMk continuous_id))))
      stdNormal_univ.le
  have hG_supp : ∀ x, R ≤ |x| → G x = 0 := fun x hx => by
    rw [hG_eq x]
    refine riemannInt_eq_zero_of_eq_zero (by linarith) fun y _ => ?_
    rw [hsupp (x, y) (Or.inl hx), zero_mul, zero_div]
  change stdNormal.expect G = _
  rw [stdNormal_expect_continuous hR hG_cont hG0 hG1 hG_supp]
  refine riemannInt_congr (by linarith) fun x _ => ?_
  rw [hG_eq x]
  have hinner_cont : ContinuousOn (fun y => h (x, y) * gaussWeight y / gaussZ) (Set.Icc (-R) R) :=
    (((hh_cont.comp (continuous_const.prodMk continuous_id)).mul gaussWeight_continuous).div_const gaussZ).continuousOn
  have hcm := riemannInt_const_mul (gaussWeight x / gaussZ) (by linarith : -R ≤ R) hinner_cont
  have hmul_comm : riemannInt (fun y => h (x, y) * gaussWeight y / gaussZ) (-R) R * gaussWeight x / gaussZ =
      (gaussWeight x / gaussZ) * riemannInt (fun y => h (x, y) * gaussWeight y / gaussZ) (-R) R := by ring
  rw [hmul_comm, ← hcm]
  refine riemannInt_congr (by linarith) fun y _ => by ring

/-- 2D Riemann integral invariance under vertical shear `(x, y) ↦ (x, y + a * x)`. -/
lemma riemannInt_2d_shear_y {F : ℝ × ℝ → ℝ} (a : ℝ) {K M : ℝ}
    (hK : 0 < K) (hM : K + |a| * K ≤ M) (hF : Continuous F)
    (hsupp : ∀ p : ℝ × ℝ, K ≤ |p.1| ∨ K ≤ |p.2| → F p = 0) :
    riemannInt (fun x => riemannInt (fun y => F (x, y + a * x)) (-M) M) (-M) M =
      riemannInt (fun x => riemannInt (fun y => F (x, y)) (-M) M) (-M) M := by
  have hKM : K ≤ M := by linarith [mul_nonneg (abs_nonneg a) hK.le]
  have hM0 : -M ≤ M := by linarith
  refine riemannInt_congr hM0 fun x _ => ?_
  by_cases hx : K ≤ |x|
  · have h1 : riemannInt (fun y => F (x, y + a * x)) (-M) M = 0 :=
      riemannInt_eq_zero_of_eq_zero hM0 fun y _ => hsupp (x, y + a * x) (Or.inl hx)
    have h2 : riemannInt (fun y => F (x, y)) (-M) M = 0 :=
      riemannInt_eq_zero_of_eq_zero hM0 fun y _ => hsupp (x, y) (Or.inl hx)
    rw [h1, h2]
  · push_neg at hx
    have hax : |a * x| ≤ |a| * K := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx.le (abs_nonneg a)
    have h1 : -M + a * x ≤ -K := by linarith [(abs_le.mp hax).2]
    have h2 : K ≤ M + a * x := by linarith [(abs_le.mp hax).1]
    have hFx : Continuous (fun y => F (x, y)) := hF.comp (continuous_const.prodMk continuous_id)
    have hsupp_y : ∀ y : ℝ, y < -K ∨ K < y → F (x, y) = 0 := fun y hy =>
      hsupp (x, y) (Or.inr (by rcases hy with hlt | hgt; rw [abs_of_neg (by linarith)]; linarith; rw [abs_of_pos (by linarith)]; linarith))
    have htr := riemannInt_translate (fun y => F (x, y)) (-M + a * x) (M + a * x) (-(a * x))
    have htr' : riemannInt (fun y => F (x, y + a * x)) (-M) M =
        riemannInt (fun y => F (x, y)) (-M + a * x) (M + a * x) := by
      simpa [sub_neg_eq_add, add_neg_cancel_right] using htr
    rw [htr',
      riemannInt_extend_zero h1 (by linarith : -K ≤ K) h2 hFx hsupp_y,
      ← riemannInt_extend_zero (by linarith : -M ≤ -K) (by linarith : -K ≤ K) hKM hFx hsupp_y]

/-- 2D Riemann integral invariance under horizontal shear `(x, y) ↦ (x + a * y, y)`. -/
lemma riemannInt_2d_shear_x {F : ℝ × ℝ → ℝ} (a : ℝ) {K M : ℝ}
    (hK : 0 < K) (hM : K + |a| * K ≤ M) (hF : Continuous F)
    (hsupp : ∀ p : ℝ × ℝ, K ≤ |p.1| ∨ K ≤ |p.2| → F p = 0) :
    riemannInt (fun x => riemannInt (fun y => F (x + a * y, y)) (-M) M) (-M) M =
      riemannInt (fun x => riemannInt (fun y => F (x, y)) (-M) M) (-M) M := by
  have hM0 : -M ≤ M := by linarith [mul_nonneg (abs_nonneg a) hK.le]
  have hF_sh : Continuous (fun p : ℝ × ℝ => F (p.1 + a * p.2, p.2)) :=
    hF.comp ((continuous_fst.add (continuous_const.mul continuous_snd)).prodMk continuous_snd)
  rw [riemannInt_fubini (F := fun p : ℝ × ℝ => F (p.1 + a * p.2, p.2)) hM0 hM0 hF_sh.continuousOn,
    riemannInt_fubini hM0 hM0 hF.continuousOn]
  exact riemannInt_2d_shear_y (F := fun p => F (p.2, p.1)) a hK hM
    (hF.comp continuous_swap) (fun p hp => hsupp (p.2, p.1) hp.symm)

/-- 2D Riemann integral invariance under area-preserving scaling `(x, y) ↦ (c * x, y / c)` (`c ≠ 0`). -/
lemma riemannInt_2d_diag_scale {F : ℝ × ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) {K M : ℝ}
    (hK : 0 < K) (hM1 : K / |c| ≤ M) (hM2 : |c| * K ≤ M) (hM3 : K ≤ M) (hF : Continuous F)
    (hsupp : ∀ p : ℝ × ℝ, K ≤ |p.1| ∨ K ≤ |p.2| → F p = 0) :
    riemannInt (fun x => riemannInt (fun y => F (c * x, y / c)) (-M) M) (-M) M =
      riemannInt (fun x => riemannInt (fun y => F (x, y)) (-M) M) (-M) M := by
  have hc_abs : 0 < |c| := abs_pos.mpr hc
  have hM0 : -M ≤ M := by linarith
  -- First handle positive scaling r > 0; negative c reduces via riemannInt_neg in both x and y!
  have hpos_case : ∀ (r : ℝ), 0 < r → K / r ≤ M → r * K ≤ M →
      ∀ (G : ℝ × ℝ → ℝ), Continuous G → (∀ p : ℝ × ℝ, K ≤ |p.1| ∨ K ≤ |p.2| → G p = 0) →
      riemannInt (fun x => riemannInt (fun y => G (r * x, y / r)) (-M) M) (-M) M =
        riemannInt (fun x => riemannInt (fun y => G (x, y)) (-M) M) (-M) M := by
    intro r hr hMr1 hMr2 G hG hGsupp
    have hinner : ∀ x : ℝ, riemannInt (fun y => G (r * x, y / r)) (-M) M =
        r * riemannInt (fun y => G (r * x, y)) (-M) M := fun x => by
      have hGx : Continuous (fun y => G (r * x, y)) := hG.comp (continuous_const.prodMk continuous_id)
      have hsupp_y : ∀ y : ℝ, y < -K ∨ K < y → G (r * x, y) = 0 := fun y hy =>
        hGsupp (r * x, y) (Or.inr (by rcases hy with hlt | hgt; rw [abs_of_neg (by linarith)]; linarith; rw [abs_of_pos (by linarith)]; linarith))
      have hsc := riemannInt_scale (fun y => G (r * x, y)) hr (a := -(M / r)) (b := M / r)
        (by linarith [div_pos (by linarith : 0 < M) hr]) hGx.continuousOn
      have h1 : r * -(M / r) = -M := by field_simp [hr.ne']
      have h2 : r * (M / r) = M := by field_simp [hr.ne']
      rw [h1, h2] at hsc
      rw [hsc]
      congr 1
      have hK_le : K ≤ M / r := by rw [le_div_iff₀ hr]; linarith
      rw [riemannInt_extend_zero (by linarith : -(M / r) ≤ -K) (by linarith : -K ≤ K) hK_le hGx hsupp_y,
        ← riemannInt_extend_zero (by linarith : -M ≤ -K) (by linarith : -K ≤ K) hM3 hGx hsupp_y]
    have houter_cont : Continuous (fun x => riemannInt (fun y => G (x, y)) (-M) M) := by
      rw [continuous_iff_continuousAt]
      intro x₀
      let B := |x₀| + 1
      have hc := continuousOn_riemannInt_param (a := -B) (b := B) hM0 hG.continuousOn
      exact hc.continuousAt
        (Icc_mem_nhds (by simp only [B]; linarith [neg_abs_le x₀]) (by simp only [B]; linarith [le_abs_self x₀]))
    have houter_supp : ∀ x : ℝ, x < -K ∨ K < x → riemannInt (fun y => G (x, y)) (-M) M = 0 := fun x hx =>
      riemannInt_eq_zero_of_eq_zero hM0
        fun y _ => hGsupp (x, y) (Or.inl (by rcases hx with hlt | hgt; rw [abs_of_neg (by linarith)]; linarith; rw [abs_of_pos (by linarith)]; linarith))
    have hcongr : riemannInt (fun x => riemannInt (fun y => G (r * x, y / r)) (-M) M) (-M) M =
        r * riemannInt (fun x => riemannInt (fun y => G (r * x, y)) (-M) M) (-M) M := by
      rw [riemannInt_congr hM0 (fun x _ => hinner x),
        riemannInt_const_mul (f := fun x => riemannInt (fun y => G (r * x, y)) (-M) M) r hM0
          (houter_cont.comp (continuous_const.mul continuous_id)).continuousOn]
    rw [hcongr]
    have hinv : 0 < 1 / r := div_pos one_pos hr
    have hsc2 := riemannInt_scale (fun x => riemannInt (fun y => G (x, y)) (-M) M) hinv
      (a := -(r * M)) (b := r * M) (by linarith [mul_pos hr (by linarith : 0 < M)]) houter_cont.continuousOn
    have h3 : (1 / r) * -(r * M) = -M := by field_simp [hr.ne']
    have h4 : (1 / r) * (r * M) = M := by field_simp [hr.ne']
    have h5 : (fun x : ℝ => riemannInt (fun y => G (x / (1 / r), y)) (-M) M) =
        fun x : ℝ => riemannInt (fun y => G (r * x, y)) (-M) M := by
      ext x; congr 1; ext y; congr 1; rw [one_div, div_inv_eq_mul, mul_comm]
    rw [h3, h4, h5] at hsc2
    rw [hsc2]
    have hK_le2 : K ≤ r * M := by have := (div_le_iff₀ hr).mp hMr1; linarith
    rw [riemannInt_extend_zero (by linarith : -(r * M) ≤ -K) (by linarith : -K ≤ K) hK_le2 houter_cont houter_supp,
      ← riemannInt_extend_zero (by linarith : -M ≤ -K) (by linarith : -K ≤ K) hM3 houter_cont houter_supp]
    field_simp [hr.ne']
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hpos : 0 < -c := by linarith
    have habs : |c| = -c := abs_of_neg hc_neg
    rw [habs] at hM1 hM2
    let G : ℝ × ℝ → ℝ := fun p => F (-p.1, -p.2)
    have hG : Continuous G := hF.comp (continuous_fst.neg.prodMk continuous_snd.neg)
    have hGsupp : ∀ p : ℝ × ℝ, K ≤ |p.1| ∨ K ≤ |p.2| → G p = 0 := fun p hp =>
      hsupp (-p.1, -p.2) (by simpa [abs_neg] using hp)
    have h1 : (fun x => riemannInt (fun y => F (c * x, y / c)) (-M) M) =
        fun x => riemannInt (fun y => G ((-c) * x, y / (-c))) (-M) M := by
      ext x; congr 1; ext y; simp only [G]
      have hp : (c * x, y / c) = (-((-c) * x), -(y / (-c))) := Prod.ext (by ring) (by ring)
      rw [hp]
    rw [h1, hpos_case (-c) hpos hM1 hM2 G hG hGsupp]
    -- Now show ∬ G(x, y) = ∬ F(x, y) using riemannInt_neg twice!
    have hneg_y : ∀ x : ℝ, riemannInt (fun y => F (-x, -y)) (-M) M =
        riemannInt (fun y => F (-x, y)) (-M) M := fun x => by
      have := riemannInt_neg (f := fun y => F (-x, y)) hM0 (hF.comp (continuous_const.prodMk continuous_id)).continuousOn
      simpa using this
    rw [riemannInt_congr hM0 (fun x _ => hneg_y x)]
    have := riemannInt_neg (f := fun x => riemannInt (fun y => F (x, y)) (-M) M) hM0
      (continuousOn_riemannInt_param hM0 hF.continuousOn)
    simpa using this
  · rw [abs_of_pos hc_pos] at hM1 hM2
    exact hpos_case c hc_pos hM1 hM2 F hF hsupp

/-- 2D planar rotation `(x, y) ↦ (c * x - s * y, s * x + c * y)`. -/
def rot2D (c s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (c * p.1 - s * p.2, s * p.1 + c * p.2)

lemma continuous_rot2D (c s : ℝ) : Continuous (rot2D c s) :=
  ((continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd)).prodMk
    ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))

lemma measurable_rot2D (c s : ℝ) : Measurable (rot2D c s) :=
  (measurable_sub_real (measurable_const_mul_real c measurable_fst)
    (measurable_const_mul_real s measurable_snd)).prodMk
  (measurable_add_real (measurable_const_mul_real s measurable_fst)
    (measurable_const_mul_real c measurable_snd))

/-- Exact 2D rotational invariance of `stdNormal.prod stdNormal` on compactly supported continuous `[0, 1]` functions. -/
lemma stdNormal_prod_expect_rot {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {h : ℝ × ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hh_cont : Continuous h) (hh0 : ∀ p, 0 ≤ h p) (hh1 : ∀ p, h p ≤ 1)
    (hsupp : ∀ p : ℝ × ℝ, R ≤ |p.1| ∨ R ≤ |p.2| → h p = 0) :
    (stdNormal.prod stdNormal).expect (h ∘ rot2D c s) = (stdNormal.prod stdNormal).expect h := by
  -- Support of h ∘ rot2D c s is contained in [-2*R, 2*R]^2
  have hsupp_rot : ∀ p : ℝ × ℝ, 2 * R ≤ |p.1| ∨ 2 * R ≤ |p.2| → (h ∘ rot2D c s) p = 0 := fun p hp => by
    apply hsupp
    by_contra hlt
    push_neg at hlt
    have hnorm : (c * p.1 - s * p.2) ^ 2 + (s * p.1 + c * p.2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      calc (c * p.1 - s * p.2) ^ 2 + (s * p.1 + c * p.2) ^ 2
          = (c ^ 2 + s ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by ring
        _ = p.1 ^ 2 + p.2 ^ 2 := by rw [hcs, one_mul]
    have h1 : (c * p.1 - s * p.2) ^ 2 < R ^ 2 := by
      rw [← sq_abs (c * p.1 - s * p.2)]; exact sq_lt_sq' (by linarith [abs_nonneg (c * p.1 - s * p.2)]) hlt.1
    have h2 : (s * p.1 + c * p.2) ^ 2 < R ^ 2 := by
      rw [← sq_abs (s * p.1 + c * p.2)]; exact sq_lt_sq' (by linarith [abs_nonneg (s * p.1 + c * p.2)]) hlt.2
    rcases hp with hp1 | hp2
    · have hge : (2 * R) ^ 2 ≤ p.1 ^ 2 := by
        rw [← sq_abs p.1]; exact sq_le_sq' (by linarith) hp1
      linarith [sq_nonneg p.2, sq_nonneg R]
    · have hge : (2 * R) ^ 2 ≤ p.2 ^ 2 := by
        rw [← sq_abs p.2]; exact sq_le_sq' (by linarith) hp2
      linarith [sq_nonneg p.1, sq_nonneg R]
  let F : ℝ × ℝ → ℝ := fun p => h p * gaussWeight p.1 * gaussWeight p.2 / (gaussZ * gaussZ)
  have hF_cont : Continuous F :=
    (((hh_cont.mul (gaussWeight_continuous.comp continuous_fst)).mul
      (gaussWeight_continuous.comp continuous_snd)).div_const (gaussZ * gaussZ))
  have hF_supp : ∀ p : ℝ × ℝ, R ≤ |p.1| ∨ R ≤ |p.2| → F p = 0 := fun p hp => by
    simp only [F, hsupp p hp, zero_mul, zero_div]
  have hgw_rot : ∀ p : ℝ × ℝ,
      gaussWeight (rot2D c s p).1 * gaussWeight (rot2D c s p).2 = gaussWeight p.1 * gaussWeight p.2 := fun p => by
    simp only [gaussWeight, rot2D, ← rexp_add]
    congr 1
    have hnorm : (c * p.1 - s * p.2) ^ 2 + (s * p.1 + c * p.2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      calc (c * p.1 - s * p.2) ^ 2 + (s * p.1 + c * p.2) ^ 2
          = (c ^ 2 + s ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by ring
        _ = p.1 ^ 2 + p.2 ^ 2 := by rw [hcs, one_mul]
    linarith
  have hF_rot_eq : ∀ p : ℝ × ℝ,
      (h ∘ rot2D c s) p * gaussWeight p.1 * gaussWeight p.2 / (gaussZ * gaussZ) = F (rot2D c s p) := fun p => by
    simp only [F, Function.comp_apply]
    have := hgw_rot p
    rw [mul_assoc (h (rot2D c s p)), ← this, ← mul_assoc]
  by_cases hc0 : c = 0
  · -- Case c = 0: s = ±1, rot2D 0 s (x, y) = (-s*y, s*x)
    have hs2 : s ^ 2 = 1 := by rw [hc0, zero_pow (by norm_num), zero_add] at hcs; exact hcs
    have hM := show (0 : ℝ) < 2 * R by linarith
    rw [stdNormal_prod_expect_continuous hM (hh_cont.comp (continuous_rot2D c s))
      (fun p => hh0 _) (fun p => hh1 _) hsupp_rot,
      stdNormal_prod_expect_continuous hM hh_cont hh0 hh1
        (fun p hp => hsupp p (by rcases hp with h1 | h2 <;> [left; right] <;> linarith))]
    simp_rw [hF_rot_eq]
    have hM0 : -(2 * R) ≤ 2 * R := by linarith
    rcases sq_eq_one_iff.mp hs2 with rfl | rfl
    · -- s = 1: rot2D 0 1 (x, y) = (-y, x)
      have heq : (fun x => riemannInt (fun y => F (rot2D 0 1 (x, y))) (-(2 * R)) (2 * R)) =
          fun x => riemannInt (fun y => F (y, x)) (-(2 * R)) (2 * R) := by
        ext x
        have h1 : (fun y => F (rot2D 0 1 (x, y))) = fun y => F (-y, x) := by ext y; simp [rot2D]
        rw [h1]
        have := riemannInt_neg (f := fun y => F (y, x)) hM0 (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
        simpa using this
      rw [hc0, heq, ← riemannInt_fubini hM0 hM0 hF_cont.continuousOn]
    · -- s = -1: rot2D 0 (-1) (x, y) = (y, -x)
      have heq : (fun x => riemannInt (fun y => F (rot2D 0 (-1) (x, y))) (-(2 * R)) (2 * R)) =
          fun x => riemannInt (fun y => F (y, -x)) (-(2 * R)) (2 * R) := by
        ext x; congr 1; ext y; simp [rot2D]
      rw [hc0, heq]
      have hF_swap : Continuous (fun p : ℝ × ℝ => F (p.2, p.1)) := hF_cont.comp continuous_swap
      have hneg := riemannInt_neg (f := fun x => riemannInt (fun y => F (y, x)) (-(2 * R)) (2 * R)) hM0
        (continuousOn_riemannInt_param (F := fun p : ℝ × ℝ => F (p.2, p.1)) hM0 hF_swap.continuousOn)
      have hfub := riemannInt_fubini hM0 hM0 hF_cont.continuousOn
      simpa [← hfub] using hneg
  · -- Case c ≠ 0: 3-step shear-scale factorization!
    -- Choose common large box [-M, M]^2 covering all intermediate supports!
    let K₁ := R + |s / c| * R
    let K₂ := max (K₁ / |c|) (|c| * K₁) + K₁
    let M := max (2 * R) (K₂ + |s / c| * K₂ + 1)
    have hc_abs : 0 < |c| := abs_pos.mpr hc0
    have hK₁_pos : 0 < K₁ := by positivity
    have hK₂_pos : 0 < K₂ := by positivity
    have hM_ge_2R : 2 * R ≤ M := le_max_left _ _
    have hM_pos : 0 < M := lt_of_lt_of_le (by linarith) hM_ge_2R
    have hM_ge_K₂ : K₂ + |s / c| * K₂ ≤ M := le_trans (by linarith) (le_max_right _ _)
    have hK₁_le_K₂ : K₁ ≤ K₂ := by
      have : 0 ≤ max (K₁ / |c|) (|c| * K₁) := le_trans (by positivity) (le_max_left _ _)
      linarith
    have hR_le_K₁ : R ≤ K₁ := by linarith [mul_nonneg (abs_nonneg (s / c)) hR.le]
    have hM_ge_R : R ≤ M := le_trans (by linarith) hM_ge_2R
    rw [stdNormal_prod_expect_continuous hM_pos (hh_cont.comp (continuous_rot2D c s))
      (fun p => hh0 _) (fun p => hh1 _)
      (fun p hp => hsupp_rot p (by rcases hp with h1 | h2 <;> [left; right] <;> linarith)),
      stdNormal_prod_expect_continuous hM_pos hh_cont hh0 hh1
        (fun p hp => hsupp p (by rcases hp with h1 | h2 <;> [left; right] <;> linarith))]
    simp_rw [hF_rot_eq]
    -- Define intermediate functions G₁ (p) = F (p.1, p.2 + (s/c) * p.1) and G₂ (p) = G₁ (c * p.1, p.2 / c)
    let G₁ : ℝ × ℝ → ℝ := fun p => F (p.1, p.2 + (s / c) * p.1)
    let G₂ : ℝ × ℝ → ℝ := fun p => G₁ (c * p.1, p.2 / c)
    have hG₁_cont : Continuous G₁ :=
      hF_cont.comp (continuous_fst.prodMk (continuous_snd.add (continuous_const.mul continuous_fst)))
    have hG₂_cont : Continuous G₂ :=
      hG₁_cont.comp ((continuous_const.mul continuous_fst).prodMk (continuous_snd.div_const c))
    have hG₁_supp : ∀ p : ℝ × ℝ, K₁ ≤ |p.1| ∨ K₁ ≤ |p.2| → G₁ p = 0 := fun p hp => by
      apply hF_supp
      by_contra hlt; push_neg at hlt
      rcases hp with h1 | h2
      · linarith
      · have htri : |p.2| ≤ |p.2 + (s / c) * p.1| + |(s / c) * p.1| := by
          have : p.2 = (p.2 + (s / c) * p.1) + -((s / c) * p.1) := by ring
          calc |p.2| = |(p.2 + (s / c) * p.1) + -((s / c) * p.1)| := congrArg abs this
            _ ≤ |p.2 + (s / c) * p.1| + |-((s / c) * p.1)| := abs_add_le _ _
            _ = |p.2 + (s / c) * p.1| + |(s / c) * p.1| := by rw [abs_neg]
        have hmul : |(s / c) * p.1| ≤ |s / c| * R := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hlt.1.le (abs_nonneg _)
        linarith
    have hG₂_supp : ∀ p : ℝ × ℝ, K₂ ≤ |p.1| ∨ K₂ ≤ |p.2| → G₂ p = 0 := fun p hp => by
      apply hG₁_supp
      rcases hp with h1 | h2
      · left
        rw [abs_mul]
        have hK₁c : K₁ / |c| ≤ |p.1| := le_trans (by
          have : K₁ / |c| ≤ max (K₁ / |c|) (|c| * K₁) := le_max_left _ _
          linarith) h1
        have := (div_le_iff₀ hc_abs).mp hK₁c
        linarith
      · right
        rw [abs_div]
        have hcK₁ : |c| * K₁ ≤ |p.2| := le_trans (by
          have : |c| * K₁ ≤ max (K₁ / |c|) (|c| * K₁) := le_max_right _ _
          linarith) h2
        rw [le_div_iff₀ hc_abs]; linarith
    -- Check algebraic identity: F (rot2D c s (x, y)) = G₂ (x - (s/c) * y, y)
    have hfact : ∀ x y : ℝ, F (rot2D c s (x, y)) = G₂ (x + (-(s / c)) * y, y) := fun x y => by
      simp only [G₂, G₁, rot2D]
      congr 1
      refine Prod.ext ?_ ?_
      · field_simp [hc0]; ring
      · field_simp [hc0]
        have hdiff : c * (s * x + c * y) - (y + s * (x * c + -(s * y))) = (c ^ 2 + s ^ 2 - 1) * y := by ring
        rw [hcs, sub_self, zero_mul] at hdiff
        linarith
    simp_rw [hfact]
    have hstep1 := riemannInt_2d_shear_x (F := G₂) (-(s / c)) hK₂_pos
      (by simpa [abs_neg] using hM_ge_K₂) hG₂_cont hG₂_supp
    have hstep2 := riemannInt_2d_diag_scale (F := G₁) hc0 hK₁_pos
      (le_trans (by have := le_max_left (K₁ / |c|) (|c| * K₁); linarith) (le_trans (by linarith [mul_nonneg (abs_nonneg (s / c)) hK₂_pos.le] : K₂ ≤ K₂ + |s / c| * K₂) hM_ge_K₂))
      (le_trans (by have := le_max_right (K₁ / |c|) (|c| * K₁); linarith) (le_trans (by linarith [mul_nonneg (abs_nonneg (s / c)) hK₂_pos.le] : K₂ ≤ K₂ + |s / c| * K₂) hM_ge_K₂))
      (le_trans hK₁_le_K₂ (le_trans (by linarith [mul_nonneg (abs_nonneg (s / c)) hK₂_pos.le] : K₂ ≤ K₂ + |s / c| * K₂) hM_ge_K₂))
      hG₁_cont hG₁_supp
    have hstep3 := riemannInt_2d_shear_y (F := F) (s / c) hR
      (le_trans (show R + |s / c| * R ≤ K₂ from hK₁_le_K₂)
        (le_trans (by linarith [mul_nonneg (abs_nonneg (s / c)) hK₂_pos.le] : K₂ ≤ K₂ + |s / c| * K₂) hM_ge_K₂))
      hF_cont hF_supp
    exact hstep1.trans (hstep2.trans hstep3)

/-- Compactly supported continuous monotone ramp increasing to `1_{Ioo a b}`. -/
private noncomputable def ramp1D (a b : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  min 1 (max 0 (((k : ℝ) + 1) * min (x - a) (b - x)))

private lemma ramp1D_continuous (a b : ℝ) (k : ℕ) : Continuous (ramp1D a b k) :=
  continuous_const.min (continuous_const.max
    (continuous_const.mul ((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id))))

private lemma ramp1D_nonneg (a b : ℝ) (k : ℕ) (x : ℝ) : 0 ≤ ramp1D a b k x :=
  le_min zero_le_one (le_max_left _ _)

private lemma ramp1D_le_one (a b : ℝ) (k : ℕ) (x : ℝ) : ramp1D a b k x ≤ 1 :=
  min_le_left _ _

private lemma ramp1D_mono' (a b : ℝ) (x : ℝ) : Monotone (fun k => ramp1D a b k x) := by
  intro i j hij
  dsimp only
  unfold ramp1D
  by_cases hm : 0 ≤ min (x - a) (b - x)
  · refine min_le_min_left 1 (max_le_max_left 0 ?_)
    exact mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hij) le_rfl) hm
  · push_neg at hm
    have h1 : ((i : ℝ) + 1) * min (x - a) (b - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hm.le
    have h2 : ((j : ℝ) + 1) * min (x - a) (b - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hm.le
    rw [max_eq_left h1, max_eq_left h2]

private lemma ramp1D_eq_zero_of_not_mem {a b : ℝ} (k : ℕ) {x : ℝ} (hx : x ∉ Set.Ioo a b) :
    ramp1D a b k x = 0 := by
  have hm : min (x - a) (b - x) ≤ 0 := by
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
    rcases hx with h1 | h2
    · exact le_trans (min_le_left _ _) (by linarith)
    · exact le_trans (min_le_right _ _) (by linarith)
  unfold ramp1D
  have hle : ((k : ℝ) + 1) * min (x - a) (b - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hm
  rw [max_eq_left hle, min_eq_right zero_le_one]

private lemma ramp1D_tendsto (a b : ℝ) (x : ℝ) :
    Tendsto (fun k => ramp1D a b k x) atTop (𝓝 (by classical exact if x ∈ Set.Ioo a b then (1 : ℝ) else 0)) := by
  classical
  by_cases hx : x ∈ Set.Ioo a b
  · rw [if_pos hx]
    have hm : 0 < min (x - a) (b - x) := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / min (x - a) (b - x))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop K] with k hk
    symm
    unfold ramp1D
    have h1 : 1 ≤ ((k : ℝ) + 1) * min (x - a) (b - x) := by
      have hk' : 1 / min (x - a) (b - x) < (k : ℝ) + 1 := by
        have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      exact ((div_lt_iff₀ hm).mp hk').le
    rw [max_eq_right (le_trans zero_le_one h1), min_eq_left h1]
  · rw [if_neg hx]
    exact tendsto_const_nhds.congr fun k => (ramp1D_eq_zero_of_not_mem k hx).symm

/-- Full 2D rotational invariance of `stdNormal.prod stdNormal` on all Borel sets! -/
lemma stdNormal_prod_rot {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    SubProbEq ((stdNormal.prod stdNormal).map (rot2D c s) (measurable_rot2D c s))
      (stdNormal.prod stdNormal) := by
  refine SubProbMeasure.ext_of_Ioo_prod fun a b c' d' => ?_
  classical
  let R := max (max |a| |b|) (max |c'| |d'|) + 1
  have hR : 0 < R := by positivity
  let f : ℕ → ℝ × ℝ → ℝ := fun k p => ramp1D a b k p.1 * ramp1D c' d' k p.2
  have hf_cont : ∀ k, Continuous (f k) := fun k =>
    ((ramp1D_continuous a b k).comp continuous_fst).mul ((ramp1D_continuous c' d' k).comp continuous_snd)
  have hf_meas : ∀ k, Measurable (f k) := fun k => measurable_of_continuous_prod_real (hf_cont k)
  have hf0 : ∀ k p, 0 ≤ f k p := fun k p => mul_nonneg (ramp1D_nonneg a b k p.1) (ramp1D_nonneg c' d' k p.2)
  have hf1 : ∀ k p, f k p ≤ 1 := fun k p =>
    mul_le_one₀ (ramp1D_le_one a b k p.1) (ramp1D_nonneg c' d' k p.2) (ramp1D_le_one c' d' k p.2)
  have hf_supp : ∀ k (p : ℝ × ℝ), R ≤ |p.1| ∨ R ≤ |p.2| → f k p = 0 := fun k p hp => by
    simp only [f]
    rcases hp with h1 | h2
    · have hnot : p.1 ∉ Set.Ioo a b := by
        intro hmem
        have : |p.1| ≤ max |a| |b| := abs_le.mpr
          ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hmem.1],
           by linarith [le_abs_self b, le_max_right |a| |b|, hmem.2]⟩
        have : max |a| |b| < R := by simp only [R]; linarith [le_max_left (max |a| |b|) (max |c'| |d'|)]
        linarith
      rw [ramp1D_eq_zero_of_not_mem k hnot, zero_mul]
    · have hnot : p.2 ∉ Set.Ioo c' d' := by
        intro hmem
        have : |p.2| ≤ max |c'| |d'| := abs_le.mpr
          ⟨by linarith [neg_abs_le c', le_max_left |c'| |d'|, hmem.1],
           by linarith [le_abs_self d', le_max_right |c'| |d'|, hmem.2]⟩
        have : max |c'| |d'| < R := by simp only [R]; linarith [le_max_right (max |a| |b|) (max |c'| |d'|)]
        linarith
      rw [ramp1D_eq_zero_of_not_mem k hnot, mul_zero]
  have hf_mono : ∀ p, Monotone (fun k => f k p) := fun p i j hij =>
    mul_le_mul (ramp1D_mono' a b p.1 hij) (ramp1D_mono' c' d' p.2 hij)
      (ramp1D_nonneg c' d' i p.2) (ramp1D_nonneg a b j p.1)
  let ind : ℝ × ℝ → ℝ := fun p => if p ∈ Set.Ioo a b ×ˢ Set.Ioo c' d' then (1 : ℝ) else 0
  have hind_meas : Measurable ind :=
    measurable_ite_real ((measurableSet_Ioo_real a b).prod (measurableSet_Ioo_real c' d'))
      measurable_const measurable_const
  have hf_lim : ∀ p, Tendsto (fun k => f k p) atTop (𝓝 (ind p)) := fun p => by
    have hmul := (ramp1D_tendsto a b p.1).mul (ramp1D_tendsto c' d' p.2)
    have hind_eq : (if p.1 ∈ Set.Ioo a b then (1 : ℝ) else 0) * (if p.2 ∈ Set.Ioo c' d' then (1 : ℝ) else 0) = ind p := by
      simp only [ind, Set.mem_prod]; by_cases h1 : p.1 ∈ Set.Ioo a b <;> by_cases h2 : p.2 ∈ Set.Ioo c' d' <;> simp [h1, h2]
    rwa [hind_eq] at hmul
  have ht1 := ((stdNormal.prod stdNormal).map (rot2D c s) (measurable_rot2D c s)).expect_mct hf_meas hind_meas hf_mono hf_lim
  have ht2 := (stdNormal.prod stdNormal).expect_mct hf_meas hind_meas hf_mono hf_lim
  have heq_k : ∀ k, ((stdNormal.prod stdNormal).map (rot2D c s) (measurable_rot2D c s)).expect (f k) =
      (stdNormal.prod stdNormal).expect (f k) := fun k => by
    rw [expect_map]
    exact stdNormal_prod_expect_rot hcs hR (hf_cont k) (hf0 k) (hf1 k) (hf_supp k)
  have hlim_eq := tendsto_nhds_unique ht1 (ht2.congr fun k => (heq_k k).symm)
  simp only [ind] at hlim_eq
  rw [expect_indicator, expect_indicator] at hlim_eq
  exact hlim_eq

/-- Measurability of matrix-vector multiplication `z ↦ A *ᵥ z`. -/
lemma measurable_mulVec {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) :
    Measurable (fun z : Fin N → ℝ => A *ᵥ z) := by
  rw [measurable_pi_iff]
  intro i
  change Measurable (fun z : Fin N → ℝ => ∑ j : Fin N, A i j * z j)
  exact measurable_finset_sum_real Finset.univ fun j _ =>
    measurable_const_mul_real (A i j) (measurable_pi_apply j)

/-- Elementary Givens rotation matrix in distinct coordinates `(i, j)`. -/
def givensMatrix {N : ℕ} (i j : Fin N) (c s : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun r k =>
    if r = i then (if k = i then c else if k = j then -s else 0)
    else if r = j then (if k = i then s else if k = j then c else 0)
    else if r = k then 1 else 0

lemma givensMatrix_mulVec_eq_applyPair {N : ℕ} {i j : Fin N} (hij : i ≠ j) (c s : ℝ)
    (z : Fin N → ℝ) :
    givensMatrix i j c s *ᵥ z = applyPair (rot2D c s) i j z := by
  ext r
  simp only [Matrix.mulVec, dotProduct, givensMatrix, applyPair, rot2D]
  by_cases hri : r = i
  · subst hri
    simp only [↓reduceIte]
    have hsum : ∑ k : Fin N, (if k = r then c else if k = j then -s else 0) * z k =
        c * z r + (-s) * z j := by
      have h1 : ∀ k : Fin N, (if k = r then c else if k = j then -s else 0) * z k =
          (if k = r then c * z r else 0) + (if k = j then (-s) * z j else 0) := fun k => by
        by_cases hkr : k = r
        · subst hkr; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [hkr]
          · simp [hkr, hkj]
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp
    rw [hsum]; ring
  · by_cases hrj : r = j
    · subst hrj
      simp only [hri, ↓reduceIte]
      have hsum : ∑ k : Fin N, (if k = i then s else if k = r then c else 0) * z k =
          s * z i + c * z r := by
        have h1 : ∀ k : Fin N, (if k = i then s else if k = r then c else 0) * z k =
            (if k = i then s * z i else 0) + (if k = r then c * z r else 0) := fun k => by
          by_cases hki : k = i
          · subst hki; simp [hij]
          · by_cases hkr : k = r
            · subst hkr; simp [hki]
            · simp [hki, hkr]
        simp_rw [h1]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp
      rw [hsum]
    · simp only [hri, hrj, ↓reduceIte]
      have h1 : ∀ k : Fin N, (if r = k then (1 : ℝ) else 0) * z k = if k = r then z r else 0 := fun k => by
        by_cases h : k = r
        · subst h; simp
        · have h' : r ≠ k := Ne.symm h; simp [h, h']
      simp_rw [h1]
      rw [Finset.sum_ite_eq']
      simp

lemma givensMatrix_transpose {N : ℕ} {i j : Fin N} (hij : i ≠ j) (c s : ℝ) :
    (givensMatrix i j c s)ᵀ = givensMatrix i j c (-s) := by
  ext r k
  simp only [Matrix.transpose_apply, givensMatrix]
  by_cases hri : r = i
  · subst hri
    by_cases hki : k = r
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp [hij, hij.symm]
      · simp [hki, hkj, Ne.symm hki]
  · by_cases hrj : r = j
    · subst hrj
      by_cases hki : k = i
      · subst hki; simp [hij, hij.symm]
      · by_cases hkj : k = r
        · subst hkj; simp [hri]
        · simp [hri, hki, hkj, Ne.symm hkj]
    · by_cases hki : k = i
      · subst hki; simp [hri, hrj, Ne.symm hri]
      · by_cases hkj : k = j
        · subst hkj; simp [hri, hrj, Ne.symm hrj]
        · by_cases hrk : r = k
          · subst hrk; simp [hri, hrj]
          · simp [hri, hrj, hki, hkj, hrk, Ne.symm hrk]

lemma givensMatrix_mul_transpose {N : ℕ} {i j : Fin N} (hij : i ≠ j) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) :
    givensMatrix i j c s * (givensMatrix i j c s)ᵀ = 1 := by
  have htr := givensMatrix_transpose hij c s
  rw [htr]
  have hmv : ∀ z : Fin N → ℝ,
      givensMatrix i j c s *ᵥ (givensMatrix i j c (-s) *ᵥ z) = z := fun z => by
    rw [givensMatrix_mulVec_eq_applyPair hij, givensMatrix_mulVec_eq_applyPair hij]
    ext t; simp only [applyPair, rot2D]
    by_cases hti : t = i
    · subst hti; simp only [↓reduceIte, hij.symm]
      calc c * (c * z t - -s * z j) - s * (-s * z t + c * z j)
          = (c ^ 2 + s ^ 2) * z t := by ring
        _ = z t := by rw [hcs, one_mul]
    · by_cases htj : t = j
      · subst htj; simp only [hti, ↓reduceIte]
        calc s * (c * z i - -s * z t) + c * (-s * z i + c * z t)
            = (c ^ 2 + s ^ 2) * z t := by ring
          _ = z t := by rw [hcs, one_mul]
      · simp [hti, htj]
  ext r k
  have h1 := congrFun (hmv (Pi.single k 1)) r
  rw [Matrix.mulVec_mulVec] at h1
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, mul_one, eq_comm] using h1

lemma givensMatrix_transpose_mul {N : ℕ} {i j : Fin N} (hij : i ≠ j) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) :
    (givensMatrix i j c s)ᵀ * givensMatrix i j c s = 1 := by
  have h1 := givensMatrix_mul_transpose hij (c := c) (s := -s) (by linarith)
  rw [givensMatrix_transpose hij c (-s), neg_neg] at h1
  rwa [givensMatrix_transpose hij c s]

lemma stdNormalPi_givens {N : ℕ} {i j : Fin N} (hij : i ≠ j) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) :
    SubProbEq ((stdNormalPi N).map (fun z => givensMatrix i j c s *ᵥ z)
      (measurable_mulVec _)) (stdNormalPi N) := by
  refine (map_congr (stdNormalPi N) (measurable_mulVec _)
    (measurable_applyPair (measurable_rot2D c s) i j)
    (givensMatrix_mulVec_eq_applyPair hij c s)).trans ?_
  exact iidSubProb_map_pair (measurable_rot2D c s) (stdNormal_prod_rot hcs) hij

/-- Zeroing out coordinates `1, ..., n` of a vector `v : Fin (n + 1) → ℝ` using Givens rotations. -/
private lemma exists_givens_zero_tail {n : ℕ} (v : Fin (n + 1) → ℝ) :
    ∃ G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      Gᵀ * G = 1 ∧ G * Gᵀ = 1 ∧
      SubProbEq ((stdNormalPi (n + 1)).map (fun z => G *ᵥ z) (measurable_mulVec G)) (stdNormalPi (n + 1)) ∧
      SubProbEq ((stdNormalPi (n + 1)).map (fun z => Gᵀ *ᵥ z) (measurable_mulVec Gᵀ)) (stdNormalPi (n + 1)) ∧
      ∀ i : Fin (n + 1), i ≠ 0 → (G *ᵥ v) i = 0 := by
  -- Inner induction on k ≤ n: zero out coordinates 1 ≤ i.val ≤ k
  suffices h : ∀ k : ℕ, k ≤ n →
      ∃ G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        Gᵀ * G = 1 ∧ G * Gᵀ = 1 ∧
        SubProbEq ((stdNormalPi (n + 1)).map (fun z => G *ᵥ z) (measurable_mulVec G)) (stdNormalPi (n + 1)) ∧
        SubProbEq ((stdNormalPi (n + 1)).map (fun z => Gᵀ *ᵥ z) (measurable_mulVec Gᵀ)) (stdNormalPi (n + 1)) ∧
        ∀ i : Fin (n + 1), 0 < i.val → i.val ≤ k → (G *ᵥ v) i = 0 by
    obtain ⟨G, h1, h2, h3, h4, h5⟩ := h n le_rfl
    exact ⟨G, h1, h2, h3, h4, fun i hi => h5 i (Nat.pos_of_ne_zero (fun hv => hi (Fin.ext hv))) (Nat.lt_succ_iff.mp i.isLt)⟩
  intro k hk
  induction k with
  | zero =>
    refine ⟨1, by simp, by simp, ?_, ?_, fun i hi hle => by omega⟩
    · exact (map_congr _ _ measurable_id (fun z => Matrix.one_mulVec z)).trans (map_id _)
    · rw [Matrix.transpose_one]
      exact (map_congr _ _ measurable_id (fun z => Matrix.one_mulVec z)).trans (map_id _)
  | succ k ih =>
    obtain ⟨G, hG1, hG2, hG3, hG4, hG5⟩ := ih (by omega)
    let w := G *ᵥ v
    let j : Fin (n + 1) := ⟨k + 1, by omega⟩
    have hj0 : (0 : Fin (n + 1)) ≠ j := fun h => by have := congrArg Fin.val h; simp [j] at this
    by_cases hbj : w j = 0
    · refine ⟨G, hG1, hG2, hG3, hG4, fun i hi1 hi2 => ?_⟩
      rcases lt_or_eq_of_le hi2 with hlt | heq
      · exact hG5 i hi1 (Nat.lt_succ_iff.mp hlt)
      · have hij : i = j := Fin.ext heq
        rw [hij]; exact hbj
    · let a := w 0
      let b := w j
      let r := Real.sqrt (a ^ 2 + b ^ 2)
      have hsq_pos : 0 < a ^ 2 + b ^ 2 := by
        have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hbj
        linarith [sq_nonneg a]
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
      let c := a / r
      let s := -b / r
      have hcs : c ^ 2 + s ^ 2 = 1 := by
        simp only [c, s]
        rw [div_pow, div_pow, neg_sq, ← add_div, Real.sq_sqrt hsq_pos.le, div_self hsq_pos.ne']
      let R := givensMatrix (0 : Fin (n + 1)) j c s
      have hR1 : Rᵀ * R = 1 := givensMatrix_transpose_mul hj0 hcs
      have hR2 : R * Rᵀ = 1 := givensMatrix_mul_transpose hj0 hcs
      have hR3 := stdNormalPi_givens hj0 hcs
      have hR4 : SubProbEq ((stdNormalPi (n + 1)).map (fun z => Rᵀ *ᵥ z) (measurable_mulVec Rᵀ)) (stdNormalPi (n + 1)) := by
        have htr : Rᵀ = givensMatrix (0 : Fin (n + 1)) j c (-s) := givensMatrix_transpose hj0 c s
        exact (map_congr _ _ (measurable_mulVec _) (fun z => by rw [htr])).trans
          (stdNormalPi_givens hj0 (by linarith))
      refine ⟨R * G, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ R G, hR1, Matrix.one_mul, hG1]
      · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc G Gᵀ Rᵀ, hG2, Matrix.one_mul, hR2]
      · have hcomp : ∀ z, (R * G) *ᵥ z = R *ᵥ (G *ᵥ z) := fun z => (Matrix.mulVec_mulVec z R G).symm
        exact (map_congr _ _ ((measurable_mulVec R).comp (measurable_mulVec G)) hcomp).trans
          ((map_comp _ _ _).symm.trans ((hG3.map (measurable_mulVec R)).trans hR3))
      · have hcomp : ∀ z, (R * G)ᵀ *ᵥ z = Gᵀ *ᵥ (Rᵀ *ᵥ z) := fun z => by
          rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
        exact (map_congr _ _ ((measurable_mulVec Gᵀ).comp (measurable_mulVec Rᵀ)) hcomp).trans
          ((map_comp _ _ _).symm.trans ((hR4.map (measurable_mulVec Gᵀ)).trans hG4))
      · intro i hi1 hi2
        rw [← Matrix.mulVec_mulVec]
        change (R *ᵥ w) i = 0
        rw [givensMatrix_mulVec_eq_applyPair hj0 c s w]
        simp only [applyPair, rot2D]
        have hi0 : i ≠ 0 := fun h => by rw [h] at hi1; simp at hi1
        by_cases hij : i = j
        · subst hij
          simp only [hi0, ↓reduceIte]
          change s * a + c * b = 0
          simp only [c, s]; ring
        · simp only [hi0, hij, ↓reduceIte]
          have hlt : i.val ≤ k := by
            have hne : i.val ≠ k + 1 := fun h => hij (Fin.ext h)
            omega
          exact hG5 i hi1 hlt

/-- Full `O(N)` orthogonal invariance of `stdNormalPi N`: for every orthogonal matrix `Q`
(`Qᵀ * Q = 1`), `Q *ᵥ Z ~ Z` under `stdNormalPi N`. -/
theorem stdNormalPi_orthogonal {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (hQ : Qᵀ * Q = 1) :
    SubProbEq ((stdNormalPi N).map (fun z => Q *ᵥ z) (measurable_mulVec Q)) (stdNormalPi N) := by
  induction N with
  | zero =>
    refine SubProbMeasure.ext_of_pi_fin fun s _ => ?_
    have hpre : (fun z : Fin 0 → ℝ => Q *ᵥ z) ⁻¹' {v | ∀ i, v i ∈ s i} = {v | ∀ i, v i ∈ s i} := by
      ext z; simp
    exact congrArg (stdNormalPi 0).prob hpre
  | succ n ih =>
    -- Step 1: Zero out the tail of column 0 of Q via Givens rotations G
    obtain ⟨G, hG1, hG2, hG3, hG4, hG5⟩ := exists_givens_zero_tail (fun i => Q i 0)
    let Q₁ := G * Q
    have hQ₁_orth : Q₁ᵀ * Q₁ = 1 := by
      simp only [Q₁, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Gᵀ G Q, hG1, Matrix.one_mul, hQ]
    have hQ₁_col0 : ∀ i : Fin (n + 1), i ≠ 0 → Q₁ i 0 = 0 := fun i hi => by
      have : Q₁ i 0 = (G *ᵥ (fun k => Q k 0)) i := by simp [Q₁, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [this]; exact hG5 i hi
    have hQ₁_00_sq : (Q₁ 0 0) ^ 2 = 1 := by
      have h00 := congrFun (congrFun hQ₁_orth 0) 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h00
      rw [Fin.sum_univ_succ] at h00
      have hrest : ∑ i : Fin n, Q₁ i.succ 0 * Q₁ i.succ 0 = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hQ₁_col0 i.succ (Fin.succ_ne_zero i), mul_zero]
      rw [hrest, add_zero, ← sq] at h00
      exact h00
    -- Step 2: Sign-flip coordinate 0 if Q₁ 0 0 = -1
    let sgn : ℝ := Q₁ 0 0
    have hsgn_sq : sgn ^ 2 = 1 := hQ₁_00_sq
    let S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.diagonal (Fin.cons (α := fun _ => ℝ) sgn (fun _ => 1))
    have hS_mul : S * S = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        refine Fin.cases ?_ (fun k => ?_) i
        · simpa [sq] using hsgn_sq
        · simp
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    have hS_tr : Sᵀ = S := Matrix.diagonal_transpose _
    have hS_inv : SubProbEq ((stdNormalPi (n + 1)).map (fun z => S *ᵥ z) (measurable_mulVec S))
        (stdNormalPi (n + 1)) := by
      rcases sq_eq_one_iff.mp hsgn_sq with hs1 | hs1
      · have hS1 : ∀ z, S *ᵥ z = z := fun z => by
          ext i; simp only [S, Matrix.mulVec_diagonal]
          refine Fin.cases ?_ (fun k => ?_) i <;> simp [hs1]
        exact (map_congr _ _ measurable_id hS1).trans (map_id _)
      · have hSneg : ∀ z, S *ᵥ z = Fin.cons (α := fun _ => ℝ) (-(z 0)) (Fin.tail z) := fun z => by
          ext i; simp only [S, Matrix.mulVec_diagonal]
          refine Fin.cases ?_ (fun k => ?_) i <;> simp [hs1, Fin.tail]
        exact (map_congr _ _ _ hSneg).trans
          (iidSubProb_map_zero (measurable_of_continuous_real continuous_neg) stdNormal_neg)
    -- Step 3: Q₂ = S * Q₁ has block-diagonal form diag(1, R) with Rᵀ * R = 1!
    let Q₂ := S * Q₁
    have hQ₂_orth : Q₂ᵀ * Q₂ = 1 := by
      simp only [Q₂, Matrix.transpose_mul, hS_tr, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc S S Q₁, hS_mul, Matrix.one_mul, hQ₁_orth]
    have hQ₂_00 : Q₂ 0 0 = 1 := by
      change (S * Q₁) 0 0 = 1
      rw [Matrix.diagonal_mul]; simpa [sgn, sq] using hsgn_sq
    have hQ₂_col0 : ∀ i : Fin (n + 1), i ≠ 0 → Q₂ i 0 = 0 := fun i hi => by
      change (S * Q₁) i 0 = 0
      rw [Matrix.diagonal_mul, hQ₁_col0 i hi, mul_zero]
    have hQ₂_row0 : ∀ j : Fin (n + 1), j ≠ 0 → Q₂ 0 j = 0 := fun j hj => by
      have h0j := congrFun (congrFun hQ₂_orth 0) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne hj.symm] at h0j
      rw [Fin.sum_univ_succ] at h0j
      have hrest : ∑ i : Fin n, Q₂ i.succ 0 * Q₂ i.succ j = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hQ₂_col0 i.succ (Fin.succ_ne_zero i), zero_mul]
      rw [hrest, add_zero, hQ₂_00, one_mul] at h0j
      exact h0j
    let R : Matrix (Fin n) (Fin n) ℝ := fun i j => Q₂ i.succ j.succ
    have hR_orth : Rᵀ * R = 1 := by
      ext i j
      have hij := congrFun (congrFun hQ₂_orth i.succ) j.succ
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.succ_inj] at hij ⊢
      rw [Fin.sum_univ_succ, hQ₂_row0 i.succ (Fin.succ_ne_zero i), zero_mul, zero_add] at hij
      exact hij
    have hR_inv := ih R hR_orth
    have hQ₂_inv : SubProbEq ((stdNormalPi (n + 1)).map (fun z => Q₂ *ᵥ z) (measurable_mulVec Q₂))
        (stdNormalPi (n + 1)) := by
      have hblock : ∀ z : Fin (n + 1) → ℝ,
          Q₂ *ᵥ z = Fin.cons (α := fun _ => ℝ) (z 0) (R *ᵥ Fin.tail z) := fun z => by
        ext i
        refine Fin.cases ?_ (fun k => ?_) i
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hQ₂_00, one_mul, Fin.cons_zero]
          have hrest : ∑ j : Fin n, Q₂ 0 j.succ * z j.succ = 0 :=
            Finset.sum_eq_zero fun j _ => by rw [hQ₂_row0 j.succ (Fin.succ_ne_zero j), zero_mul]
          linarith
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hQ₂_col0 k.succ (Fin.succ_ne_zero k),
            zero_mul, zero_add, Fin.cons_succ, R, Fin.tail]
      -- Pushforward via stdNormal.prod (stdNormalPi n)
      let fCons : ℝ × (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun p => Fin.cons (α := fun _ => ℝ) p.1 p.2
      have hcomm : ∀ p : ℝ × (Fin n → ℝ),
          ((fun z => Q₂ *ᵥ z) ∘ fCons) p = (fCons ∘ Prod.map id (fun w => R *ᵥ w)) p := fun p => by
        simp only [Function.comp_apply, fCons, Prod.map]
        rw [hblock]; simp
      change SubProbEq (((stdNormal.prod (stdNormalPi n)).map fCons measurable_finCons).map
        (fun z => Q₂ *ᵥ z) (measurable_mulVec Q₂)) ((stdNormal.prod (stdNormalPi n)).map fCons measurable_finCons)
      refine (map_comp _ _ _).trans ?_
      have h1 : SubProbEq ((stdNormal.prod (stdNormalPi n)).map ((fun z => Q₂ *ᵥ z) ∘ fCons)
          ((measurable_mulVec Q₂).comp measurable_finCons))
          (((stdNormal.prod (stdNormalPi n)).map (Prod.map id (fun w => R *ᵥ w))
            (measurable_id.prodMap (measurable_mulVec R))).map fCons measurable_finCons) :=
        (map_congr _ _ (measurable_finCons.comp (measurable_id.prodMap (measurable_mulVec R))) hcomm).trans
          (map_comp _ _ _).symm
      have h2 : SubProbEq ((stdNormal.prod (stdNormalPi n)).map (Prod.map id (fun w => R *ᵥ w))
            (measurable_id.prodMap (measurable_mulVec R))) (stdNormal.prod (stdNormalPi n)) :=
        (prod_map stdNormal (stdNormalPi n) measurable_id (measurable_mulVec R)).symm.trans
          (prod_congr (map_id stdNormal) hR_inv)
      exact h1.trans (h2.map measurable_finCons)
    -- Step 4: Q = Gᵀ * S * Q₂!
    have hQ_eq : Q = Gᵀ * (S * Q₂) := by
      simp only [Q₂, Q₁]
      rw [← Matrix.mul_assoc S S (G * Q), hS_mul, Matrix.one_mul, ← Matrix.mul_assoc Gᵀ G Q, hG1, Matrix.one_mul]
    have hQ_mv : ∀ z, Q *ᵥ z = Gᵀ *ᵥ (S *ᵥ (Q₂ *ᵥ z)) := fun z => by
      conv_lhs => rw [hQ_eq]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hchain := (((hQ₂_inv.map (measurable_mulVec S)).trans hS_inv).map (measurable_mulVec Gᵀ)).trans hG4
    refine SubProbEq.trans ?_ hchain
    exact (map_congr _ _ ((measurable_mulVec Gᵀ).comp ((measurable_mulVec S).comp (measurable_mulVec Q₂))) hQ_mv).trans
      ((map_comp _ _ _).symm.trans ((map_comp _ _ _).symm.map (measurable_mulVec Gᵀ)))

end OrthogonalInvariance

end MeasuresAndInvariance

/-! ### Section 4: Authoritative Hüsler–Reiss Definitions, `centeredGaussian` & General HR Properties -/

section HuslerReissDefinitions

open SubProbMeasure

/-! #### 4.1 Variogram Matrices, Hüsler–Reiss Covariances & Elementary Cholesky / Householder -/

/-- A valid (weakly) conditionally negative definite variogram matrix: symmetric, zero diagonal,
and `vᵀ Γ v ≤ 0` for all `v` with `∑ a, v a = 0`. -/
def IsVariogramMatrix {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Γ.IsSymm ∧ (∀ a : Fin d, Γ a a = 0) ∧
    ∀ v : Fin d → ℝ, (∑ a : Fin d, v a) = 0 → dotProduct v (Γ *ᵥ v) ≤ 0

/-- A strictly conditionally negative definite variogram matrix (`vᵀ Γ v < 0` for all `0 ≠ v ⊥ 1`),
as in Engelke, Lalancette & Volgushev (2021). -/
def IsStrictVariogramMatrix {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Γ.IsSymm ∧ (∀ a : Fin d, Γ a a = 0) ∧
    ∀ v : Fin d → ℝ, (∑ a : Fin d, v a) = 0 → v ≠ 0 → dotProduct v (Γ *ᵥ v) < 0

lemma IsStrictVariogramMatrix.toVariogram {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ}
    (hΓ : IsStrictVariogramMatrix Γ) : IsVariogramMatrix Γ :=
  ⟨hΓ.1, hΓ.2.1, fun v hv => by
    by_cases hv0 : v = 0
    · subst hv0; simp
    · exact (hΓ.2.2 v hv hv0).le⟩

/-- Coordinate deletion map `Fin (d - 1) ↪ Fin d` omitting index `m : Fin d`. -/
def deleteIdx {d : ℕ} (m : Fin d) (i : Fin (d - 1)) : Fin d :=
  if i.val < m.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

lemma deleteIdx_ne {d : ℕ} (m : Fin d) (i : Fin (d - 1)) : deleteIdx m i ≠ m := by
  unfold deleteIdx
  split_ifs with h <;> intro heq <;> have := congrArg Fin.val heq <;> dsimp at this <;> omega

lemma deleteIdx_injective {d : ℕ} (m : Fin d) : Function.Injective (deleteIdx m) := by
  intro i j hij
  unfold deleteIdx at hij
  have hv := congrArg Fin.val hij
  split_ifs at hv <;> dsimp at hv <;> exact Fin.ext (by omega)

lemma deleteIdx_surjective {d : ℕ} (m : Fin d) {j : Fin d} (hjm : j ≠ m) :
    ∃ i : Fin (d - 1), deleteIdx m i = j := by
  have hne : j.val ≠ m.val := fun h => hjm (Fin.ext h)
  by_cases hlt : j.val < m.val
  · refine ⟨⟨j.val, by omega⟩, ?_⟩
    unfold deleteIdx; simp [hlt]
  · refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
    unfold deleteIdx
    have hnot : ¬ (j.val - 1 < m.val) := by omega
    simp only [hnot, ↓reduceIte]
    exact Fin.ext (by dsimp only; omega)

/-- The `(d - 1) × (d - 1)` Hüsler–Reiss covariance matrix `Σ^(m)` with entries
`(Γ_{im} + Γ_{jm} - Γ_{ij}) / 2` for `i, j ≠ m`. -/
noncomputable def hrCovMatrix {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) (m : Fin d) :
    Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ :=
  fun i j => (Γ (deleteIdx m i) m + Γ (deleteIdx m j) m - Γ (deleteIdx m i) (deleteIdx m j)) / 2

/-- Symmetric real positive semidefinite matrix predicate. -/
def IsRealPosSemidef {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  C.IsSymm ∧ ∀ w : Fin n → ℝ, 0 ≤ dotProduct w (C *ᵥ w)

lemma IsVariogramMatrix.entry_nonneg {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ}
    (hΓ : IsVariogramMatrix Γ) (a b : Fin d) : 0 ≤ Γ a b := by
  by_cases hab : a = b
  · subst hab; rw [hΓ.2.1]
  · classical
    let v : Fin d → ℝ := fun k => (if k = a then 1 else 0) - (if k = b then 1 else 0)
    have hsum : ∑ k : Fin d, v k = 0 := by
      simp only [v, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
    have hneg := hΓ.2.2 v hsum
    have hsym : Γ b a = Γ a b := congrFun (congrFun hΓ.1 a) b
    have hcalc : dotProduct v (Γ *ᵥ v) = -2 * Γ a b := by
      simp only [dotProduct, Matrix.mulVec, v]
      have hrow : ∀ r : Fin d, ∑ c : Fin d, Γ r c * ((if c = a then (1 : ℝ) else 0) - (if c = b then 1 else 0)) =
          Γ r a - Γ r b := fun r => by
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
        simp
      simp_rw [hrow, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
      simp [hΓ.2.1 a, hΓ.2.1 b, hsym]
      ring
    linarith

lemma hrCovMatrix_posSemidef {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ}
    (hΓ : IsVariogramMatrix Γ) (m : Fin d) : IsRealPosSemidef (hrCovMatrix Γ m) := by
  constructor
  · ext i j
    simp only [Matrix.transpose_apply, hrCovMatrix]
    have hsym : Γ (deleteIdx m j) (deleteIdx m i) = Γ (deleteIdx m i) (deleteIdx m j) :=
      congrFun (congrFun hΓ.1 (deleteIdx m i)) (deleteIdx m j)
    rw [hsym]; ring
  · intro w
    classical
    -- Extend w : Fin (d - 1) → ℝ to v : Fin d → ℝ with v m = - ∑ i, w i!
    let v : Fin d → ℝ := fun k =>
      if h : k = m then -(∑ i : Fin (d - 1), w i)
      else w (Classical.choose (deleteIdx_surjective m h))
    have hv_del : ∀ i : Fin (d - 1), v (deleteIdx m i) = w i := fun i => by
      simp only [v, dif_neg (deleteIdx_ne m i)]
      congr 1
      exact deleteIdx_injective m (Classical.choose_spec (deleteIdx_surjective m (deleteIdx_ne m i)))
    have hv_m : v m = -(∑ i : Fin (d - 1), w i) := by simp [v]
    -- Helper: ∑ k : Fin d, f k = f m + ∑ i : Fin (d - 1), f (deleteIdx m i)
    have hsum_split : ∀ f : Fin d → ℝ,
        ∑ k : Fin d, f k = f m + ∑ i : Fin (d - 1), f (deleteIdx m i) := fun f => by
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ m)]
      congr 1
      symm
      refine Finset.sum_bij (fun i _ => deleteIdx m i) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_erase.mpr ⟨deleteIdx_ne m i, Finset.mem_univ _⟩
      · intro i₁ _ i₂ _ h; exact deleteIdx_injective m h
      · intro k hk
        obtain ⟨i, hi⟩ := deleteIdx_surjective m (Finset.mem_erase.mp hk).1
        exact ⟨i, Finset.mem_univ i, hi⟩
      · intro _ _; rfl
    have hv_sum : ∑ k : Fin d, v k = 0 := by
      rw [hsum_split v, hv_m]
      simp_rw [hv_del]
      ring
    have hneg := hΓ.2.2 v hv_sum
    have hquad : dotProduct v (Γ *ᵥ v) = -2 * dotProduct w (hrCovMatrix Γ m *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec]
      rw [hsum_split]
      simp_rw [hsum_split (fun c => Γ _ c * v c)]
      simp_rw [hv_del, hv_m, hΓ.2.1 m, zero_mul, zero_add]
      have hsym_m : ∀ i : Fin (d - 1), Γ m (deleteIdx m i) = Γ (deleteIdx m i) m := fun i =>
        congrFun (congrFun hΓ.1 (deleteIdx m i)) m
      simp_rw [hsym_m, hrCovMatrix]
      -- Expand both sides as double sums over Fin (d - 1) × Fin (d - 1)!
      have hL : (-(∑ i : Fin (d - 1), w i)) * (∑ j : Fin (d - 1), Γ (deleteIdx m j) m * w j) +
          ∑ i : Fin (d - 1), w i * (Γ (deleteIdx m i) m * (-(∑ j : Fin (d - 1), w j)) +
            ∑ j : Fin (d - 1), Γ (deleteIdx m i) (deleteIdx m j) * w j) =
          ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
            w i * w j * (Γ (deleteIdx m i) (deleteIdx m j) - Γ (deleteIdx m i) m - Γ (deleteIdx m j) m) := by
        have h1 : ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
            w i * w j * (Γ (deleteIdx m i) (deleteIdx m j) - Γ (deleteIdx m i) m - Γ (deleteIdx m j) m) =
            (∑ i : Fin (d - 1), ∑ j : Fin (d - 1), w i * (Γ (deleteIdx m i) (deleteIdx m j) * w j)) -
            (∑ i : Fin (d - 1), ∑ j : Fin (d - 1), w i * (Γ (deleteIdx m i) m * w j)) -
            (∑ i : Fin (d - 1), ∑ j : Fin (d - 1), w i * (Γ (deleteIdx m j) m * w j)) := by
          simp_rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have hL1 : (-(∑ i : Fin (d - 1), w i)) * (∑ j : Fin (d - 1), Γ (deleteIdx m j) m * w j) =
            -(∑ i : Fin (d - 1), ∑ j : Fin (d - 1), w i * (Γ (deleteIdx m j) m * w j)) := by
          rw [neg_mul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
        have hL2 : ∑ i : Fin (d - 1), w i * (Γ (deleteIdx m i) m * (-(∑ j : Fin (d - 1), w j)) +
            ∑ j : Fin (d - 1), Γ (deleteIdx m i) (deleteIdx m j) * w j) =
            -(∑ i : Fin (d - 1), ∑ j : Fin (d - 1), w i * (Γ (deleteIdx m i) m * w j)) +
            ∑ i : Fin (d - 1), ∑ j : Fin (d - 1), w i * (Γ (deleteIdx m i) (deleteIdx m j) * w j) := by
          have hterm : ∀ i : Fin (d - 1),
              w i * (Γ (deleteIdx m i) m * (-(∑ j : Fin (d - 1), w j)) +
                ∑ j : Fin (d - 1), Γ (deleteIdx m i) (deleteIdx m j) * w j) =
              -(∑ j : Fin (d - 1), w i * (Γ (deleteIdx m i) m * w j)) +
              ∑ j : Fin (d - 1), w i * (Γ (deleteIdx m i) (deleteIdx m j) * w j) := fun i => by
            rw [mul_add, mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        rw [h1, hL1, hL2]; ring
      have hR : -2 * ∑ i : Fin (d - 1), w i * ∑ j : Fin (d - 1),
          ((Γ (deleteIdx m i) m + Γ (deleteIdx m j) m - Γ (deleteIdx m i) (deleteIdx m j)) / 2 * w j) =
          ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
            w i * w j * (Γ (deleteIdx m i) (deleteIdx m j) - Γ (deleteIdx m i) m - Γ (deleteIdx m j) m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hL, hR]
    linarith

/-- Elementary Cholesky factorization: every real symmetric positive semidefinite matrix `C`
factors as `A * Aᵀ = C`. -/
lemma exists_mul_transpose_eq_of_posSemidef {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsRealPosSemidef C) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A * Aᵀ = C := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    ext i; exact i.elim0
  | succ n ih =>
    have hα_nn : 0 ≤ C 0 0 := by
      have h := hC.2 (Pi.single 0 1)
      simpa [dotProduct, Matrix.mulVec_single, Pi.single_apply] using h
    by_cases hα0 : C 0 0 = 0
    · -- Zero pivot: entire 0-th row and column vanish!
      have hrow0 : ∀ j : Fin n, C 0 j.succ = 0 := by
        intro j
        have hsym_j : C j.succ 0 = C 0 j.succ := congrFun (congrFun hC.1 0) j.succ
        by_contra hne
        let t : ℝ := -(C j.succ j.succ + 1) / (2 * C 0 j.succ)
        let w : Fin (n + 1) → ℝ := fun k => (if k = 0 then t else 0) + (if k = j.succ then 1 else 0)
        have hpos := hC.2 w
        have hcalc : dotProduct w (C *ᵥ w) = 2 * t * C 0 j.succ + C j.succ j.succ := by
          simp only [dotProduct, Matrix.mulVec, w]
          have hmv : ∀ r : Fin (n + 1), ∑ c : Fin (n + 1), C r c * ((if c = 0 then t else 0) + (if c = j.succ then 1 else 0)) =
              C r 0 * t + C r j.succ := fun r => by
            simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq']
            simp
          simp_rw [hmv, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq']
          simp [hα0, hsym_j]
          ring
        have hval : 2 * t * C 0 j.succ = -(C j.succ j.succ + 1) := by
          simp only [t]; field_simp [hne]
        linarith
      let C' : Matrix (Fin n) (Fin n) ℝ := fun i j => C i.succ j.succ
      have hC' : IsRealPosSemidef C' := by
        constructor
        · ext i j; exact congrFun (congrFun hC.1 i.succ) j.succ
        · intro u
          have h := hC.2 (Fin.cons (α := fun _ => ℝ) 0 u)
          simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, C'] using h
      obtain ⟨A', hA'⟩ := ih hC'
      let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        fun i j => Fin.cases 0 (fun i' => Fin.cases 0 (fun j' => A' i' j') j) i
      refine ⟨A, ?_⟩
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [A, hα0]
      · simp [A, hrow0 j']
      · have hsym : C i'.succ 0 = C 0 i'.succ := congrFun (congrFun hC.1 0) i'.succ
        simp [A, hsym, hrow0 i']
      · rw [Fin.sum_univ_succ]
        have hAA' := congrFun (congrFun hA' i') j'
        simpa [A, Matrix.mul_apply, Matrix.transpose_apply, C'] using hAA'
    · -- Positive pivot α = C 0 0 > 0: Schur complement!
      have hα_pos : 0 < C 0 0 := lt_of_le_of_ne hα_nn (Ne.symm hα0)
      let r : ℝ := Real.sqrt (C 0 0)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hα_pos
      have hr_sq : r ^ 2 = C 0 0 := Real.sq_sqrt hα_nn
      let b : Fin n → ℝ := fun i => C i.succ 0 / r
      let C' : Matrix (Fin n) (Fin n) ℝ := fun i j => C i.succ j.succ - b i * b j
      have hC' : IsRealPosSemidef C' := by
        constructor
        · ext i j
          simp only [Matrix.transpose_apply, C']
          have hsym : C j.succ i.succ = C i.succ j.succ := congrFun (congrFun hC.1 i.succ) j.succ
          rw [hsym]; ring
        · intro u
          let t : ℝ := -(∑ i : Fin n, b i * u i) / r
          have hpos := hC.2 (Fin.cons (α := fun _ => ℝ) t u)
          have hsym_0 : ∀ j : Fin n, C 0 j.succ = r * b j := fun j => by
            have hsym : C 0 j.succ = C j.succ 0 := congrFun (congrFun hC.1 j.succ) 0
            rw [hsym]; simp only [b]; field_simp [hr_pos.ne']
          have hsym_1 : ∀ i : Fin n, C i.succ 0 = r * b i := fun i => by
            simp only [b]; field_simp [hr_pos.ne']
          have hquad : dotProduct (Fin.cons (α := fun _ => ℝ) t u) (C *ᵥ Fin.cons (α := fun _ => ℝ) t u) =
              dotProduct u (C' *ᵥ u) := by
            simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, C']
            simp_rw [hsym_0, hsym_1, sub_mul, Finset.sum_sub_distrib, mul_sub]
            let S := ∑ i : Fin n, b i * u i
            have hS_eq1 : ∑ j : Fin n, r * b j * u j = r * S := by
              simp only [S, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            have hS_eq2 : ∑ i : Fin n, u i * (r * b i * t + ∑ j : Fin n, C i.succ j.succ * u j) =
                r * t * S + ∑ i : Fin n, u i * ∑ j : Fin n, C i.succ j.succ * u j := by
              simp_rw [mul_add, Finset.sum_add_distrib]
              congr 1
              simp only [S, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
            have hS_eq3 : ∑ i : Fin n, u i * ∑ j : Fin n, b i * b j * u j = S ^ 2 := by
              simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            rw [Finset.sum_sub_distrib, hS_eq1, hS_eq2, hS_eq3, ← hr_sq]
            have ht_eq : r * t = -S := by simp only [t, S]; field_simp [hr_pos.ne']
            have hcalc : t * (r ^ 2 * t + r * S) + r * t * S = -S ^ 2 := by
              have h1 : r ^ 2 * t = r * (r * t) := by ring
              have h2 : t * (r * (r * t) + r * S) = (r * t) * (r * t + S) := by ring
              rw [h1, h2, ht_eq]; ring
            linarith
          linarith
      obtain ⟨A', hA'⟩ := ih hC'
      let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        fun i j => Fin.cases (Fin.cases r (fun _ => 0) j) (fun i' => Fin.cases (b i') (fun j' => A' i' j') j) i
      refine ⟨A, ?_⟩
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · rw [Fin.sum_univ_succ]; simp [A, ← sq, hr_sq]
      · rw [Fin.sum_univ_succ]
        have hsym : C 0 j'.succ = C j'.succ 0 := congrFun (congrFun hC.1 j'.succ) 0
        simp only [A, Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero, hsym, b]
        field_simp [hr_pos.ne']
      · rw [Fin.sum_univ_succ]
        simp only [A, Fin.cases_zero, Fin.cases_succ, mul_zero, Finset.sum_const_zero, add_zero, b]
        field_simp [hr_pos.ne']
      · rw [Fin.sum_univ_succ]
        have hAA' := congrFun (congrFun hA' i') j'
        simp only [A, Fin.cases_zero, Fin.cases_succ]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, C'] at hAA'
        linarith

/-- Householder reflection matrix `H(w) = I - (2 / (w ⬝ᵥ w)) w wᵀ` (or `I` if `w = 0`). -/
noncomputable def householderMatrix {N : ℕ} (w : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  if w ⬝ᵥ w = 0 then 1
  else fun i j => (if i = j then 1 else 0) - (2 / (w ⬝ᵥ w)) * w i * w j

lemma dotProduct_self_eq_zero_iff {N : ℕ} (w : Fin N → ℝ) : w ⬝ᵥ w = 0 ↔ w = 0 := by
  constructor
  · intro h
    ext i
    have hnn : ∀ k : Fin N, 0 ≤ w k * w k := fun k => mul_self_nonneg (w k)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnn k)).mp h i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp h0
  · rintro rfl; simp

lemma householderMatrix_transpose {N : ℕ} (w : Fin N → ℝ) :
    (householderMatrix w)ᵀ = householderMatrix w := by
  unfold householderMatrix
  split_ifs with h
  · exact Matrix.transpose_one
  · ext i j; simp only [Matrix.transpose_apply, eq_comm]; ring

lemma householderMatrix_mul_self {N : ℕ} (w : Fin N → ℝ) :
    householderMatrix w * householderMatrix w = 1 := by
  unfold householderMatrix
  split_ifs with h
  · exact Matrix.one_mul 1
  · ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply]
    let c := 2 / (w ⬝ᵥ w)
    change ∑ k : Fin N, ((if i = k then (1 : ℝ) else 0) - c * w i * w k) *
        ((if k = j then 1 else 0) - c * w k * w j) = if i = j then 1 else 0
    have h1 : ∀ k : Fin N,
        ((if i = k then (1 : ℝ) else 0) - c * w i * w k) * ((if k = j then 1 else 0) - c * w k * w j) =
        (if k = i then (if k = j then (1 : ℝ) else 0) else 0) -
        (if k = i then c * w i * w j else 0) -
        (if k = j then c * w i * w j else 0) +
        (c ^ 2 * w i * w j) * (w k * w k) := fun k => by
      by_cases hki : k = i
      · subst hki; by_cases hkj : k = j
        · subst hkj; simp; ring
        · simp [hkj]; ring
      · by_cases hkj : k = j
        · subst hkj; simp [hki, Ne.symm hki]; ring
        · simp [hki, hkj, Ne.symm hki]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have hdot : ∑ k : Fin N, w k * w k = w ⬝ᵥ w := rfl
    rw [hdot]
    have hc : c ^ 2 * (w ⬝ᵥ w) = 2 * c := by simp only [c]; field_simp [h]
    have hterm : c ^ 2 * w i * w j * (w ⬝ᵥ w) = 2 * (c * w i * w j) := by
      have : c ^ 2 * w i * w j * (w ⬝ᵥ w) = (c ^ 2 * (w ⬝ᵥ w)) * w i * w j := by ring
      rw [this, hc]; ring
    linarith

lemma householderMatrix_vecMul {N : ℕ} (w v : Fin N → ℝ) :
    v ᵥ* householderMatrix w = fun j => v j - (if w ⬝ᵥ w = 0 then 0 else (2 * (v ⬝ᵥ w) / (w ⬝ᵥ w)) * w j) := by
  unfold householderMatrix
  ext j
  split_ifs with h
  · simp [Matrix.vecMul_one]
  · let d := w ⬝ᵥ w
    change ∑ k : Fin N, v k * ((if k = j then (1 : ℝ) else 0) - 2 / d * w k * w j) =
      v j - 2 * (v ⬝ᵥ w) / d * w j
    have h1 : ∀ k : Fin N, v k * ((if k = j then (1 : ℝ) else 0) - 2 / d * w k * w j) =
        (if k = j then v j else 0) - (2 / d * w j) * (v k * w k) := fun k => by
      by_cases hkj : k = j
      · subst hkj; simp; ring
      · simp [hkj]; ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have hdot : ∑ k : Fin N, v k * w k = v ⬝ᵥ w := rfl
    rw [hdot]; ring

/-- Elementary orthogonal extension lemma: if `A, B : Matrix (Fin m) (Fin N) ℝ` satisfy `A * Aᵀ = B * Bᵀ`,
then there exists an orthogonal matrix `Q : Matrix (Fin N) (Fin N) ℝ` (`Qᵀ * Q = 1 ∧ Q * Qᵀ = 1`)
such that `A = B * Q`. -/
lemma exists_orthogonal_mul_eq {m N : ℕ} (A B : Matrix (Fin m) (Fin N) ℝ)
    (hAB : A * Aᵀ = B * Bᵀ) :
    ∃ Q : Matrix (Fin N) (Fin N) ℝ, Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ A = B * Q := by
  induction m with
  | zero =>
    refine ⟨1, by simp, by simp, ?_⟩
    ext i; exact i.elim0
  | succ m ih =>
    let A' : Matrix (Fin m) (Fin N) ℝ := fun i => A i.succ
    let B' : Matrix (Fin m) (Fin N) ℝ := fun i => B i.succ
    have hAB' : A' * A'ᵀ = B' * B'ᵀ := by
      ext i j
      exact congrFun (congrFun hAB i.succ) j.succ
    obtain ⟨Q₁, hQ₁_tr, hQ₁_mul, hQ₁_eq⟩ := ih A' B' hAB'
    let B₁ : Matrix (Fin (m + 1)) (Fin N) ℝ := B * Q₁
    have hB₁_gram : A * Aᵀ = B₁ * B₁ᵀ := by
      simp only [B₁, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q₁ Q₁ᵀ Bᵀ, hQ₁_mul, Matrix.one_mul, hAB]
    have hB₁_succ : ∀ i : Fin m, B₁ i.succ = A i.succ := fun i => by
      ext j
      have h := congrFun (congrFun hQ₁_eq i) j
      simpa [B₁, A', B', Matrix.mul_apply] using h.symm
    let u : Fin N → ℝ := A 0
    let v : Fin N → ℝ := B₁ 0
    let w : Fin N → ℝ := fun k => v k - u k
    let H : Matrix (Fin N) (Fin N) ℝ := householderMatrix w
    have hH_tr : Hᵀ = H := householderMatrix_transpose w
    have hH_sq : H * H = 1 := householderMatrix_mul_self w
    refine ⟨Q₁ * H, ?_, ?_, ?_⟩
    · rw [Matrix.transpose_mul, hH_tr, Matrix.mul_assoc, ← Matrix.mul_assoc Q₁ᵀ Q₁ H, hQ₁_tr, Matrix.one_mul, hH_sq]
    · rw [Matrix.transpose_mul, hH_tr, Matrix.mul_assoc, ← Matrix.mul_assoc H H Q₁ᵀ, hH_sq, Matrix.one_mul, hQ₁_mul]
    · rw [← Matrix.mul_assoc]
      change A = B₁ * H
      ext i j
      have hrow_mul : ∀ r : Fin (m + 1), (B₁ * H) r j = (B₁ r ᵥ* H) j := fun r => by
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
      rw [hrow_mul i, householderMatrix_vecMul]
      refine Fin.cases ?_ (fun i' => ?_) i
      · -- Row 0: v ᵥ* H = u!
        change u j = v j - if w ⬝ᵥ w = 0 then 0 else 2 * (v ⬝ᵥ w) / (w ⬝ᵥ w) * w j
        by_cases hw0 : w ⬝ᵥ w = 0
        · rw [if_pos hw0, sub_zero]
          have hw_eq := (dotProduct_self_eq_zero_iff w).mp hw0
          have hj := congrFun hw_eq j
          simp only [w, Pi.zero_apply] at hj
          linarith
        · rw [if_neg hw0]
          have huu_vv : u ⬝ᵥ u = v ⬝ᵥ v := by
            have h00 := congrFun (congrFun hB₁_gram 0) 0
            simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, u, v] using h00
          have hdot_rel : w ⬝ᵥ w = 2 * (v ⬝ᵥ w) := by
            simp only [dotProduct, w] at huu_vv ⊢
            have h1 : ∑ k : Fin N, (v k - u k) * (v k - u k) =
                (∑ k : Fin N, v k * v k) - 2 * (∑ k : Fin N, v k * u k) + (∑ k : Fin N, u k * u k) := by
              have hexp : ∀ k : Fin N, (v k - u k) * (v k - u k) =
                  v k * v k - 2 * (v k * u k) + u k * u k := fun k => by ring
              simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
            have h2 : ∑ k : Fin N, v k * (v k - u k) =
                (∑ k : Fin N, v k * v k) - (∑ k : Fin N, v k * u k) := by
              simp_rw [mul_sub, Finset.sum_sub_distrib]
            rw [h1, h2, huu_vv]; ring
          rw [← hdot_rel, div_self hw0, one_mul]
          simp only [w]; ring
      · -- Rows i'.succ: B₁ i'.succ ⬝ᵥ w = 0, so unchanged!
        rw [hB₁_succ i']
        have horth : A i'.succ ⬝ᵥ w = 0 := by
          have hi0 := congrFun (congrFun hB₁_gram i'.succ) 0
          have h1 : A i'.succ ⬝ᵥ u = B₁ i'.succ ⬝ᵥ v := by
            simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, u, v] using hi0
          rw [hB₁_succ i'] at h1
          simp only [dotProduct, w] at h1 ⊢
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          linarith
        dsimp only
        rw [horth, mul_zero, zero_div, zero_mul]
        split_ifs <;> ring

/-! #### 4.2 Exact Centered Multivariate Gaussian `centeredGaussian` & Covariance Uniqueness -/

/-- Exact centered multivariate Gaussian `N(0, C)` on `Fin n → ℝ`, constructed from an elementary
Cholesky square root `A * Aᵀ = C` and proved choice-independent via `stdNormalPi_orthogonal`. -/
noncomputable def centeredGaussian {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : IsRealPosSemidef C) : SubProbMeasure (Fin n → ℝ) :=
  let A := Classical.choose (exists_mul_transpose_eq_of_posSemidef hC)
  (stdNormalPi n).map (fun z => A *ᵥ z) (measurable_mulVec A)

lemma centeredGaussian_univ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (hC : IsRealPosSemidef C) :
    (centeredGaussian C hC).prob Set.univ = 1 := by
  exact stdNormalPi_univ n

/-- Taking the first `N₁` coordinates of `stdNormalPi N₂` (`N₁ ≤ N₂`) gives `stdNormalPi N₁`. -/
lemma stdNormalPi_take {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    SubProbEq ((stdNormalPi N₂).map (fun (z : Fin N₂ → ℝ) (i : Fin N₁) => z ⟨i.val, by omega⟩)
      (measurable_pi_iff.mpr fun i => measurable_pi_apply (⟨i.val, by omega⟩ : Fin N₂)))
      (stdNormalPi N₁) := by
  refine SubProbMeasure.ext_of_pi_fin fun s hs => ?_
  change (stdNormalPi N₂).prob ((fun z (i : Fin N₁) => z ⟨i.val, by omega⟩) ⁻¹' {v | ∀ i, v i ∈ s i}) =
    (stdNormalPi N₁).prob {v | ∀ i, v i ∈ s i}
  let t : Fin N₂ → Set ℝ := fun k => if h : k.val < N₁ then s ⟨k.val, h⟩ else Set.univ
  have ht_m : ∀ k, MeasurableSet (t k) := fun k => by
    unfold t; split_ifs with h
    · exact hs ⟨k.val, h⟩
    · exact MeasurableSet.univ
  have hpre : (fun z : Fin N₂ → ℝ => fun i : Fin N₁ => z ⟨i.val, by omega⟩) ⁻¹' {v | ∀ i, v i ∈ s i} =
      {z | ∀ k, z k ∈ t k} := by
    ext z; simp only [Set.mem_preimage, Set.mem_setOf_eq, t]
    constructor
    · intro h k; split_ifs with hk
      · exact h ⟨k.val, hk⟩
      · trivial
    · intro h i
      have hi := h ⟨i.val, by omega⟩
      simpa [i.isLt] using hi
  rw [hpre, stdNormalPi, stdNormalPi, iidSubProb_box stdNormal ht_m, iidSubProb_box stdNormal hs]
  -- Product over Fin N₂ splits into Fin N₁ and factors of stdNormal.prob Set.univ = 1!
  let S₁ : Finset (Fin N₂) := Finset.univ.filter (fun k : Fin N₂ => k.val < N₁)
  have hprod_sub : ∏ k : Fin N₂, stdNormal.prob (t k) = ∏ k ∈ S₁, stdNormal.prob (t k) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ S₁) fun k _ hk => ?_
    have hnot : ¬ k.val < N₁ := by simpa [S₁] using hk
    simp [t, hnot, stdNormal_univ]
  rw [hprod_sub]
  refine Finset.prod_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro i _
    exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩
  · intro k hk
    have hlt : k.val < N₁ := (Finset.mem_filter.mp hk).2
    simp [t, hlt]

/-- Covariance uniqueness of `centeredGaussian`: for ANY `N ≥ n` and ANY `B : Matrix (Fin n) (Fin N) ℝ`
with `B * Bᵀ = C`, the pushforward `(stdNormalPi N).map (B *ᵥ ·)` equals `centeredGaussian C hC`! -/
theorem centeredGaussian_eq_of_mul_transpose_eq {n N : ℕ} (hN : n ≤ N)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsRealPosSemidef C)
    (B : Matrix (Fin n) (Fin N) ℝ) (hB : B * Bᵀ = C) :
    SubProbEq ((stdNormalPi N).map (fun z => B *ᵥ z) (measurable_mulVec B))
      (centeredGaussian C hC) := by
  let A := Classical.choose (exists_mul_transpose_eq_of_posSemidef hC)
  have hA : A * Aᵀ = C := Classical.choose_spec (exists_mul_transpose_eq_of_posSemidef hC)
  -- Zero-pad A : n × n to Apad : n × N
  let Apad : Matrix (Fin n) (Fin N) ℝ :=
    fun i k => if h : k.val < n then A i ⟨k.val, h⟩ else 0
  have hApad_gram : Apad * Apadᵀ = B * Bᵀ := by
    rw [hB, ← hA]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    let S₁ : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => k.val < n)
    have hsum_sub : ∑ k : Fin N, Apad i k * Apad j k = ∑ k ∈ S₁, Apad i k * Apad j k := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S₁) fun k _ hk => ?_
      have hnot : ¬ k.val < n := by simpa [S₁] using hk
      simp [Apad, hnot]
    rw [hsum_sub]
    refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro k _; exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩
    · intro k hk
      have hlt : k.val < n := (Finset.mem_filter.mp hk).2
      simp [Apad, hlt]
  obtain ⟨Q, hQ_tr, _, hQ_eq⟩ := exists_orthogonal_mul_eq Apad B hApad_gram
  -- Step 1: (stdNormalPi N).map (B *ᵥ ·) = (stdNormalPi N).map (Apad *ᵥ ·) via Q ∈ O(N)
  have hstep1 : SubProbEq ((stdNormalPi N).map (fun z => B *ᵥ z) (measurable_mulVec B))
      ((stdNormalPi N).map (fun z => Apad *ᵥ z) (measurable_mulVec Apad)) := by
    have hQ_inv := stdNormalPi_orthogonal Q hQ_tr
    have h1 := hQ_inv.symm.map (measurable_mulVec B)
    have h2 : SubProbEq (((stdNormalPi N).map (fun z => Q *ᵥ z) (measurable_mulVec Q)).map
        (fun z => B *ᵥ z) (measurable_mulVec B))
        ((stdNormalPi N).map (fun z => Apad *ᵥ z) (measurable_mulVec Apad)) := by
      refine (map_comp _ _ _).trans (map_congr _ _ _ fun z => ?_)
      simp only [Function.comp_apply, Matrix.mulVec_mulVec, ← hQ_eq]
    exact h1.trans h2
  -- Step 2: (stdNormalPi N).map (Apad *ᵥ ·) = (stdNormalPi n).map (A *ᵥ ·) via stdNormalPi_take
  have hstep2 : SubProbEq ((stdNormalPi N).map (fun z => Apad *ᵥ z) (measurable_mulVec Apad))
      (centeredGaussian C hC) := by
    let take_n : (Fin N → ℝ) → (Fin n → ℝ) := fun z i => z ⟨i.val, by omega⟩
    have htake_m : Measurable take_n := measurable_pi_iff.mpr fun i => measurable_pi_apply (⟨i.val, by omega⟩ : Fin N)
    have hApad_eq : ∀ z : Fin N → ℝ, Apad *ᵥ z = ((fun w => A *ᵥ w) ∘ take_n) z := fun z => by
      ext i
      simp only [Function.comp_apply, Matrix.mulVec, dotProduct, take_n]
      let S₁ : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => k.val < n)
      have hsum_sub : ∑ k : Fin N, Apad i k * z k = ∑ k ∈ S₁, Apad i k * z k := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S₁) fun k _ hk => ?_
        have hnot : ¬ k.val < n := by simpa [S₁] using hk
        simp [Apad, hnot]
      rw [hsum_sub]
      refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro k _; exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩
      · intro k hk
        have hlt : k.val < n := (Finset.mem_filter.mp hk).2
        simp [Apad, hlt]
    have h1 := map_congr (stdNormalPi N) (measurable_mulVec Apad) ((measurable_mulVec A).comp htake_m) hApad_eq
    have h2 := (map_comp (stdNormalPi N) htake_m (measurable_mulVec A)).symm
    have h3 := (stdNormalPi_take hN).map (measurable_mulVec A)
    exact h1.trans (h2.trans h3)
  exact hstep1.trans hstep2

/-- Exact 1D coordinate marginal of `centeredGaussian C hC`: coordinate `i` has law
`stdNormal.map (√(C i i) * ·)`. -/
lemma centeredGaussian_coord_marginal {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsRealPosSemidef C) (i : Fin n) :
    SubProbEq ((centeredGaussian C hC).map (fun v => v i) (measurable_pi_apply i))
      (stdNormal.map (fun z => Real.sqrt (C i i) * z)
        (measurable_const_mul_real _ measurable_id)) := by
  have hCii : 0 ≤ C i i := by
    have h := hC.2 (Pi.single i 1)
    simpa [dotProduct, Matrix.mulVec_single, Pi.single_apply] using h
  let A := Classical.choose (exists_mul_transpose_eq_of_posSemidef hC)
  have hA : A * Aᵀ = C := Classical.choose_spec (exists_mul_transpose_eq_of_posSemidef hC)
  let rowA : Matrix (Fin 1) (Fin n) ℝ := fun _ j => A i j
  let C₁ : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => C i i
  have hC₁ : IsRealPosSemidef C₁ := by
    constructor
    · ext a b; rfl
    · intro w
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, C₁]
      have : w 0 * (C i i * w 0) = C i i * (w 0) ^ 2 := by ring
      rw [this]; exact mul_nonneg hCii (sq_nonneg _)
  have hrow_gram : rowA * rowAᵀ = C₁ := by
    ext a b
    have h := congrFun (congrFun hA i) i
    simpa [Matrix.mul_apply, Matrix.transpose_apply, rowA, C₁] using h
  have h1n : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun hn => by subst hn; exact i.elim0)
  have heq1 := centeredGaussian_eq_of_mul_transpose_eq h1n hC₁ rowA hrow_gram
  let scM : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => Real.sqrt (C i i)
  have hsc_gram : scM * scMᵀ = C₁ := by
    ext a b
    simp [Matrix.mul_apply, Matrix.transpose_apply, scM, C₁, ← sq, Real.sq_sqrt hCii]
  have heq2 := centeredGaussian_eq_of_mul_transpose_eq le_rfl hC₁ scM hsc_gram
  have heq12 := heq1.trans heq2.symm
  -- Push both sides forward by evaluation at 0 : Fin 1!
  have heval := heq12.map (measurable_pi_apply (0 : Fin 1))
  have hL : SubProbEq ((centeredGaussian C hC).map (fun v => v i) (measurable_pi_apply i))
      (((stdNormalPi n).map (fun z => rowA *ᵥ z) (measurable_mulVec rowA)).map
        (fun w => w 0) (measurable_pi_apply 0)) := by
    change SubProbEq (((stdNormalPi n).map (fun z => A *ᵥ z) (measurable_mulVec A)).map
        (fun v => v i) (measurable_pi_apply i)) _
    refine (map_comp (stdNormalPi n) (measurable_mulVec A) (measurable_pi_apply i)).trans ?_
    refine (map_congr (stdNormalPi n) ((measurable_pi_apply i).comp (measurable_mulVec A))
        ((measurable_pi_apply 0).comp (measurable_mulVec rowA)) fun z => ?_).trans
      (map_comp (stdNormalPi n) (measurable_mulVec rowA) (measurable_pi_apply 0)).symm
    simp [Function.comp_apply, Matrix.mulVec, dotProduct, rowA]
  have hR : SubProbEq (((stdNormalPi 1).map (fun z => scM *ᵥ z) (measurable_mulVec scM)).map
        (fun w => w 0) (measurable_pi_apply 0))
      (stdNormal.map (fun z => Real.sqrt (C i i) * z)
        (measurable_const_mul_real _ measurable_id)) := by
    refine (map_comp _ _ _).trans ?_
    have hstep : ∀ z : Fin 1 → ℝ, ((fun w : Fin 1 → ℝ => w 0) ∘ (fun z => scM *ᵥ z)) z =
        ((fun x => Real.sqrt (C i i) * x) ∘ (fun z : Fin 1 → ℝ => z 0)) z := fun z => by
      simp [Function.comp_apply, Matrix.mulVec, dotProduct, scM]
    refine (map_congr (stdNormalPi 1) ((measurable_pi_apply 0).comp (measurable_mulVec scM))
      ((measurable_const_mul_real _ measurable_id).comp (measurable_pi_apply 0)) hstep).trans ?_
    refine (map_comp (stdNormalPi 1) (measurable_pi_apply 0) (measurable_const_mul_real _ measurable_id)).symm.trans ?_
    have htake1 : SubProbEq ((stdNormalPi 1).map (fun z : Fin 1 → ℝ => z 0) (measurable_pi_apply 0)) stdNormal := by
      refine SubProbMeasure.ext_of_Iic ?_ fun c => ?_
      · exact (stdNormalPi_univ 1).trans stdNormal_univ.symm
      · change (stdNormalPi 1).prob {z : Fin 1 → ℝ | z 0 ∈ Set.Iic c} = stdNormal.prob (Set.Iic c)
        have hbox : {z : Fin 1 → ℝ | z 0 ∈ Set.Iic c} = {z : Fin 1 → ℝ | ∀ k : Fin 1, z k ∈ Set.Iic c} := by
          ext z; simp [Fin.forall_fin_one]
        rw [hbox, stdNormalPi, iidSubProb_box stdNormal (fun _ => measurableSet_Iic_real c)]
        simp
    exact htake1.map (measurable_const_mul_real _ measurable_id)
  exact hL.trans (heval.trans hR)

lemma centeredGaussian_coord_prob_Iic {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsRealPosSemidef C) (i : Fin n) (c : ℝ) :
    (centeredGaussian C hC).prob {v | v i ≤ c} =
      (stdNormal.map (fun z => Real.sqrt (C i i) * z)
        (measurable_const_mul_real _ measurable_id)).prob (Set.Iic c) :=
  centeredGaussian_coord_marginal hC i (Set.Iic c) (measurableSet_Iic_real c)

lemma centeredGaussian_coord_prob_Ioc_le {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsRealPosSemidef C) (i : Fin n) {a b : ℝ} (_hab : a ≤ b) :
    (centeredGaussian C hC).prob {v | a < v i ∧ v i ≤ b} =
      (stdNormal.map (fun z => Real.sqrt (C i i) * z)
        (measurable_const_mul_real _ measurable_id)).prob (Set.Ioc a b) :=
  centeredGaussian_coord_marginal hC i (Set.Ioc a b) (measurableSet_Ioc_real a b)

/-- Standard isotropic variogram matrix `Γ₀` (`Γ₀ a b = 2` for `a ≠ b`, `0` on diagonal). -/
def isoVariogram (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  fun a b => if a = b then 0 else 2

lemma isoVariogram_strict (d : ℕ) : IsStrictVariogramMatrix (isoVariogram d) := by
  refine ⟨?_, ?_, ?_⟩
  · ext a b; simp [isoVariogram, eq_comm]
  · intro a; simp [isoVariogram]
  · intro v hv hne
    have hcalc : dotProduct v (isoVariogram d *ᵥ v) = -2 * ∑ a : Fin d, (v a) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, isoVariogram]
      have hrow : ∀ a : Fin d, ∑ b : Fin d, (if a = b then (0 : ℝ) else 2) * v b = -2 * v a := fun a => by
        have h1 : ∀ b : Fin d, (if a = b then (0 : ℝ) else 2) * v b =
            2 * v b - if b = a then 2 * v a else 0 := fun b => by
          by_cases h : b = a
          · subst h; simp
          · have h' : a ≠ b := Ne.symm h; simp [h, h']
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
        simp [hv]
      simp_rw [hrow]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hcalc]
    have hex : ∃ a : Fin d, v a ≠ 0 := by
      by_contra hall; push_neg at hall; exact hne (funext hall)
    obtain ⟨a₀, ha₀⟩ := hex
    have hsum_pos : 0 < ∑ a : Fin d, (v a) ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero ha₀)
        (Finset.single_le_sum (f := fun a : Fin d => (v a) ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ a₀))
    linarith

/-- Exact realization of the isotropic Hüsler–Reiss covariance `hrCovMatrix (isoVariogram d) m`:
the law of `i ↦ Z (deleteIdx m i) - Z m` under `stdNormalPi d` equals
`centeredGaussian (hrCovMatrix (isoVariogram d) m)`. -/
lemma isoVariogram_hrCov_realization {d : ℕ} (m : Fin d) :
    SubProbEq ((stdNormalPi d).map (fun z (i : Fin (d - 1)) => z (deleteIdx m i) - z m)
      (measurable_pi_iff.mpr fun i => measurable_sub_real (measurable_pi_apply (deleteIdx m i)) (measurable_pi_apply m)))
      (centeredGaussian (hrCovMatrix (isoVariogram d) m)
        (hrCovMatrix_posSemidef (isoVariogram_strict d).toVariogram m)) := by
  let B : Matrix (Fin (d - 1)) (Fin d) ℝ :=
    fun i k => (if k = deleteIdx m i then 1 else 0) - (if k = m then 1 else 0)
  have hB_mv : ∀ z : Fin d → ℝ, B *ᵥ z = fun i => z (deleteIdx m i) - z m := fun z => by
    ext i
    simp only [Matrix.mulVec, dotProduct, B]
    simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
    simp
  have hB_gram : B * Bᵀ = hrCovMatrix (isoVariogram d) m := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, B, hrCovMatrix, isoVariogram]
    have hterm : ∀ k : Fin d,
        ((if k = deleteIdx m i then (1 : ℝ) else 0) - (if k = m then 1 else 0)) *
        ((if k = deleteIdx m j then 1 else 0) - (if k = m then 1 else 0)) =
        (if k = deleteIdx m i then (if k = deleteIdx m j then (1 : ℝ) else 0) else 0) -
        (if k = deleteIdx m i then (if k = m then 1 else 0) else 0) -
        (if k = m then (if k = deleteIdx m j then 1 else 0) else 0) +
        (if k = m then 1 else 0) := fun k => by
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, deleteIdx_ne m i, (deleteIdx_ne m j).symm]
    by_cases hij : i = j
    · subst hij; simp [deleteIdx_ne m i]; norm_num
    · have hne : deleteIdx m i ≠ deleteIdx m j := fun h => hij (deleteIdx_injective m h)
      simp [hne, deleteIdx_ne m j]
  have hdm : d - 1 ≤ d := Nat.sub_le d 1
  exact (map_congr (stdNormalPi d) _ (measurable_mulVec B) (fun z => (hB_mv z).symm)).trans
    (centeredGaussian_eq_of_mul_transpose_eq hdm _ B hB_gram)

/-! #### 4.3 Authoritative Hüsler–Reiss Exponent, CDF, Margins & Domain-of-Attraction Definitions -/

/-- Centered multivariate Gaussian CDF `Φ_n(u; C) = P(W ≤ u)` for `W ~ N(0, C)`. -/
noncomputable def gaussianCDF {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : IsRealPosSemidef C) (u : Fin n → ℝ) : ℝ :=
  (centeredGaussian C hC).prob {v : Fin n → ℝ | ∀ i : Fin n, v i ≤ u i}

/-- Exact `d`-variate Hüsler–Reiss exponent function `V_Γ(z)` for `z ∈ (0, ∞)^d`. -/
noncomputable def huslerReissExponent {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ)
    (hΓ : IsVariogramMatrix Γ) (z : Fin d → ℝ) : ℝ :=
  ∑ m : Fin d, (1 / z m) *
    gaussianCDF (hrCovMatrix Γ m) (hrCovMatrix_posSemidef hΓ m)
      (fun i => rlog (z (deleteIdx m i) / z m) + Γ (deleteIdx m i) m / 2)

/-- Exact `d`-variate Hüsler–Reiss max-stable CDF `G_Γ(z) = exp(-V_Γ(z))` on `(0, ∞)^d`
and `0` outside `(0, ∞)^d`. -/
noncomputable def huslerReissCDF {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ)
    (hΓ : IsVariogramMatrix Γ) (z : Fin d → ℝ) : ℝ :=
  by classical exact if ∀ m : Fin d, 0 < z m then rexp (-(huslerReissExponent Γ hΓ z)) else 0

/-- Univariate marginal CDF `F_j(t) = P(X_j ≤ t)`. -/
noncomputable def marginalCDF {d : ℕ} (P : SubProbMeasure (Fin d → ℝ)) (j : Fin d) (t : ℝ) : ℝ :=
  P.prob {x : Fin d → ℝ | x j ≤ t}

/-- A probability measure on `ℝ^d` with continuous univariate marginal CDFs `F_1, ..., F_d`. -/
def HasContinuousMargins {d : ℕ} (P : SubProbMeasure (Fin d → ℝ)) : Prop :=
  P.prob Set.univ = 1 ∧ ∀ j : Fin d, Continuous (marginalCDF P j)

/-- Marginal Pareto standardization `U_j = 1 / (1 - F_j(X_j))` (with Lean convention `1 / 0 = 0`
on the probability-0 upper endpoint `{F_j = 1}`). -/
noncomputable def standardizedVec {d : ℕ} (P : SubProbMeasure (Fin d → ℝ)) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun j => 1 / (1 - marginalCDF P j (x j))

lemma measurable_inv_real {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ} (hf : Measurable f) :
    Measurable (fun ω => 1 / f ω) := by
  rw [measurable_real_iff]
  intro c
  -- {ω | c < 1 / f ω} splits cleanly by sign of c!
  by_cases hc : 0 < c
  · have heq : {ω | c < 1 / f ω} = {ω | 0 < f ω} ∩ {ω | f ω < 1 / c} := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
      constructor
      · intro h
        have hpos : 0 < f ω := by
          by_contra hle; push_neg at hle
          rcases lt_or_eq_of_le hle with hneg | h0
          · have : 1 / f ω < 0 := div_neg_of_pos_of_neg one_pos hneg; linarith
          · rw [h0, div_zero] at h; linarith
        refine ⟨hpos, ?_⟩
        rw [lt_div_iff₀ hc, mul_comm]
        exact (lt_div_iff₀ hpos).mp h
      · rintro ⟨hpos, hlt⟩
        rw [lt_div_iff₀ hpos, mul_comm]
        exact (lt_div_iff₀ hc).mp hlt
    rw [heq]
    exact (measurable_real_iff.mp hf 0).inter (hf (measurableSet_Iio_real (1 / c)))
  · push_neg at hc
    by_cases hc0 : c = 0
    · subst hc0
      have heq : {ω | (0 : ℝ) < 1 / f ω} = {ω | 0 < f ω} := by
        ext ω; simp only [Set.mem_setOf_eq, one_div, inv_pos]
      rw [heq]; exact measurable_real_iff.mp hf 0
    · have hc_neg : c < 0 := lt_of_le_of_ne hc hc0
      have heq : {ω | c < 1 / f ω} = {ω | 0 ≤ f ω} ∪ {ω | f ω < 1 / c} := by
        ext ω; simp only [Set.mem_setOf_eq, Set.mem_union]
        constructor
        · intro h
          by_cases hf0 : 0 ≤ f ω
          · exact Or.inl hf0
          · right
            have hf_neg : f ω < 0 := lt_of_not_ge hf0
            -- c < 1 / f ω with c < 0 and f ω < 0 ⇔ f ω < 1 / c
            have hmul : 1 < c * f ω := by
              have h1 := mul_lt_mul_of_neg_right h hf_neg
              rwa [div_mul_cancel₀ _ hf_neg.ne] at h1
            rw [lt_div_iff_of_neg hc_neg, mul_comm]
            exact hmul
        · rintro (hf0 | hlt)
          · rcases lt_or_eq_of_le hf0 with hpos | h0
            · exact lt_trans hc_neg (div_pos one_pos hpos)
            · rw [← h0, div_zero]; exact hc_neg
          · have h1c_neg : 1 / c < 0 := div_neg_of_pos_of_neg one_pos hc_neg
            have hf_neg : f ω < 0 := lt_trans hlt h1c_neg
            have hmul : 1 < f ω * c := (lt_div_iff_of_neg hc_neg).mp hlt
            rw [lt_div_iff_of_neg hf_neg]; linarith
      rw [heq]
      exact (hf (measurableSet_Ici_real 0)).union (hf (measurableSet_Iio_real (1 / c)))

lemma measurable_standardizedVec {d : ℕ} {P : SubProbMeasure (Fin d → ℝ)}
    (hP : HasContinuousMargins P) : Measurable (standardizedVec P) := by
  rw [measurable_pi_iff]
  intro j
  unfold standardizedVec
  exact measurable_inv_real
    (measurable_sub_real measurable_const
      ((measurable_of_continuous_real (hP.2 j)).comp (measurable_pi_apply j)))

/-- Exact affine max-domain of attraction `P ∈ D(G)`: there exist normalizing sequences
`a n j > 0`, `b n j ∈ ℝ` such that for every continuity point `x ∈ ℝ^d` of `G`,
`Pr(max_{1 ≤ i ≤ n} (X_{i,j} - b_{n,j}) / a_{n,j} ≤ x_j, ∀ j) → G(x)`. -/
def InAffineMDA {d : ℕ} (P : SubProbMeasure (Fin d → ℝ)) (G : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ (a b : ℕ → Fin d → ℝ), (∀ n j, 0 < a n j) ∧
    ∀ x : Fin d → ℝ, ContinuousAt G x →
      Tendsto (fun n : ℕ =>
        (iidSubProb P n).prob {X : Fin n → Fin d → ℝ | ∀ i j, (X i j - b n j) / a n j ≤ x j})
        atTop (𝓝 (G x))

/-- Marginally standardized (copula-level) max-domain of attraction `P ∈ D_std(G)`:
`P` has continuous univariate margins and the standardized vector `U = standardizedVec P X`
lies in `InAffineMDA` of `G`. -/
def InStandardizedMDA {d : ℕ} (P : SubProbMeasure (Fin d → ℝ)) (G : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ hP : HasContinuousMargins P,
    InAffineMDA (P.map (standardizedVec P) (measurable_standardizedVec hP)) G

/-- Weak (full) Hüsler–Reiss affine domain of attraction `D_HR = ⋃_{Γ weakly CND} D(G_Γ)`. -/
def InHuslerReissDomain {d : ℕ} (P : SubProbMeasure (Fin d → ℝ)) : Prop :=
  ∃ (Γ : Matrix (Fin d) (Fin d) ℝ) (hΓ : IsVariogramMatrix Γ),
    InAffineMDA P (huslerReissCDF Γ hΓ)

/-- Weak (full) Hüsler–Reiss marginally standardized domain of attraction
`D_HR^std = ⋃_{Γ weakly CND} D_std(G_Γ)`. -/
def InHuslerReissDomainStd {d : ℕ} (P : SubProbMeasure (Fin d → ℝ)) : Prop :=
  ∃ (Γ : Matrix (Fin d) (Fin d) ℝ) (hΓ : IsVariogramMatrix Γ),
    InStandardizedMDA P (huslerReissCDF Γ hΓ)

/-- Strict Hüsler–Reiss domain of attraction (strictly CND variogram `Γ`, continuous margins,
and convergence in BOTH affine MDA `InAffineMDA` and marginally standardized MDA `InStandardizedMDA`). -/
def InStrictHuslerReissDomain {d : ℕ} (P : SubProbMeasure (Fin d → ℝ)) : Prop :=
  HasContinuousMargins P ∧
  ∃ (Γ : Matrix (Fin d) (Fin d) ℝ) (hΓ : IsStrictVariogramMatrix Γ),
    InAffineMDA P (huslerReissCDF Γ hΓ.toVariogram) ∧
    InStandardizedMDA P (huslerReissCDF Γ hΓ.toVariogram)

/-- Identity rewriting the `n`-sample maximum probability as the `n`-th power of the single-sample CDF. -/
lemma iidSubProb_max_prob_eq_pow {d : ℕ} (P : SubProbMeasure (Fin d → ℝ)) (n : ℕ)
    (a b x : Fin d → ℝ) (ha : ∀ j, 0 < a j) :
    (iidSubProb P n).prob {X : Fin n → Fin d → ℝ | ∀ i j, (X i j - b j) / a j ≤ x j} =
      (P.prob {v : Fin d → ℝ | ∀ j, v j ≤ a j * x j + b j}) ^ n := by
  let A : Set (Fin d → ℝ) := {v | ∀ j, v j ≤ a j * x j + b j}
  have hA_meas : MeasurableSet A := by
    have : A = ⋂ j : Fin d, (fun v : Fin d → ℝ => v j) ⁻¹' Set.Iic (a j * x j + b j) := by
      ext v; simp [A]
    rw [this]; exact MeasurableSet.iInter fun j => (measurable_pi_apply j) (measurableSet_Iic_real _)
  have hset : {X : Fin n → Fin d → ℝ | ∀ i j, (X i j - b j) / a j ≤ x j} =
      {X : Fin n → Fin d → ℝ | ∀ i, X i ∈ A} := by
    ext X; simp only [Set.mem_setOf_eq, A]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    rw [div_le_iff₀ (ha j)]
    constructor <;> intro h <;> linarith
  rw [hset, iidSubProb_pi_const P n hA_meas]

/-! #### 4.4 Continuity Points, Marginal Limits, Bivariate Symmetry & Pareto Affine-to-Tail Theorem -/

/-- Continuity of `gaussianCDF C hC` at any point `u : Fin n → ℝ` where every degenerate
coordinate (`C i i = 0`) satisfies `u i ≠ 0`. -/
lemma continuousAt_gaussianCDF {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsRealPosSemidef C) {u : Fin n → ℝ}
    (hnd : ∀ i : Fin n, C i i = 0 → u i ≠ 0) :
    ContinuousAt (gaussianCDF C hC) u := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  -- For each coordinate i, find δ_i > 0 so that |t - u i| < δ_i implies
  -- P(v i between t and u i) < ε / (n + 1)!
  have hcoord : ∀ i : Fin n, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t - u i| < δ →
      (centeredGaussian C hC).prob {v | min t (u i) < v i ∧ v i ≤ max t (u i)} < ε / ((n : ℝ) + 1) := by
    intro i
    have hCii : 0 ≤ C i i := by
      have h := hC.2 (Pi.single i 1)
      simpa [dotProduct, Matrix.mulVec_single, Pi.single_apply] using h
    by_cases h0 : C i i = 0
    · have hu_ne : u i ≠ 0 := hnd i h0
      refine ⟨|u i| / 2, by positivity [abs_pos.mpr hu_ne], fun t ht => ?_⟩
      have hprob0 : (centeredGaussian C hC).prob {v | min t (u i) < v i ∧ v i ≤ max t (u i)} = 0 := by
        rw [centeredGaussian_coord_prob_Ioc_le hC i (min_le_max)]
        change stdNormal.prob ((fun z => Real.sqrt (C i i) * z) ⁻¹' Set.Ioc (min t (u i)) (max t (u i))) = 0
        have hemp : (fun z => Real.sqrt (C i i) * z) ⁻¹' Set.Ioc (min t (u i)) (max t (u i)) = ∅ := by
          ext z; simp only [Set.mem_preimage, Set.mem_Ioc, h0, Real.sqrt_zero, zero_mul,
            Set.mem_empty_iff_false, iff_false, not_and, not_le]
          intro hlt
          rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
          · have habs : |u i| = -u i := abs_of_neg hu_neg
            rw [habs, abs_lt] at ht
            have hmax : max t (u i) < 0 := max_lt (by linarith) hu_neg
            linarith
          · have habs : |u i| = u i := abs_of_pos hu_pos
            rw [habs, abs_lt] at ht
            have hmin : 0 < min t (u i) := lt_min (by linarith) hu_pos
            linarith
        rw [hemp, stdNormal.prob_empty]
      rw [hprob0]; positivity
    · have hpos : 0 < C i i := lt_of_le_of_ne hCii (Ne.symm h0)
      let σ := Real.sqrt (C i i)
      have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hpos
      obtain ⟨δ', hδ', hcont⟩ := Metric.continuous_iff.mp normalCDF_continuous (u i / σ) (ε / ((n : ℝ) + 1)) (by positivity)
      refine ⟨δ' * σ, mul_pos hδ' hσ_pos, fun t ht => ?_⟩
      rw [centeredGaussian_coord_prob_Ioc_le hC i min_le_max]
      change stdNormal.prob ((fun z => σ * z) ⁻¹' Set.Ioc (min t (u i)) (max t (u i))) < ε / ((n : ℝ) + 1)
      have hpre : (fun z => σ * z) ⁻¹' Set.Ioc (min t (u i)) (max t (u i)) =
          Set.Ioc (min t (u i) / σ) (max t (u i) / σ) := by
        ext z; simp only [Set.mem_preimage, Set.mem_Ioc]
        rw [div_lt_iff₀ hσ_pos, le_div_iff₀ hσ_pos, mul_comm z σ]
      rw [hpre, stdNormal_Ioc (div_le_div_of_nonneg_right min_le_max hσ_pos.le)]
      have hdist : dist (t / σ) (u i / σ) < δ' := by
        rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hσ_pos, div_lt_iff₀ hσ_pos]
        exact ht
      have hc := hcont (t / σ) hdist
      rw [Real.dist_eq] at hc
      rcases le_total t (u i) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (normalCDF_strictMono.monotone
          (div_le_div_of_nonneg_right hle hσ_pos.le)))] at hc
        exact hc
      · rw [min_eq_right hle, max_eq_left hle]
        rw [abs_of_nonneg (sub_nonneg.mpr (normalCDF_strictMono.monotone
          (div_le_div_of_nonneg_right hle hσ_pos.le)))] at hc
        exact hc
  choose δ hδ_pos hδ_bd using hcoord
  cases n with
  | zero =>
    refine ⟨1, one_pos, fun u' _ => ?_⟩
    have heq : gaussianCDF C hC u' = gaussianCDF C hC u := by
      unfold gaussianCDF
      congr 1; ext v; simp
    rw [heq, dist_self]; exact hε
  | succ m =>
    let Δ : ℝ := Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ δ
    have hΔ_pos : 0 < Δ := (Finset.lt_inf'_iff _).mpr fun i _ => hδ_pos i
    refine ⟨Δ, hΔ_pos, fun u' hu' => ?_⟩
    have hdist_i : ∀ i : Fin (m + 1), |u' i - u i| < δ i := fun i => by
      have h1 : dist (u' i) (u i) ≤ dist u' u := dist_le_pi_dist u' u i
      have h2 : Δ ≤ δ i := Finset.inf'_le δ (Finset.mem_univ i)
      rw [Real.dist_eq] at h1
      linarith
    let A : Set (Fin (m + 1) → ℝ) := {v | ∀ i, v i ≤ u' i}
    let B : Set (Fin (m + 1) → ℝ) := {v | ∀ i, v i ≤ u i}
    let D : Fin (m + 1) → Set (Fin (m + 1) → ℝ) :=
      fun i => {v | min (u' i) (u i) < v i ∧ v i ≤ max (u' i) (u i)}
    have hA_m : MeasurableSet A := by
      have : A = ⋂ i, (fun v : Fin (m + 1) → ℝ => v i) ⁻¹' Set.Iic (u' i) := by ext v; simp [A]
      rw [this]; exact MeasurableSet.iInter fun i => (measurable_pi_apply i) (measurableSet_Iic_real _)
    have hB_m : MeasurableSet B := by
      have : B = ⋂ i, (fun v : Fin (m + 1) → ℝ => v i) ⁻¹' Set.Iic (u i) := by ext v; simp [B]
      rw [this]; exact MeasurableSet.iInter fun i => (measurable_pi_apply i) (measurableSet_Iic_real _)
    have hD_m : ∀ i, MeasurableSet (D i) := fun i =>
      show MeasurableSet ((fun v : Fin (m + 1) → ℝ => v i) ⁻¹' Set.Ioc (min (u' i) (u i)) (max (u' i) (u i))) from
        (measurable_pi_apply i) (measurableSet_Ioc_real _ _)
    have hAB_sub : A \ B ⊆ ⋃ i ∈ Finset.univ, D i := by
      rintro v ⟨hvA, hvB⟩
      simp only [B, Set.mem_setOf_eq, not_forall, not_le] at hvB
      obtain ⟨i, hi⟩ := hvB
      refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, ?_, ?_⟩
      · exact lt_of_le_of_lt (min_le_right _ _) hi
      · exact le_trans (hvA i) (le_max_left _ _)
    have hBA_sub : B \ A ⊆ ⋃ i ∈ Finset.univ, D i := by
      rintro v ⟨hvB, hvA⟩
      simp only [A, Set.mem_setOf_eq, not_forall, not_le] at hvA
      obtain ⟨i, hi⟩ := hvA
      refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, ?_, ?_⟩
      · exact lt_of_le_of_lt (min_le_left _ _) hi
      · exact le_trans (hvB i) (le_max_right _ _)
    have hU_m : MeasurableSet (⋃ i ∈ (Finset.univ : Finset (Fin (m + 1))), D i) :=
      MeasurableSet.biUnion Finset.univ.countable_toSet fun i _ => hD_m i
    have hAB_le : (centeredGaussian C hC).prob A - (centeredGaussian C hC).prob B ≤
        ∑ i : Fin (m + 1), (centeredGaussian C hC).prob (D i) := by
      have h1 : (centeredGaussian C hC).prob A ≤
          (centeredGaussian C hC).prob B + (centeredGaussian C hC).prob (A \ B) := by
        have hsub : A ⊆ B ∪ (A \ B) := fun v hv => by
          by_cases h : v ∈ B; exact Or.inl h; exact Or.inr ⟨hv, h⟩
        exact le_trans ((centeredGaussian C hC).prob_mono hA_m (hB_m.union (hA_m.diff hB_m)) hsub)
          ((centeredGaussian C hC).prob_union_le hB_m (hA_m.diff hB_m))
      have h2 := le_trans ((centeredGaussian C hC).prob_mono (hA_m.diff hB_m) hU_m hAB_sub)
        ((centeredGaussian C hC).prob_finset_biUnion_le Finset.univ fun i _ => hD_m i)
      linarith
    have hBA_le : (centeredGaussian C hC).prob B - (centeredGaussian C hC).prob A ≤
        ∑ i : Fin (m + 1), (centeredGaussian C hC).prob (D i) := by
      have h1 : (centeredGaussian C hC).prob B ≤
          (centeredGaussian C hC).prob A + (centeredGaussian C hC).prob (B \ A) := by
        have hsub : B ⊆ A ∪ (B \ A) := fun v hv => by
          by_cases h : v ∈ A; exact Or.inl h; exact Or.inr ⟨hv, h⟩
        exact le_trans ((centeredGaussian C hC).prob_mono hB_m (hA_m.union (hB_m.diff hA_m)) hsub)
          ((centeredGaussian C hC).prob_union_le hA_m (hB_m.diff hA_m))
      have h2 := le_trans ((centeredGaussian C hC).prob_mono (hB_m.diff hA_m) hU_m hBA_sub)
        ((centeredGaussian C hC).prob_finset_biUnion_le Finset.univ fun i _ => hD_m i)
      linarith
    have hsum_lt : ∑ i : Fin (m + 1), (centeredGaussian C hC).prob (D i) < ε := by
      calc ∑ i : Fin (m + 1), (centeredGaussian C hC).prob (D i)
          ≤ ∑ _i : Fin (m + 1), (ε / (((m + 1 : ℕ) : ℝ) + 1)) :=
            Finset.sum_le_sum fun i _ => (hδ_bd i (u' i) (hdist_i i)).le
        _ = ((m + 1 : ℕ) : ℝ) * (ε / (((m + 1 : ℕ) : ℝ) + 1)) := by simp
        _ < ε := by
            have hd_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
            rw [mul_div_assoc', div_lt_iff₀ hd_pos]
            have : ((m + 1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by linarith
            exact mul_lt_mul_of_pos_right this hε |> fun h => by linarith
    rw [Real.dist_eq, abs_lt]
    change -(ε) < (centeredGaussian C hC).prob A - (centeredGaussian C hC).prob B ∧
      (centeredGaussian C hC).prob A - (centeredGaussian C hC).prob B < ε
    exact ⟨by linarith, by linarith⟩

/-- Every point `z ∈ (0, ∞)^d` with pairwise distinct coordinates (`Function.Injective z`) is a
continuity point of `huslerReissCDF Γ hΓ`, for EVERY weakly CND variogram matrix `Γ`! -/
lemma huslerReissCDF_continuousAt_of_injective {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ}
    (hΓ : IsVariogramMatrix Γ) {z : Fin d → ℝ}
    (hz_pos : ∀ m : Fin d, 0 < z m) (hz_inj : Function.Injective z) :
    ContinuousAt (huslerReissCDF Γ hΓ) z := by
  -- First show huslerReissExponent Γ hΓ is continuous at z!
  have hexp_cont : ContinuousAt (huslerReissExponent Γ hΓ) z := by
    unfold huslerReissExponent
    exact tendsto_finset_sum Finset.univ fun m _ => by
      have h1 : ContinuousAt (fun x : Fin d → ℝ => 1 / x m) z :=
        continuousAt_const.div (continuous_apply m).continuousAt (hz_pos m).ne'
      let arg : (Fin d → ℝ) → Fin (d - 1) → ℝ :=
        fun x i => rlog (x (deleteIdx m i) / x m) + Γ (deleteIdx m i) m / 2
      have harg_cont : ContinuousAt arg z := by
        rw [continuousAt_pi]
        intro i
        have hdiv : ContinuousAt (fun x : Fin d → ℝ => x (deleteIdx m i) / x m) z :=
          (continuous_apply (deleteIdx m i)).continuousAt.div (continuous_apply m).continuousAt (hz_pos m).ne'
        exact (ContinuousAt.comp (g := rlog) (f := fun x : Fin d → ℝ => x (deleteIdx m i) / x m)
          (rlog_continuousAt (div_pos (hz_pos (deleteIdx m i)) (hz_pos m))) hdiv).add continuousAt_const
      have hg_cont : ContinuousAt (gaussianCDF (hrCovMatrix Γ m) (hrCovMatrix_posSemidef hΓ m)) (arg z) := by
        refine continuousAt_gaussianCDF (hrCovMatrix_posSemidef hΓ m) fun i h0 => ?_
        have hdiag : hrCovMatrix Γ m i i = Γ (deleteIdx m i) m := by
          simp only [hrCovMatrix, hΓ.2.1 (deleteIdx m i)]; ring
        rw [hdiag] at h0
        simp only [arg, h0, zero_div, add_zero]
        intro hr0
        have heq1 : z (deleteIdx m i) / z m = 1 := by
          have := congrArg rexp hr0
          rwa [rexp_rlog (div_pos (hz_pos (deleteIdx m i)) (hz_pos m)), rexp_zero] at this
        have hzm : z (deleteIdx m i) = z m := (div_eq_one_iff_eq (hz_pos m).ne').mp heq1
        exact deleteIdx_ne m i (hz_inj hzm)
      exact h1.mul (hg_cont.comp harg_cont)
  -- On an open neighborhood of z, all coordinates stay > 0, so huslerReissCDF = rexp (-V_Γ)!
  have hopen : IsOpen {x : Fin d → ℝ | ∀ m : Fin d, 0 < x m} := by
    have : {x : Fin d → ℝ | ∀ m : Fin d, 0 < x m} = ⋂ m : Fin d, (fun x : Fin d → ℝ => x m) ⁻¹' Set.Ioi 0 := by
      ext x; simp
    rw [this]
    exact isOpen_iInter_of_finite fun m => isOpen_Ioi.preimage (continuous_apply m)
  have hev : ∀ᶠ x in 𝓝 z, huslerReissCDF Γ hΓ x = rexp (-(huslerReissExponent Γ hΓ x)) := by
    filter_upwards [hopen.mem_nhds hz_pos] with x hx
    classical simp [huslerReissCDF, hx]
  exact (rexp_continuous.continuousAt.comp hexp_cont.neg).congr_of_eventuallyEq hev

/-- Helper: if all coordinates `i ≠ i₀` of `u_M : Fin n → ℝ` tend to `+∞` while `u_M i₀` is fixed,
then `gaussianCDF C hC (u_M)` tends to the 1D marginal probability `P(W_{i₀} ≤ u i₀)`. -/
lemma tendsto_gaussianCDF_single_coord {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsRealPosSemidef C) (i₀ : Fin n) (c : ℝ) {u : ℝ → Fin n → ℝ}
    (hu0 : ∀ M, u M i₀ = c) (hu_top : ∀ i : Fin n, i ≠ i₀ → Tendsto (fun M => u M i) atTop atTop) :
    Tendsto (fun M => gaussianCDF C hC (u M)) atTop
      (𝓝 ((stdNormal.map (fun z => Real.sqrt (C i₀ i₀) * z)
        (measurable_const_mul_real _ measurable_id)).prob (Set.Iic c))) := by
  let P := centeredGaussian C hC
  have htarget : P.prob {v | v i₀ ≤ c} =
      (stdNormal.map (fun z => Real.sqrt (C i₀ i₀) * z)
        (measurable_const_mul_real _ measurable_id)).prob (Set.Iic c) :=
    centeredGaussian_coord_prob_Iic hC i₀ c
  rw [← htarget, Metric.tendsto_nhds]
  intro ε hε
  -- For each i ≠ i₀, P(v i > u M i) → 0 as M → ∞!
  have htail : ∀ i : Fin n, i ≠ i₀ →
      Tendsto (fun M => P.prob {v | u M i < v i}) atTop (𝓝 0) := by
    intro i hi
    have hCii : 0 ≤ C i i := by
      have h := hC.2 (Pi.single i 1)
      simpa [dotProduct, Matrix.mulVec_single, Pi.single_apply] using h
    have hprob_eq : ∀ M, P.prob {v | u M i < v i} =
        (stdNormal.map (fun z => Real.sqrt (C i i) * z)
          (measurable_const_mul_real _ measurable_id)).prob (Set.Ioi (u M i)) := fun M =>
      centeredGaussian_coord_marginal hC i (Set.Ioi (u M i)) (measurableSet_Ioi_real _)
    simp_rw [hprob_eq]
    by_cases h0 : C i i = 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_atTop.mp (hu_top i hi)) 1] with M hM
      symm
      change stdNormal.prob ((fun z => Real.sqrt (C i i) * z) ⁻¹' Set.Ioi (u M i)) = 0
      have hemp : (fun z => Real.sqrt (C i i) * z) ⁻¹' Set.Ioi (u M i) = ∅ := by
        ext z; simp only [Set.mem_preimage, Set.mem_Ioi, h0, Real.sqrt_zero, zero_mul,
          Set.mem_empty_iff_false, iff_false, not_lt]; linarith
      rw [hemp, stdNormal.prob_empty]
    · have hpos : 0 < C i i := lt_of_le_of_ne hCii (Ne.symm h0)
      let σ := Real.sqrt (C i i)
      have hσ : 0 < σ := Real.sqrt_pos.mpr hpos
      have hpre : ∀ M, (stdNormal.map (fun z => σ * z) (measurable_const_mul_real _ measurable_id)).prob (Set.Ioi (u M i)) =
          1 - normalCDF (u M i / σ) := fun M => by
        change stdNormal.prob ((fun z => σ * z) ⁻¹' Set.Ioi (u M i)) = 1 - normalCDF (u M i / σ)
        have hset : (fun z => σ * z) ⁻¹' Set.Ioi (u M i) = Set.Ioi (u M i / σ) := by
          ext z; simp only [Set.mem_preimage, Set.mem_Ioi, div_lt_iff₀ hσ, mul_comm z σ]
        rw [hset, stdNormal_Ioi]
      change Tendsto (fun M => (stdNormal.map (fun z => σ * z) (measurable_const_mul_real _ measurable_id)).prob (Set.Ioi (u M i))) atTop (𝓝 0)
      simp_rw [hpre]
      have hdiv_top : Tendsto (fun M => u M i / σ) atTop atTop :=
        (hu_top i hi).atTop_div_const hσ
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (normalCDF_tendsto_atTop.comp hdiv_top)
  have hsum_zero : Tendsto (fun M => ∑ i ∈ Finset.univ.erase i₀, P.prob {v | u M i < v i}) atTop (𝓝 0) := by
    have := tendsto_finset_sum (Finset.univ.erase i₀) fun i hi => htail i (Finset.mem_erase.mp hi).1
    simpa using this
  filter_upwards [(tendsto_order.mp hsum_zero).2 ε hε] with M hM
  have hA_m : MeasurableSet {v : Fin n → ℝ | ∀ i, v i ≤ u M i} := by
    have : {v : Fin n → ℝ | ∀ i, v i ≤ u M i} = ⋂ i, (fun v : Fin n → ℝ => v i) ⁻¹' Set.Iic (u M i) := by ext v; simp
    rw [this]; exact MeasurableSet.iInter fun i => (measurable_pi_apply i) (measurableSet_Iic_real _)
  have hB_m : MeasurableSet {v : Fin n → ℝ | v i₀ ≤ c} :=
    show MeasurableSet ((fun v : Fin n → ℝ => v i₀) ⁻¹' Set.Iic c) from
      (measurable_pi_apply i₀) (measurableSet_Iic_real c)
  have hle1 : P.prob {v | ∀ i, v i ≤ u M i} ≤ P.prob {v | v i₀ ≤ c} :=
    P.prob_mono hA_m hB_m (fun v hv => by rw [← hu0 M]; exact hv i₀)
  have hdiff_sub : {v : Fin n → ℝ | v i₀ ≤ c} \ {v | ∀ i, v i ≤ u M i} ⊆
      ⋃ i ∈ Finset.univ.erase i₀, {v | u M i < v i} := by
    rintro v ⟨hv0, hnot⟩
    simp only [Set.mem_setOf_eq, not_forall, not_le] at hnot
    obtain ⟨i, hi⟩ := hnot
    have hne : i ≠ i₀ := by rintro rfl; rw [hu0 M] at hi; exact not_lt.mpr hv0 hi
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩, hi⟩
  have hU_m : MeasurableSet (⋃ i ∈ Finset.univ.erase i₀, {v : Fin n → ℝ | u M i < v i}) :=
    MeasurableSet.biUnion (Finset.univ.erase i₀).countable_toSet fun i _ =>
      (measurable_pi_apply i) (measurableSet_Ioi_real _)
  have hle2 : P.prob {v | v i₀ ≤ c} ≤ P.prob {v | ∀ i, v i ≤ u M i} +
      ∑ i ∈ Finset.univ.erase i₀, P.prob {v | u M i < v i} := by
    have hsub : {v : Fin n → ℝ | v i₀ ≤ c} ⊆ {v | ∀ i, v i ≤ u M i} ∪
        ({v | v i₀ ≤ c} \ {v | ∀ i, v i ≤ u M i}) := fun v hv => by
      by_cases h : v ∈ {v | ∀ i, v i ≤ u M i}; exact Or.inl h; exact Or.inr ⟨hv, h⟩
    have h1 := le_trans (P.prob_mono hB_m (hA_m.union (hB_m.diff hA_m)) hsub)
      (P.prob_union_le hA_m (hB_m.diff hA_m))
    have h2 := le_trans (P.prob_mono (hB_m.diff hA_m) hU_m hdiff_sub)
      (P.prob_finset_biUnion_le (Finset.univ.erase i₀) fun i _ => (measurable_pi_apply i) (measurableSet_Ioi_real _))
    linarith
  rw [Real.dist_eq, abs_sub_comm]
  change |P.prob {v | v i₀ ≤ c} - P.prob {v | ∀ i, v i ≤ u M i}| < ε
  rw [abs_of_nonneg (sub_nonneg.mpr hle1)]
  linarith

/-- Helper: if ALL coordinates of `u_M : Fin n → ℝ` tend to `+∞`, then `gaussianCDF C hC (u_M) → 1`. -/
lemma tendsto_gaussianCDF_all_top {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsRealPosSemidef C) {u : ℝ → Fin n → ℝ}
    (hu_top : ∀ i : Fin n, Tendsto (fun M => u M i) atTop atTop) :
    Tendsto (fun M => gaussianCDF C hC (u M)) atTop (𝓝 1) := by
  let P := centeredGaussian C hC
  have htail : ∀ i : Fin n, Tendsto (fun M => P.prob {v | u M i < v i}) atTop (𝓝 0) := by
    intro i
    have hCii : 0 ≤ C i i := by
      have h := hC.2 (Pi.single i 1)
      simpa [dotProduct, Matrix.mulVec_single, Pi.single_apply] using h
    have hprob_eq : ∀ M, P.prob {v | u M i < v i} =
        (stdNormal.map (fun z => Real.sqrt (C i i) * z)
          (measurable_const_mul_real _ measurable_id)).prob (Set.Ioi (u M i)) := fun M =>
      centeredGaussian_coord_marginal hC i (Set.Ioi (u M i)) (measurableSet_Ioi_real _)
    simp_rw [hprob_eq]
    by_cases h0 : C i i = 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_atTop.mp (hu_top i)) 1] with M hM
      symm
      change stdNormal.prob ((fun z => Real.sqrt (C i i) * z) ⁻¹' Set.Ioi (u M i)) = 0
      have hemp : (fun z => Real.sqrt (C i i) * z) ⁻¹' Set.Ioi (u M i) = ∅ := by
        ext z; simp only [Set.mem_preimage, Set.mem_Ioi, h0, Real.sqrt_zero, zero_mul,
          Set.mem_empty_iff_false, iff_false, not_lt]; linarith
      rw [hemp, stdNormal.prob_empty]
    · have hpos : 0 < C i i := lt_of_le_of_ne hCii (Ne.symm h0)
      let σ := Real.sqrt (C i i)
      have hσ : 0 < σ := Real.sqrt_pos.mpr hpos
      have hpre : ∀ M, (stdNormal.map (fun z => σ * z) (measurable_const_mul_real _ measurable_id)).prob (Set.Ioi (u M i)) =
          1 - normalCDF (u M i / σ) := fun M => by
        change stdNormal.prob ((fun z => σ * z) ⁻¹' Set.Ioi (u M i)) = 1 - normalCDF (u M i / σ)
        have hset : (fun z => σ * z) ⁻¹' Set.Ioi (u M i) = Set.Ioi (u M i / σ) := by
          ext z; simp only [Set.mem_preimage, Set.mem_Ioi, div_lt_iff₀ hσ, mul_comm z σ]
        rw [hset, stdNormal_Ioi]
      change Tendsto (fun M => (stdNormal.map (fun z => σ * z) (measurable_const_mul_real _ measurable_id)).prob (Set.Ioi (u M i))) atTop (𝓝 0)
      simp_rw [hpre]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (normalCDF_tendsto_atTop.comp ((hu_top i).atTop_div_const hσ))
  have hsum_zero : Tendsto (fun M => ∑ i : Fin n, P.prob {v | u M i < v i}) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ fun i _ => htail i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsum_zero) tendsto_const_nhds
    (Eventually.of_forall fun M => ?_) (Eventually.of_forall fun M => ?_)
  · have hA_m : MeasurableSet {v : Fin n → ℝ | ∀ i, v i ≤ u M i} := by
      have : {v : Fin n → ℝ | ∀ i, v i ≤ u M i} = ⋂ i, (fun v : Fin n → ℝ => v i) ⁻¹' Set.Iic (u M i) := by ext v; simp
      rw [this]; exact MeasurableSet.iInter fun i => (measurable_pi_apply i) (measurableSet_Iic_real _)
    have hcompl : ({v : Fin n → ℝ | ∀ i, v i ≤ u M i})ᶜ = ⋃ i ∈ (Finset.univ : Finset (Fin n)), {v | u M i < v i} := by
      ext v; simp [not_le]
    have hle := P.prob_finset_biUnion_le (Finset.univ : Finset (Fin n)) (f := fun i => {v | u M i < v i})
      (fun i _ => by
        change MeasurableSet ((fun v : Fin n → ℝ => v i) ⁻¹' Set.Ioi (u M i))
        exact (measurable_pi_apply i) (measurableSet_Ioi_real (u M i)))
    rw [← hcompl, P.prob_compl hA_m, centeredGaussian_univ] at hle
    change 1 - ∑ i : Fin n, P.prob {v | u M i < v i} ≤ P.prob {v | ∀ i, v i ≤ u M i}
    linarith
  · have hA_m : MeasurableSet {v : Fin n → ℝ | ∀ i, v i ≤ u M i} := by
      have : {v : Fin n → ℝ | ∀ i, v i ≤ u M i} = ⋂ i, (fun v : Fin n → ℝ => v i) ⁻¹' Set.Iic (u M i) := by ext v; simp
      rw [this]; exact MeasurableSet.iInter fun i => (measurable_pi_apply i) (measurableSet_Iic_real _)
    exact P.prob_le_one hA_m

/-- Marginal probe vector putting `y` at coordinate `j` and distinct large values `M + k` elsewhere. -/
def margVec {d : ℕ} (j : Fin d) (y M : ℝ) : Fin d → ℝ :=
  fun k => if k = j then y else M + (k.val : ℝ)

lemma margVec_pos_inj {d : ℕ} (j : Fin d) {y M : ℝ} (hy : 0 < y) (hM : y < M) :
    (∀ k : Fin d, 0 < margVec j y M k) ∧ Function.Injective (margVec j y M) := by
  constructor
  · intro k; unfold margVec; split_ifs
    · exact hy
    · linarith [Nat.cast_nonneg (α := ℝ) k.val]
  · intro k₁ k₂ h
    unfold margVec at h
    by_cases h1 : k₁ = j <;> by_cases h2 : k₂ = j
    · rw [h1, h2]
    · simp only [h1, h2, ↓reduceIte] at h
      linarith [Nat.cast_nonneg (α := ℝ) k₂.val]
    · simp only [h1, h2, ↓reduceIte] at h
      linarith [Nat.cast_nonneg (α := ℝ) k₁.val]
    · simp only [h1, h2, ↓reduceIte] at h
      have hval : (k₁.val : ℝ) = (k₂.val : ℝ) := by linarith
      exact Fin.ext (Nat.cast_injective hval)

/-- Marginal limit of the Hüsler–Reiss exponent: `V_Γ(margVec j y M) → 1 / y` as `M → ∞`. -/
lemma huslerReissExponent_marginal_tendsto {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ}
    (hΓ : IsVariogramMatrix Γ) (j : Fin d) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun M : ℝ => huslerReissExponent Γ hΓ (margVec j y M)) atTop (𝓝 (1 / y)) := by
  unfold huslerReissExponent
  have hsum : Tendsto (fun M : ℝ => ∑ m : Fin d, (1 / margVec j y M m) *
      gaussianCDF (hrCovMatrix Γ m) (hrCovMatrix_posSemidef hΓ m)
        (fun i => rlog (margVec j y M (deleteIdx m i) / margVec j y M m) + Γ (deleteIdx m i) m / 2))
      atTop (𝓝 (∑ m : Fin d, if m = j then 1 / y else 0)) := by
    refine tendsto_finset_sum Finset.univ fun m _ => ?_
    by_cases hmj : m = j
    · subst hmj
      rw [if_pos rfl]
      have h1 : ∀ M : ℝ, 1 / margVec m y M m = 1 / y := fun M => by simp [margVec]
      simp_rw [h1]
      have htop : ∀ i : Fin (d - 1),
          Tendsto (fun M : ℝ => rlog (margVec m y M (deleteIdx m i) / margVec m y M m) + Γ (deleteIdx m i) m / 2)
            atTop atTop := fun i => by
        have hne : deleteIdx m i ≠ m := deleteIdx_ne m i
        have harg : Tendsto (fun M : ℝ => (M + ((deleteIdx m i).val : ℝ)) / y) atTop atTop :=
          (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hy
        have hcongr : (fun M : ℝ => rlog (margVec m y M (deleteIdx m i) / margVec m y M m) + Γ (deleteIdx m i) m / 2) =
            fun M => rlog ((M + ((deleteIdx m i).val : ℝ)) / y) + Γ (deleteIdx m i) m / 2 := by
          ext M; simp [margVec, hne]
        rw [hcongr]
        exact (rlog_tendsto_atTop.comp harg).atTop_add tendsto_const_nhds
      simpa using (tendsto_gaussianCDF_all_top (hrCovMatrix_posSemidef hΓ m) htop).const_mul (1 / y)
    · rw [if_neg hmj]
      have h0 : Tendsto (fun M : ℝ => 1 / (M + (m.val : ℝ))) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (m.val : ℝ))))
      refine squeeze_zero' ?_ ?_ h0
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
        have hpos : 0 < margVec j y M m := by
          simp only [margVec, if_neg hmj]; linarith [Nat.cast_nonneg (α := ℝ) m.val]
        exact mul_nonneg (div_nonneg zero_le_one hpos.le) ((centeredGaussian _ _).prob_nonneg _)
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
        have heq : margVec j y M m = M + (m.val : ℝ) := by simp [margVec, hmj]
        rw [heq]
        have hpos : 0 < M + (m.val : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m.val]
        have hA_m : MeasurableSet {v : Fin (d - 1) → ℝ | ∀ i, v i ≤ rlog (margVec j y M (deleteIdx m i) / (M + (m.val : ℝ))) + Γ (deleteIdx m i) m / 2} := by
          have : {v : Fin (d - 1) → ℝ | ∀ i, v i ≤ rlog (margVec j y M (deleteIdx m i) / (M + (m.val : ℝ))) + Γ (deleteIdx m i) m / 2} =
              ⋂ i, (fun v : Fin (d - 1) → ℝ => v i) ⁻¹' Set.Iic (rlog (margVec j y M (deleteIdx m i) / (M + (m.val : ℝ))) + Γ (deleteIdx m i) m / 2) := by ext v; simp
          rw [this]; exact MeasurableSet.iInter fun i => (measurable_pi_apply i) (measurableSet_Iic_real _)
        have hle1 : gaussianCDF (hrCovMatrix Γ m) (hrCovMatrix_posSemidef hΓ m) _ ≤ 1 :=
          (centeredGaussian _ _).prob_le_one hA_m
        calc 1 / (M + (m.val : ℝ)) * gaussianCDF _ _ _ ≤ 1 / (M + (m.val : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hle1 (div_nonneg zero_le_one hpos.le)
          _ = 1 / (M + (m.val : ℝ)) := mul_one _
  simpa using hsum

/-- Bivariate probe vector putting `u` at `0`, `v` at `1`, and distinct large values `M + k` elsewhere. -/
def bivVec {d : ℕ} (hd : 2 ≤ d) (u v M : ℝ) : Fin d → ℝ :=
  fun k => if k = ⟨0, by omega⟩ then u else if k = ⟨1, by omega⟩ then v else M + (k.val : ℝ)

lemma bivVec_pos_inj {d : ℕ} (hd : 2 ≤ d) {u v M : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : u ≠ v) (hM : max u v < M) :
    (∀ k : Fin d, 0 < bivVec hd u v M k) ∧ Function.Injective (bivVec hd u v M) := by
  have huM : u < M := lt_of_le_of_lt (le_max_left _ _) hM
  have hvM : v < M := lt_of_le_of_lt (le_max_right _ _) hM
  constructor
  · intro k; unfold bivVec; split_ifs
    · exact hu
    · exact hv
    · linarith [Nat.cast_nonneg (α := ℝ) k.val]
  · intro k₁ k₂ h
    unfold bivVec at h
    have h10' : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by simp)
    by_cases h10 : k₁ = ⟨0, by omega⟩ <;> by_cases h11 : k₁ = ⟨1, by omega⟩ <;>
      by_cases h20 : k₂ = ⟨0, by omega⟩ <;> by_cases h21 : k₂ = ⟨1, by omega⟩
    all_goals simp only [h10, h11, h20, h21, h10', h10'.symm, ↓reduceIte] at h
    all_goals first
      | (rw [h10, h20])
      | (rw [h11, h21])
      | (exact absurd h huv)
      | (exact absurd h.symm huv)
      | (exfalso; linarith [Nat.cast_nonneg (α := ℝ) k₁.val, Nat.cast_nonneg (α := ℝ) k₂.val])
      | (exact Fin.ext (Nat.cast_injective (by linarith : (k₁.val : ℝ) = (k₂.val : ℝ))))

/-- Exact bivariate symmetry of EVERY Hüsler–Reiss exponent `V_Γ` (strict OR singular!):
`lim_{M → ∞} V_Γ(bivVec hd u v M)` exists and equals `lim_{M → ∞} V_Γ(bivVec hd v u M)`! -/
lemma huslerReissExponent_biv_tendsto {d : ℕ} (hd : 2 ≤ d)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : IsVariogramMatrix Γ)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun M : ℝ => huslerReissExponent Γ hΓ (bivVec hd u v M)) atTop
      (𝓝 ((1 / u) * (stdNormal.map (fun z => Real.sqrt (Γ ⟨0, by omega⟩ ⟨1, by omega⟩) * z)
            (measurable_const_mul_real _ measurable_id)).prob (Set.Iic (rlog (v / u) + Γ ⟨0, by omega⟩ ⟨1, by omega⟩ / 2)) +
          (1 / v) * (stdNormal.map (fun z => Real.sqrt (Γ ⟨0, by omega⟩ ⟨1, by omega⟩) * z)
            (measurable_const_mul_real _ measurable_id)).prob (Set.Iic (rlog (u / v) + Γ ⟨0, by omega⟩ ⟨1, by omega⟩ / 2)))) := by
  let k₀ : Fin d := ⟨0, by omega⟩
  let k₁ : Fin d := ⟨1, by omega⟩
  have hk01 : k₀ ≠ k₁ := Fin.ne_of_val_ne (by simp [k₀, k₁])
  have hsym01 : Γ k₁ k₀ = Γ k₀ k₁ := congrFun (congrFun hΓ.1 k₀) k₁
  let L0 := (1 / u) * (stdNormal.map (fun z => Real.sqrt (Γ k₀ k₁) * z)
    (measurable_const_mul_real _ measurable_id)).prob (Set.Iic (rlog (v / u) + Γ k₀ k₁ / 2))
  let L1 := (1 / v) * (stdNormal.map (fun z => Real.sqrt (Γ k₀ k₁) * z)
    (measurable_const_mul_real _ measurable_id)).prob (Set.Iic (rlog (u / v) + Γ k₀ k₁ / 2))
  have hsum_lim : Tendsto (fun M : ℝ => huslerReissExponent Γ hΓ (bivVec hd u v M)) atTop
      (𝓝 (∑ m : Fin d, if m = k₀ then L0 else if m = k₁ then L1 else 0)) := by
    unfold huslerReissExponent
    refine tendsto_finset_sum Finset.univ fun m _ => ?_
    by_cases hm0 : m = k₀
    · subst hm0
      rw [if_pos rfl]
      have h1 : ∀ M, 1 / bivVec hd u v M k₀ = 1 / u := fun M => by simp [bivVec, k₀]
      simp_rw [h1]
      let i₁ : Fin (d - 1) := ⟨0, by omega⟩
      have hdel_i₁ : deleteIdx k₀ i₁ = k₁ := by
        unfold deleteIdx; simp [k₀, i₁, k₁]
      have hcov_diag : hrCovMatrix Γ k₀ i₁ i₁ = Γ k₀ k₁ := by
        simp only [hrCovMatrix, hdel_i₁, hΓ.2.1 k₁, hsym01]; ring
      have harg0 : ∀ M, rlog (bivVec hd u v M (deleteIdx k₀ i₁) / bivVec hd u v M k₀) + Γ (deleteIdx k₀ i₁) k₀ / 2 =
          rlog (v / u) + Γ k₀ k₁ / 2 := fun M => by
        rw [hdel_i₁, hsym01]
        have hb0 : bivVec hd u v M k₀ = u := by simp [bivVec, k₀]
        have hb1 : bivVec hd u v M k₁ = v := by simp [bivVec, hk01.symm, k₀, k₁]
        rw [hb0, hb1]
      have htop : ∀ i : Fin (d - 1), i ≠ i₁ →
          Tendsto (fun M : ℝ => rlog (bivVec hd u v M (deleteIdx k₀ i) / bivVec hd u v M k₀) + Γ (deleteIdx k₀ i) k₀ / 2)
            atTop atTop := fun i hi => by
        have hne0 : deleteIdx k₀ i ≠ k₀ := deleteIdx_ne k₀ i
        have hne1 : deleteIdx k₀ i ≠ k₁ := fun h => hi (deleteIdx_injective k₀ (h.trans hdel_i₁.symm))
        have hcongr : (fun M : ℝ => rlog (bivVec hd u v M (deleteIdx k₀ i) / bivVec hd u v M k₀) + Γ (deleteIdx k₀ i) k₀ / 2) =
            fun M => rlog ((M + ((deleteIdx k₀ i).val : ℝ)) / u) + Γ (deleteIdx k₀ i) k₀ / 2 := by
          ext M; simp [bivVec, hne0, hne1, k₀, k₁]
        rw [hcongr]
        exact (rlog_tendsto_atTop.comp ((tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hu)).atTop_add tendsto_const_nhds
      have hlim := tendsto_gaussianCDF_single_coord (hrCovMatrix_posSemidef hΓ k₀) i₁
        (rlog (v / u) + Γ k₀ k₁ / 2) harg0 htop
      rw [hcov_diag] at hlim
      exact hlim.const_mul (1 / u)
    · by_cases hm1 : m = k₁
      · subst hm1
        rw [if_neg hm0, if_pos rfl]
        have h1 : ∀ M, 1 / bivVec hd u v M k₁ = 1 / v := fun M => by simp [bivVec, hk01.symm, k₀, k₁]
        simp_rw [h1]
        let i₀ : Fin (d - 1) := ⟨0, by omega⟩
        have hdel_i₀ : deleteIdx k₁ i₀ = k₀ := by
          unfold deleteIdx; simp [k₁, i₀, k₀]
        have hcov_diag : hrCovMatrix Γ k₁ i₀ i₀ = Γ k₀ k₁ := by
          simp only [hrCovMatrix, hdel_i₀, hΓ.2.1 k₀]; ring
        have harg0 : ∀ M, rlog (bivVec hd u v M (deleteIdx k₁ i₀) / bivVec hd u v M k₁) + Γ (deleteIdx k₁ i₀) k₁ / 2 =
            rlog (u / v) + Γ k₀ k₁ / 2 := fun M => by
          rw [hdel_i₀]
          have hb0 : bivVec hd u v M k₀ = u := by simp [bivVec, k₀]
          have hb1 : bivVec hd u v M k₁ = v := by simp [bivVec, hk01.symm, k₀, k₁]
          rw [hb0, hb1]
        have htop : ∀ i : Fin (d - 1), i ≠ i₀ →
            Tendsto (fun M : ℝ => rlog (bivVec hd u v M (deleteIdx k₁ i) / bivVec hd u v M k₁) + Γ (deleteIdx k₁ i) k₁ / 2)
              atTop atTop := fun i hi => by
          have hne1 : deleteIdx k₁ i ≠ k₁ := deleteIdx_ne k₁ i
          have hne0 : deleteIdx k₁ i ≠ k₀ := fun h => hi (deleteIdx_injective k₁ (h.trans hdel_i₀.symm))
          have hcongr : (fun M : ℝ => rlog (bivVec hd u v M (deleteIdx k₁ i) / bivVec hd u v M k₁) + Γ (deleteIdx k₁ i) k₁ / 2) =
              fun M => rlog ((M + ((deleteIdx k₁ i).val : ℝ)) / v) + Γ (deleteIdx k₁ i) k₁ / 2 := by
            ext M; simp [bivVec, hne0, hne1, hk01.symm, k₀, k₁]
          rw [hcongr]
          exact (rlog_tendsto_atTop.comp ((tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hv)).atTop_add tendsto_const_nhds
        have hlim := tendsto_gaussianCDF_single_coord (hrCovMatrix_posSemidef hΓ k₁) i₀
          (rlog (u / v) + Γ k₀ k₁ / 2) harg0 htop
        rw [hcov_diag] at hlim
        exact hlim.const_mul (1 / v)
      · rw [if_neg hm0, if_neg hm1]
        have hm0' : m ≠ ⟨0, by omega⟩ := hm0
        have hm1' : m ≠ ⟨1, by omega⟩ := hm1
        have h0 : Tendsto (fun M : ℝ => 1 / (M + (m.val : ℝ))) atTop (𝓝 0) := by
          simpa [one_div] using tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (m.val : ℝ))))
        refine squeeze_zero' ?_ ?_ h0
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
          have hpos : 0 < bivVec hd u v M m := by
            simp only [bivVec, if_neg hm0', if_neg hm1']; linarith [Nat.cast_nonneg (α := ℝ) m.val]
          exact mul_nonneg (div_nonneg zero_le_one hpos.le) ((centeredGaussian _ _).prob_nonneg _)
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
          have heq : bivVec hd u v M m = M + (m.val : ℝ) := by simp [bivVec, hm0', hm1']
          rw [heq]
          have hpos : 0 < M + (m.val : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m.val]
          have hA_m : MeasurableSet {w : Fin (d - 1) → ℝ | ∀ i, w i ≤ rlog (bivVec hd u v M (deleteIdx m i) / (M + (m.val : ℝ))) + Γ (deleteIdx m i) m / 2} := by
            have : {w : Fin (d - 1) → ℝ | ∀ i, w i ≤ rlog (bivVec hd u v M (deleteIdx m i) / (M + (m.val : ℝ))) + Γ (deleteIdx m i) m / 2} =
                ⋂ i, (fun w : Fin (d - 1) → ℝ => w i) ⁻¹' Set.Iic (rlog (bivVec hd u v M (deleteIdx m i) / (M + (m.val : ℝ))) + Γ (deleteIdx m i) m / 2) := by ext w; simp
            rw [this]; exact MeasurableSet.iInter fun i => (measurable_pi_apply i) (measurableSet_Iic_real _)
          have hle1 : gaussianCDF (hrCovMatrix Γ m) (hrCovMatrix_posSemidef hΓ m) _ ≤ 1 :=
            (centeredGaussian _ _).prob_le_one hA_m
          calc 1 / (M + (m.val : ℝ)) * gaussianCDF _ _ _ ≤ 1 / (M + (m.val : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left hle1 (div_nonneg zero_le_one hpos.le)
            _ = 1 / (M + (m.val : ℝ)) := mul_one _
  have hsum_val : (∑ m : Fin d, if m = k₀ then L0 else if m = k₁ then L1 else 0) = L0 + L1 := by
    have hsplit : ∀ m : Fin d, (if m = k₀ then L0 else if m = k₁ then L1 else 0) =
        (if m = k₀ then L0 else 0) + (if m = k₁ then L1 else 0) := fun m => by
      by_cases h0 : m = k₀
      · subst h0; simp [hk01]
      · by_cases h1 : m = k₁
        · subst h1; simp [hk01.symm]
        · simp [h0, h1]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  rwa [hsum_val] at hsum_lim

lemma huslerReissExponent_biv_symm {d : ℕ} (hd : 2 ≤ d)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : IsVariogramMatrix Γ)
    {u v L₁ L₂ : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h1 : Tendsto (fun M : ℝ => huslerReissExponent Γ hΓ (bivVec hd u v M)) atTop (𝓝 L₁))
    (h2 : Tendsto (fun M : ℝ => huslerReissExponent Γ hΓ (bivVec hd v u M)) atTop (𝓝 L₂)) :
    L₁ = L₂ := by
  have ht1 := huslerReissExponent_biv_tendsto hd hΓ hu hv
  have ht2 := huslerReissExponent_biv_tendsto hd hΓ hv hu
  rw [tendsto_nhds_unique h1 ht1, tendsto_nhds_unique h2 ht2, add_comm]

private lemma pow_sub_pow_le_mul {A p : ℝ} (hA0 : 0 ≤ A) (hAp : A ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    p ^ n - A ^ n ≤ (n : ℝ) * (p - A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp0 : 0 ≤ p := le_trans hA0 hAp
    have hA1 : A ≤ 1 := le_trans hAp hp1
    have hAn1 : A ^ n ≤ 1 := pow_le_one₀ hA0 hA1
    have h1 : p ^ (n + 1) - A ^ (n + 1) = p * (p ^ n - A ^ n) + (p - A) * A ^ n := by ring
    have h2 : p * (p ^ n - A ^ n) ≤ 1 * ((n : ℝ) * (p - A)) :=
      mul_le_mul hp1 ih (sub_nonneg.mpr (pow_le_pow_left₀ hA0 hAp n)) zero_le_one
    have h3 : (p - A) * A ^ n ≤ (p - A) * 1 :=
      mul_le_mul_of_nonneg_left hAn1 (sub_nonneg.mpr hAp)
    push_cast; linarith

/-- Key Pareto-margin affine-to-tail theorem: if `P` has exact `pareto1` univariate margins,
lies in `InAffineMDA P (huslerReissCDF Γ hΓ)`, and along a diverging sequence `m k → ∞` has
asymptotic tail exponent `m k * P {∃ j, m k * z j < v j} → L z` (homogeneous of degree `-1`),
then `L z = huslerReissExponent Γ hΓ z` at every positive injective `z`! -/
theorem pareto_margins_affine_to_tail {d : ℕ} {P : SubProbMeasure (Fin d → ℝ)}
    (hP_marg : ∀ j : Fin d, SubProbEq (P.map (fun v => v j) (measurable_pi_apply j)) pareto1)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : IsVariogramMatrix Γ)
    (hMDA : InAffineMDA P (huslerReissCDF Γ hΓ))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {L : (Fin d → ℝ) → ℝ}
    (hL_lim : ∀ z : Fin d → ℝ, (∀ j, 0 < z j) →
      Tendsto (fun k : ℕ => (m k : ℝ) * P.prob {v | ∃ j : Fin d, (m k : ℝ) * z j < v j}) atTop (𝓝 (L z)))
    (hL_hom : ∀ c : ℝ, 0 < c → ∀ z : Fin d → ℝ, (∀ j, 0 < z j) → L (fun j => c * z j) = L z / c) :
    ∀ z : Fin d → ℝ, (∀ j, 0 < z j) → Function.Injective z →
      L z = huslerReissExponent Γ hΓ z := by
  cases d with
  | zero =>
    intro z _ _
    have h0 : ∀ k : ℕ, (m k : ℝ) * P.prob {v : Fin 0 → ℝ | ∃ j : Fin 0, (m k : ℝ) * z j < v j} = 0 := fun k => by
      have hemp : {v : Fin 0 → ℝ | ∃ j : Fin 0, (m k : ℝ) * z j < v j} = ∅ := by ext v; simp
      rw [hemp, P.prob_empty, mul_zero]
    have hL0 : L z = 0 := tendsto_nhds_unique (hL_lim z (fun j => j.elim0)) (tendsto_const_nhds.congr fun k => (h0 k).symm)
    simp [hL0, huslerReissExponent]
  | succ d' =>
    obtain ⟨a, b, ha_pos, hconv⟩ := hMDA
    have hP1 : P.prob Set.univ = 1 := by
      have h := hP_marg 0 Set.univ MeasurableSet.univ
      simpa [SubProbMeasure.map, pareto1_univ] using h
    have hconv_pow : ∀ x : Fin (d' + 1) → ℝ, (∀ k, 0 < x k) → Function.Injective x →
        Tendsto (fun n : ℕ => (P.prob {v | ∀ k, v k ≤ a n k * x k + b n k}) ^ n)
          atTop (𝓝 (rexp (-(huslerReissExponent Γ hΓ x)))) := fun x hx_pos hx_inj => by
      have hc := hconv x (huslerReissCDF_continuousAt_of_injective hΓ hx_pos hx_inj)
      have hG : huslerReissCDF Γ hΓ x = rexp (-(huslerReissExponent Γ hΓ x)) := by
        classical simp [huslerReissCDF, hx_pos]
      rw [hG] at hc
      exact hc.congr fun n => iidSubProb_max_prob_eq_pow P n (a n) (b n) x (ha_pos n)
    -- Step 1: Lower bound on marginal CDF power for every j and every y > 0
    have hmarg_low : ∀ (j : Fin (d' + 1)) (y : ℝ), 0 < y →
        ∀ ε > 0, ∀ᶠ n in atTop, rexp (-1 / y) - ε < (P.prob {v | v j ≤ a n j * y + b n j}) ^ n := by
      intro j y hy ε hε
      have hG_lim : Tendsto (fun M : ℝ => rexp (-(huslerReissExponent Γ hΓ (margVec j y M))))
          atTop (𝓝 (rexp (-1 / y))) := by
        have h := rexp_continuous.continuousAt.tendsto.comp (huslerReissExponent_marginal_tendsto hΓ j hy).neg
        simpa [neg_div] using h
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((tendsto_order.mp hG_lim).1 (rexp (-1 / y) - ε / 2) (by linarith))
      let M := max M₀ (y + 1)
      have hM_gt : y < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hM_val : rexp (-1 / y) - ε / 2 < rexp (-(huslerReissExponent Γ hΓ (margVec j y M))) :=
        hM₀ M (le_max_left _ _)
      obtain ⟨hpos, hinj⟩ := margVec_pos_inj j hy hM_gt
      have ht := hconv_pow (margVec j y M) hpos hinj
      filter_upwards [(tendsto_order.mp ht).1 (rexp (-1 / y) - ε) (by linarith)] with n hn
      have hA_m : MeasurableSet {v : Fin (d' + 1) → ℝ | ∀ k, v k ≤ a n k * margVec j y M k + b n k} := by
        have : {v : Fin (d' + 1) → ℝ | ∀ k, v k ≤ a n k * margVec j y M k + b n k} =
            ⋂ k, (fun v : Fin (d' + 1) → ℝ => v k) ⁻¹' Set.Iic (a n k * margVec j y M k + b n k) := by ext v; simp
        rw [this]; exact MeasurableSet.iInter fun k => (measurable_pi_apply k) (measurableSet_Iic_real _)
      have hB_m : MeasurableSet {v : Fin (d' + 1) → ℝ | v j ≤ a n j * y + b n j} := by
        change MeasurableSet ((fun v : Fin (d' + 1) → ℝ => v j) ⁻¹' Set.Iic (a n j * y + b n j))
        exact (measurable_pi_apply j) (measurableSet_Iic_real _)
      have hsub : {v : Fin (d' + 1) → ℝ | ∀ k, v k ≤ a n k * margVec j y M k + b n k} ⊆
          {v : Fin (d' + 1) → ℝ | v j ≤ a n j * y + b n j} := fun v hv => by
        simpa [margVec] using hv j
      have hle := pow_le_pow_left₀ (P.prob_nonneg _) (P.prob_mono hA_m hB_m hsub) n
      linarith
    -- Step 2: Full marginal convergence (P {v j ≤ a n j * y + b n j})^n → rexp (-1 / y)
    have hmarg_lim : ∀ (j : Fin (d' + 1)) (y : ℝ), 0 < y →
        Tendsto (fun n : ℕ => (P.prob {v | v j ≤ a n j * y + b n j}) ^ n) atTop (𝓝 (rexp (-1 / y))) := by
      intro j y hy
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hG_lim : Tendsto (fun M : ℝ => rexp (-(huslerReissExponent Γ hΓ (margVec j y M))))
          atTop (𝓝 (rexp (-1 / y))) := by
        have h := rexp_continuous.continuousAt.tendsto.comp (huslerReissExponent_marginal_tendsto hΓ j hy).neg
        simpa [neg_div] using h
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp ((tendsto_order.mp hG_lim).2 (rexp (-1 / y) + ε / 3) (by linarith))
      let M := max (max M₁ (y + 1)) (6 * ((d' + 1 : ℕ) : ℝ) / ε + 1)
      have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_right _ _)
      have hM_gt_y : y < M := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) (le_max_left _ _))
      have hM_val : rexp (-(huslerReissExponent Γ hΓ (margVec j y M))) < rexp (-1 / y) + ε / 3 :=
        hM₁ M (le_trans (le_max_left _ _) (le_max_left _ _))
      have hM_err : 2 * ((d' + 1 : ℕ) : ℝ) / M < ε / 3 := by
        have hM_gt : 6 * ((d' + 1 : ℕ) : ℝ) / ε < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        rw [div_lt_iff₀ hM_pos]
        have := (div_lt_iff₀ hε).mp hM_gt
        linarith
      -- For every k ≠ j, eventually n * P(v k > a n k * (M + k) + b n k) ≤ 2 / M!
      have htail_k : ∀ k : Fin (d' + 1), k ≠ j →
          ∀ᶠ (n : ℕ) in atTop, (n : ℝ) * P.prob {v | a n k * (M + (k.val : ℝ)) + b n k < v k} ≤ 2 / M := by
        intro k _
        have hMk_pos : 0 < M + (k.val : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k.val]
        have hexp_gap : rexp (-2 / M) < rexp (-1 / (M + (k.val : ℝ))) := by
          apply rexp_strictMono
          have h1 : 1 / (M + (k.val : ℝ)) ≤ 1 / M :=
            one_div_le_one_div_of_le hM_pos (by linarith [Nat.cast_nonneg (α := ℝ) k.val])
          have h2 : 1 / M < 2 / M := by
            rw [div_lt_div_iff_of_pos_right hM_pos]; norm_num
          rw [neg_div, neg_div]
          linarith
        have hlow_k := hmarg_low k (M + (k.val : ℝ)) hMk_pos
          (rexp (-1 / (M + (k.val : ℝ))) - rexp (-2 / M)) (sub_pos.mpr hexp_gap)
        filter_upwards [hlow_k] with n hn
        have hn' : rexp (-2 / M) < (P.prob {v | v k ≤ a n k * (M + (k.val : ℝ)) + b n k}) ^ n := by linarith
        let q := P.prob {v | a n k * (M + (k.val : ℝ)) + b n k < v k}
        have hpq : P.prob {v | v k ≤ a n k * (M + (k.val : ℝ)) + b n k} = 1 - q := by
          have hcompl : {v : Fin (d' + 1) → ℝ | a n k * (M + (k.val : ℝ)) + b n k < v k} =
              ({v : Fin (d' + 1) → ℝ | v k ≤ a n k * (M + (k.val : ℝ)) + b n k})ᶜ := by ext v; simp
          have hm_k : MeasurableSet {v : Fin (d' + 1) → ℝ | v k ≤ a n k * (M + (k.val : ℝ)) + b n k} := by
            change MeasurableSet ((fun v : Fin (d' + 1) → ℝ => v k) ⁻¹' Set.Iic (a n k * (M + (k.val : ℝ)) + b n k))
            exact (measurable_pi_apply k) (measurableSet_Iic_real _)
          have h := P.prob_compl hm_k
          rw [← hcompl, hP1] at h
          simp only [q]; linarith
        rw [hpq] at hn'
        have h1q_le : 1 - q ≤ rexp (-q) := by simpa [sub_eq_add_neg] using one_add_le_rexp (-q)
        have h1q_nn : 0 ≤ 1 - q := by rw [← hpq]; exact P.prob_nonneg _
        have hpow_le : (1 - q) ^ n ≤ rexp (-((n : ℝ) * q)) := by
          calc (1 - q) ^ n ≤ (rexp (-q)) ^ n := pow_le_pow_left₀ h1q_nn h1q_le n
            _ = rexp ((n : ℝ) * (-q)) := rexp_pow_nat (-q) n
            _ = rexp (-((n : ℝ) * q)) := by ring_nf
        have hrexp_lt : rexp (-2 / M) < rexp (-((n : ℝ) * q)) := lt_of_lt_of_le hn' hpow_le
        have harg : -2 / M < -((n : ℝ) * q) := by
          by_contra hle; push_neg at hle
          exact not_lt.mpr (rexp_strictMono.monotone hle) hrexp_lt
        rw [neg_div] at harg
        linarith
      have htail_all : ∀ᶠ (n : ℕ) in atTop, ∀ k ∈ Finset.univ.erase j,
          (n : ℝ) * P.prob {v | a n k * (M + (k.val : ℝ)) + b n k < v k} ≤ 2 / M :=
        (eventually_all_finset (Finset.univ.erase j)).mpr fun k hk => htail_k k (Finset.mem_erase.mp hk).1
      obtain ⟨hpos, hinj⟩ := margVec_pos_inj j hy hM_gt_y
      have hconvM := hconv_pow (margVec j y M) hpos hinj
      have hev_all : ∀ᶠ (n : ℕ) in atTop,
          rexp (-1 / y) - ε < (P.prob {v | v j ≤ a n j * y + b n j}) ^ n ∧
          (P.prob {v | ∀ k, v k ≤ a n k * margVec j y M k + b n k}) ^ n < rexp (-1 / y) + 2 * ε / 3 ∧
          ∀ k ∈ Finset.univ.erase j,
            (n : ℝ) * P.prob {v | a n k * (M + (k.val : ℝ)) + b n k < v k} ≤ 2 / M :=
        (hmarg_low j y hy ε hε).and
          (((tendsto_order.mp hconvM).2 (rexp (-1 / y) + 2 * ε / 3) (by linarith)).and htail_all)
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev_all
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨hlow_n, hA_lt, htail_n⟩ := hN n hn
      let A := P.prob {v | ∀ k, v k ≤ a n k * margVec j y M k + b n k}
      let p := P.prob {v | v j ≤ a n j * y + b n j}
      have hA_m : MeasurableSet {v : Fin (d' + 1) → ℝ | ∀ k, v k ≤ a n k * margVec j y M k + b n k} := by
        have : {v : Fin (d' + 1) → ℝ | ∀ k, v k ≤ a n k * margVec j y M k + b n k} =
            ⋂ k, (fun v : Fin (d' + 1) → ℝ => v k) ⁻¹' Set.Iic (a n k * margVec j y M k + b n k) := by ext v; simp
        rw [this]; exact MeasurableSet.iInter fun k => (measurable_pi_apply k) (measurableSet_Iic_real _)
      have hp_m : MeasurableSet {v : Fin (d' + 1) → ℝ | v j ≤ a n j * y + b n j} := by
        change MeasurableSet ((fun v : Fin (d' + 1) → ℝ => v j) ⁻¹' Set.Iic (a n j * y + b n j))
        exact (measurable_pi_apply j) (measurableSet_Iic_real _)
      have hAp : A ≤ p := P.prob_mono hA_m hp_m (fun v hv => by simpa [margVec] using hv j)
      have hdiff_sub : {v : Fin (d' + 1) → ℝ | v j ≤ a n j * y + b n j} \
          {v | ∀ k, v k ≤ a n k * margVec j y M k + b n k} ⊆
          ⋃ k ∈ Finset.univ.erase j, {v | a n k * (M + (k.val : ℝ)) + b n k < v k} := by
        rintro v ⟨hvj, hnot⟩
        simp only [Set.mem_setOf_eq, not_forall, not_le] at hnot
        obtain ⟨k, hk⟩ := hnot
        have hkj : k ≠ j := by rintro rfl; simp [margVec] at hk; exact not_lt.mpr hvj hk
        refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩, ?_⟩
        simpa [margVec, hkj] using hk
      have hU_m : MeasurableSet (⋃ k ∈ Finset.univ.erase j, {v : Fin (d' + 1) → ℝ | a n k * (M + (k.val : ℝ)) + b n k < v k}) :=
        MeasurableSet.biUnion (Finset.univ.erase j).countable_toSet fun k _ =>
          (measurable_pi_apply k) (measurableSet_Ioi_real _)
      have hpA_le : p - A ≤ ∑ k ∈ Finset.univ.erase j, P.prob {v | a n k * (M + (k.val : ℝ)) + b n k < v k} := by
        have hsub : {v : Fin (d' + 1) → ℝ | v j ≤ a n j * y + b n j} ⊆
            {v | ∀ k, v k ≤ a n k * margVec j y M k + b n k} ∪
            ({v | v j ≤ a n j * y + b n j} \ {v | ∀ k, v k ≤ a n k * margVec j y M k + b n k}) := fun v hv => by
          by_cases h : v ∈ {v | ∀ k, v k ≤ a n k * margVec j y M k + b n k}; exact Or.inl h; exact Or.inr ⟨hv, h⟩
        have h1 := le_trans (P.prob_mono hp_m (hA_m.union (hp_m.diff hA_m)) hsub)
          (P.prob_union_le hA_m (hp_m.diff hA_m))
        have h2 := le_trans (P.prob_mono (hp_m.diff hA_m) hU_m hdiff_sub)
          (P.prob_finset_biUnion_le (Finset.univ.erase j) fun k _ => (measurable_pi_apply k) (measurableSet_Ioi_real _))
        linarith
      have hnpA : (n : ℝ) * (p - A) ≤ 2 * ((d' + 1 : ℕ) : ℝ) / M := by
        calc (n : ℝ) * (p - A)
            ≤ (n : ℝ) * ∑ k ∈ Finset.univ.erase j, P.prob {v | a n k * (M + (k.val : ℝ)) + b n k < v k} :=
              mul_le_mul_of_nonneg_left hpA_le (Nat.cast_nonneg n)
          _ = ∑ k ∈ Finset.univ.erase j, (n : ℝ) * P.prob {v | a n k * (M + (k.val : ℝ)) + b n k < v k} :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ _k ∈ Finset.univ.erase j, (2 / M) := Finset.sum_le_sum fun k hk => htail_n k hk
          _ = ((Finset.univ.erase j).card : ℝ) * (2 / M) := by simp
          _ ≤ ((d' + 1 : ℕ) : ℝ) * (2 / M) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast le_trans (Finset.card_erase_le) (by simp)
          _ = 2 * ((d' + 1 : ℕ) : ℝ) / M := by ring
      have hpow_diff := pow_sub_pow_le_mul (P.prob_nonneg _) hAp (P.prob_le_one hp_m) n
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    -- Step 3: Deduce (a n j * y + b n j) / n → y for every j and every y > 0!
    have hlin_lim : ∀ (j : Fin (d' + 1)) (y : ℝ), 0 < y →
        Tendsto (fun n : ℕ => (a n j * y + b n j) / (n : ℝ)) atTop (𝓝 y) := by
      intro j y hy
      let u : ℕ → ℝ := fun n => 1 / max 1 (a n j * y + b n j)
      have hprob_u : ∀ n : ℕ, P.prob {v | v j ≤ a n j * y + b n j} = 1 - u n := fun n => by
        have h := hP_marg j (Set.Iic (a n j * y + b n j)) (measurableSet_Iic_real _)
        change P.prob {v | v j ≤ a n j * y + b n j} = pareto1.prob (Set.Iic (a n j * y + b n j)) at h
        rw [h, pareto1_Iic, paretoCDF_eq_max]
      have hpow_u : Tendsto (fun n : ℕ => (1 - u n) ^ n) atTop (𝓝 (rexp (-(1 / y)))) := by
        have h := hmarg_lim j y hy
        rw [neg_div] at h
        simpa [hprob_u] using h
      have hu_01 : ∀ n : ℕ, 0 ≤ u n ∧ u n ≤ 1 := fun n => by
        have hpos : (0 : ℝ) < max 1 (a n j * y + b n j) := lt_of_lt_of_le one_pos (le_max_left _ _)
        exact ⟨div_nonneg zero_le_one hpos.le, div_le_one_of_le₀ (le_max_left _ _) hpos.le⟩
      have hnu_lim : Tendsto (fun n : ℕ => (n : ℝ) * u n) atTop (𝓝 (1 / y)) :=
        tendsto_mul_of_one_sub_pow hu_01 hpow_u
      -- Invert n * u n → 1 / y to get max 1 (a n j * y + b n j) / n → y!
      have hmax_lim : Tendsto (fun n : ℕ => max 1 (a n j * y + b n j) / (n : ℝ)) atTop (𝓝 y) := by
        have hinv := hnu_lim.inv₀ (div_pos one_pos hy).ne'
        rw [one_div, inv_inv] at hinv
        refine hinv.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n h1
        have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hmax_pos : (0 : ℝ) < max 1 (a n j * y + b n j) := lt_of_lt_of_le one_pos (le_max_left _ _)
        simp only [u]
        field_simp [hnr.ne', hmax_pos.ne']
      refine hmax_lim.congr' ?_
      filter_upwards [(tendsto_order.mp hmax_lim).1 (y / 2) (by linarith), eventually_gt_atTop (Nat.ceil (2 / y))] with n hn hnc
      have hgt1 : 1 < max 1 (a n j * y + b n j) := by
        have hnr : 2 / y < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil (2 / y)) (by exact_mod_cast hnc)
        have hnr_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hnr
        have h1 : (y / 2) * (n : ℝ) < max 1 (a n j * y + b n j) := (lt_div_iff₀ hnr_pos).mp hn
        have h2 : 1 < (y / 2) * (n : ℝ) := by
          have := (div_lt_iff₀ hy).mp hnr
          linarith
        linarith
      have hge1 : 1 ≤ a n j * y + b n j := by
        by_contra hlt; push_neg at hlt
        rw [max_eq_left hlt.le] at hgt1; exact lt_irrefl 1 hgt1
      rw [max_eq_right hge1]
    -- Step 4: Sandwich (P {∀ j, v j ≤ a(m k) j * z j + b(m k) j})^(m k) via homogeneity of L!
    intro z hz_pos hz_inj
    have hL_nn : 0 ≤ L z :=
      ge_of_tendsto (hL_lim z hz_pos)
        (Eventually.of_forall fun k => mul_nonneg (Nat.cast_nonneg _) (P.prob_nonneg _))
    have hbound_eps : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        L z / (1 + ε) ≤ huslerReissExponent Γ hΓ z ∧ huslerReissExponent Γ hΓ z ≤ L z / (1 - ε) := by
      intro ε hε hε_half
      have h1m : 0 < 1 - ε := by linarith
      have h1p : 0 < 1 + ε := by linarith
      have hlin_z : ∀ j : Fin (d' + 1),
          Tendsto (fun k : ℕ => (a (m k) j * z j + b (m k) j) / (m k : ℝ)) atTop (𝓝 (z j)) := fun j =>
        (hlin_lim j (z j) (hz_pos j)).comp hm
      have hsand : ∀ j : Fin (d' + 1), ∀ᶠ k in atTop,
          (1 - ε) * (m k : ℝ) * z j ≤ a (m k) j * z j + b (m k) j ∧
          a (m k) j * z j + b (m k) j ≤ (1 + ε) * (m k : ℝ) * z j := fun j => by
        have hlo := (tendsto_order.mp (hlin_z j)).1 ((1 - ε) * z j) (by nlinarith [hz_pos j])
        have hhi := (tendsto_order.mp (hlin_z j)).2 ((1 + ε) * z j) (by nlinarith [hz_pos j])
        filter_upwards [hlo, hhi, (tendsto_atTop.mp hm) 1] with k hklo hkhi hmk
        have hmpos : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr (by omega)
        exact ⟨by have := (lt_div_iff₀ hmpos).mp hklo; linarith,
               by have := (div_lt_iff₀ hmpos).mp hkhi; linarith⟩
      have hsand_all : ∀ᶠ k in atTop, ∀ j : Fin (d' + 1),
          (1 - ε) * (m k : ℝ) * z j ≤ a (m k) j * z j + b (m k) j ∧
          a (m k) j * z j + b (m k) j ≤ (1 + ε) * (m k : ℝ) * z j :=
        ((eventually_all_finset Finset.univ).mpr fun j _ => hsand j).mono fun k hk j => hk j (Finset.mem_univ j)
      have hmid_lim : Tendsto (fun k : ℕ => (P.prob {v | ∀ j, v j ≤ a (m k) j * z j + b (m k) j}) ^ (m k))
          atTop (𝓝 (rexp (-(huslerReissExponent Γ hΓ z)))) :=
        (hconv_pow z hz_pos hz_inj).comp hm
      have hlow_lim : Tendsto (fun k : ℕ =>
          (1 - P.prob {v | ∃ j, (m k : ℝ) * ((1 - ε) * z j) < v j}) ^ (m k))
          atTop (𝓝 (rexp (-(L z / (1 - ε))))) := by
        have hL1 := hL_lim (fun j => (1 - ε) * z j) (fun j => mul_pos h1m (hz_pos j))
        rw [hL_hom (1 - ε) h1m z hz_pos] at hL1
        exact tendsto_one_sub_pow_subseq hm hL1
      have hhi_lim : Tendsto (fun k : ℕ =>
          (1 - P.prob {v | ∃ j, (m k : ℝ) * ((1 + ε) * z j) < v j}) ^ (m k))
          atTop (𝓝 (rexp (-(L z / (1 + ε))))) := by
        have hL2 := hL_lim (fun j => (1 + ε) * z j) (fun j => mul_pos h1p (hz_pos j))
        rw [hL_hom (1 + ε) h1p z hz_pos] at hL2
        exact tendsto_one_sub_pow_subseq hm hL2
      have hle_left : rexp (-(L z / (1 - ε))) ≤ rexp (-(huslerReissExponent Γ hΓ z)) := by
        refine le_of_tendsto_of_tendsto hlow_lim hmid_lim ?_
        filter_upwards [hsand_all] with k hk
        have hA_m : MeasurableSet {v : Fin (d' + 1) → ℝ | ∀ j, v j ≤ (m k : ℝ) * ((1 - ε) * z j)} := by
          have : {v : Fin (d' + 1) → ℝ | ∀ j, v j ≤ (m k : ℝ) * ((1 - ε) * z j)} =
              ⋂ j, (fun v : Fin (d' + 1) → ℝ => v j) ⁻¹' Set.Iic ((m k : ℝ) * ((1 - ε) * z j)) := by ext v; simp
          rw [this]; exact MeasurableSet.iInter fun j => (measurable_pi_apply j) (measurableSet_Iic_real _)
        have hB_m : MeasurableSet {v : Fin (d' + 1) → ℝ | ∀ j, v j ≤ a (m k) j * z j + b (m k) j} := by
          have : {v : Fin (d' + 1) → ℝ | ∀ j, v j ≤ a (m k) j * z j + b (m k) j} =
              ⋂ j, (fun v : Fin (d' + 1) → ℝ => v j) ⁻¹' Set.Iic (a (m k) j * z j + b (m k) j) := by ext v; simp
          rw [this]; exact MeasurableSet.iInter fun j => (measurable_pi_apply j) (measurableSet_Iic_real _)
        have hcompl : 1 - P.prob {v | ∃ j, (m k : ℝ) * ((1 - ε) * z j) < v j} =
            P.prob {v | ∀ j, v j ≤ (m k : ℝ) * ((1 - ε) * z j)} := by
          have hc : {v : Fin (d' + 1) → ℝ | ∃ j, (m k : ℝ) * ((1 - ε) * z j) < v j} =
              ({v : Fin (d' + 1) → ℝ | ∀ j, v j ≤ (m k : ℝ) * ((1 - ε) * z j)})ᶜ := by
            ext v; simp [not_le]
          rw [hc, P.prob_compl hA_m, hP1]; ring
        rw [hcompl]
        refine pow_le_pow_left₀ (P.prob_nonneg _) (P.prob_mono hA_m hB_m fun v hv j => ?_) (m k)
        have h1 : (m k : ℝ) * ((1 - ε) * z j) = (1 - ε) * (m k : ℝ) * z j := by ring
        linarith [hv j, (hk j).1]
      have hle_right : rexp (-(huslerReissExponent Γ hΓ z)) ≤ rexp (-(L z / (1 + ε))) := by
        refine le_of_tendsto_of_tendsto hmid_lim hhi_lim ?_
        filter_upwards [hsand_all] with k hk
        have hA_m : MeasurableSet {v : Fin (d' + 1) → ℝ | ∀ j, v j ≤ a (m k) j * z j + b (m k) j} := by
          have : {v : Fin (d' + 1) → ℝ | ∀ j, v j ≤ a (m k) j * z j + b (m k) j} =
              ⋂ j, (fun v : Fin (d' + 1) → ℝ => v j) ⁻¹' Set.Iic (a (m k) j * z j + b (m k) j) := by ext v; simp
          rw [this]; exact MeasurableSet.iInter fun j => (measurable_pi_apply j) (measurableSet_Iic_real _)
        have hB_m : MeasurableSet {v : Fin (d' + 1) → ℝ | ∀ j, v j ≤ (m k : ℝ) * ((1 + ε) * z j)} := by
          have : {v : Fin (d' + 1) → ℝ | ∀ j, v j ≤ (m k : ℝ) * ((1 + ε) * z j)} =
              ⋂ j, (fun v : Fin (d' + 1) → ℝ => v j) ⁻¹' Set.Iic ((m k : ℝ) * ((1 + ε) * z j)) := by ext v; simp
          rw [this]; exact MeasurableSet.iInter fun j => (measurable_pi_apply j) (measurableSet_Iic_real _)
        have hcompl : 1 - P.prob {v | ∃ j, (m k : ℝ) * ((1 + ε) * z j) < v j} =
            P.prob {v | ∀ j, v j ≤ (m k : ℝ) * ((1 + ε) * z j)} := by
          have hc : {v : Fin (d' + 1) → ℝ | ∃ j, (m k : ℝ) * ((1 + ε) * z j) < v j} =
              ({v : Fin (d' + 1) → ℝ | ∀ j, v j ≤ (m k : ℝ) * ((1 + ε) * z j)})ᶜ := by
            ext v; simp [not_le]
          rw [hc, P.prob_compl hB_m, hP1]; ring
        rw [hcompl]
        refine pow_le_pow_left₀ (P.prob_nonneg _) (P.prob_mono hA_m hB_m fun v hv j => ?_) (m k)
        have h1 : (m k : ℝ) * ((1 + ε) * z j) = (1 + ε) * (m k : ℝ) * z j := by ring
        linarith [hv j, (hk j).2]
      constructor
      · by_contra hgt; push_neg at hgt
        exact not_lt.mpr hle_right (rexp_strictMono (by linarith))
      · by_contra hgt; push_neg at hgt
        exact not_lt.mpr hle_left (rexp_strictMono (by linarith))
    -- Let ε = 1 / (k + 3) → 0+!
    have ht1 : Tendsto (fun k : ℕ => L z / (1 + 1 / ((k : ℝ) + 3))) atTop (𝓝 (L z)) := by
      have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 3)) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.div ((tendsto_const_nhds (x := (1 : ℝ))).add h0) (by norm_num)
    have ht2 : Tendsto (fun k : ℕ => L z / (1 - 1 / ((k : ℝ) + 3))) atTop (𝓝 (L z)) := by
      have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 3)) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.div ((tendsto_const_nhds (x := (1 : ℝ))).sub h0) (by norm_num)
    have h1 := le_of_tendsto ht1 (Eventually.of_forall fun k =>
      (hbound_eps (1 / ((k : ℝ) + 3)) (by positivity) (by
        rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith [Nat.cast_nonneg (α := ℝ) k])).1)
    have h2 := ge_of_tendsto ht2 (Eventually.of_forall fun k =>
      (hbound_eps (1 / ((k : ℝ) + 3)) (by positivity) (by
        rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith [Nat.cast_nonneg (α := ℝ) k])).2)
    linarith

end HuslerReissDefinitions

/-! ### Section 5A: Spectral Laws `nu0`, `nu1`, Gaussian Tilting & General Tail Exponent `tailExp` -/

section SpectralLawsAndTilting

lemma measurable_div_const_real {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf : Measurable f) (c : ℝ) : Measurable (fun ω => f ω / c) := by
  have heq : (fun ω => f ω / c) = fun ω => (1 / c) * f ω := by ext ω; ring
  rw [heq]
  exact measurable_const_mul_real (1 / c) hf

lemma measurable_finset_sup'_real {Ω ι : Type*} [MeasurableSpace Ω] (S : Finset ι) (hS : S.Nonempty)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ S, Measurable (f i)) :
    Measurable (fun ω => S.sup' hS (fun i => f i ω)) := by
  rw [measurable_real_iff]
  intro c
  have h : {ω | c < S.sup' hS (fun i => f i ω)} = ⋃ i ∈ S, {ω | c < f i ω} := by
    ext ω; simp [Finset.lt_sup'_iff]
  rw [h]
  exact MeasurableSet.biUnion S.countable_toSet fun i hi => measurable_real_iff.mp (hf i hi) c

/-- Coordinate marginal of `stdNormalPi N` at any coordinate `k` is `stdNormal`. -/
lemma stdNormalPi_coord (N : ℕ) (k : Fin N) :
    SubProbEq ((stdNormalPi N).map (fun z : Fin N → ℝ => z k) (measurable_pi_apply k)) stdNormal := by
  refine SubProbMeasure.ext_of_Iic ?_ fun c => ?_
  · exact (stdNormalPi_univ N).trans stdNormal_univ.symm
  · change (stdNormalPi N).prob {z : Fin N → ℝ | z k ∈ Set.Iic c} = stdNormal.prob (Set.Iic c)
    let s : Fin N → Set ℝ := fun i => if i = k then Set.Iic c else Set.univ
    have hs : ∀ i, MeasurableSet (s i) := fun i => by
      dsimp only [s]; split_ifs
      · exact measurableSet_Iic_real c
      · exact MeasurableSet.univ
    have hbox : {z : Fin N → ℝ | z k ∈ Set.Iic c} = {z : Fin N → ℝ | ∀ i, z i ∈ s i} := by
      ext z; simp only [Set.mem_setOf_eq, s]
      constructor
      · intro h i; split_ifs with hik
        · subst hik; exact h
        · trivial
      · intro h; simpa using h k
    rw [hbox, stdNormalPi, SubProbMeasure.iidSubProb_box stdNormal hs]
    have hprod : ∏ i : Fin N, stdNormal.prob (s i) = stdNormal.prob (Set.Iic c) := by
      have hterm : ∀ i : Fin N, stdNormal.prob (s i) = if i = k then stdNormal.prob (Set.Iic c) else 1 := fun i => by
        dsimp only [s]; split_ifs
        · rfl
        · exact stdNormal_univ
      simp_rw [hterm, Finset.prod_ite_eq']
      simp
    exact hprod

/-- Pair marginal `(Z a, Z b)` of `stdNormalPi N` for distinct `a ≠ b` is `stdNormal.prod stdNormal`. -/
lemma stdNormalPi_pair {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    SubProbEq ((stdNormalPi N).map (fun z : Fin N → ℝ => (z a, z b))
      ((measurable_pi_apply a).prodMk (measurable_pi_apply b)))
      (stdNormal.prod stdNormal) := by
  refine SubProbMeasure.ext_of_prod fun A hA B hB => ?_
  change (stdNormalPi N).prob ((fun z : Fin N → ℝ => (z a, z b)) ⁻¹' (A ×ˢ B)) =
    (stdNormal.prod stdNormal).prob (A ×ˢ B)
  let s : Fin N → Set ℝ := fun i => if i = a then A else if i = b then B else Set.univ
  have hs : ∀ i, MeasurableSet (s i) := fun i => by
    dsimp only [s]; split_ifs
    · exact hA
    · exact hB
    · exact MeasurableSet.univ
  have hpre : (fun z : Fin N → ℝ => (z a, z b)) ⁻¹' (A ×ˢ B) = {z | ∀ i, z i ∈ s i} := by
    ext z; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_setOf_eq, s]
    constructor
    · rintro ⟨ha, hb⟩ i; split_ifs with h1 h2
      · subst h1; exact ha
      · subst h2; exact hb
      · trivial
    · intro h
      have h1 := h a; simp only [↓reduceIte] at h1
      have h2 := h b; simp only [hab.symm, ↓reduceIte] at h2
      exact ⟨h1, h2⟩
  rw [hpre, stdNormalPi, SubProbMeasure.iidSubProb_box stdNormal hs,
    SubProbMeasure.prod_rect stdNormal stdNormal hA hB]
  have hterm : ∀ i : Fin N, stdNormal.prob (s i) =
      (if i = a then stdNormal.prob A else 1) * (if i = b then stdNormal.prob B else 1) := fun i => by
    dsimp only [s]
    by_cases h1 : i = a
    · subst h1; simp [hab]
    · by_cases h2 : i = b
      · subst h2; simp [hab.symm]
      · simp [h1, h2, stdNormal_univ]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

/-- Ties `{Z a - Z b = c}` (`a ≠ b`) have probability `0` under `stdNormalPi N`. -/
lemma stdNormalPi_diff_eq_zero {N : ℕ} {a b : Fin N} (hab : a ≠ b) (c : ℝ) :
    (stdNormalPi N).prob {z : Fin N → ℝ | z a - z b = c} = 0 := by
  have hE_m : MeasurableSet {p : ℝ × ℝ | p.1 - p.2 = c} :=
    (measurable_sub_real measurable_fst measurable_snd) (measurableSet_singleton_real c)
  have h1 := stdNormalPi_pair hab {p : ℝ × ℝ | p.1 - p.2 = c} hE_m
  change (stdNormalPi N).prob {z : Fin N → ℝ | z a - z b = c} =
    (stdNormal.prod stdNormal).prob {p : ℝ × ℝ | p.1 - p.2 = c} at h1
  rw [h1]
  change stdNormal.expect (fun x => stdNormal.prob {y : ℝ | x - y = c}) = 0
  have hslice : ∀ x : ℝ, stdNormal.prob {y : ℝ | x - y = c} = 0 := fun x => by
    have hset : {y : ℝ | x - y = c} = {x - c} := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [hset, stdNormal_singleton]
  rw [stdNormal.expect_congr hslice]
  simpa using stdNormal.expect_const (c := 0) le_rfl zero_le_one

/-- Standard unit-mean log-normal law `W = exp(Z - 1/2)` with `Z ~ N(0, 1)`. -/
noncomputable def logNormal1 : SubProbMeasure ℝ :=
  stdNormal.map (fun x : ℝ => rexp (x - 1 / 2))
    (measurable_of_continuous_real (rexp_continuous.comp (continuous_id.sub continuous_const)))

lemma logNormal1_univ : logNormal1.prob Set.univ = 1 :=
  stdNormal_univ

/-- Baseline isotropic Hüsler–Reiss spectral law `ν₀ = (exp(Z₁ - 1/2), ..., exp(Z_d - 1/2))`. -/
noncomputable def nu0 (d : ℕ) : SubProbMeasure (Fin d → ℝ) :=
  (stdNormalPi d).map (fun z j => rexp (z j - 1 / 2))
    (measurable_pi_iff.mpr fun j =>
      (measurable_of_continuous_real (rexp_continuous.comp (continuous_id.sub continuous_const))).comp
        (measurable_pi_apply j))

lemma nu0_univ (d : ℕ) : (nu0 d).prob Set.univ = 1 :=
  stdNormalPi_univ d

lemma nu0_marginal (d : ℕ) (j : Fin d) :
    SubProbEq ((nu0 d).map (fun w => w j) (measurable_pi_apply j)) logNormal1 := by
  let g : ℝ → ℝ := fun x => rexp (x - 1 / 2)
  have hg : Measurable g :=
    measurable_of_continuous_real (rexp_continuous.comp (continuous_id.sub continuous_const))
  refine (SubProbMeasure.map_comp (stdNormalPi d) _ (measurable_pi_apply j)).trans ?_
  refine (SubProbMeasure.map_congr (stdNormalPi d) _ (hg.comp (measurable_pi_apply j)) fun z => rfl).trans ?_
  exact (SubProbMeasure.map_comp (stdNormalPi d) (measurable_pi_apply j) hg).symm.trans
    ((stdNormalPi_coord d j).map hg)

/-- Asymmetric spectral map `ℝ^{d+1} → ℝ^d` replacing coordinate `1` by `max(Z₁, Z_d)` if `Z₀ ≥ 0`
and `min(Z₁, Z_d)` if `Z₀ < 0`, then applying `x ↦ exp(x - 1/2)` coordinatewise. -/
noncomputable def asymMap {d : ℕ} (hd : 2 ≤ d) (z : Fin (d + 1) → ℝ) : Fin d → ℝ :=
  fun j => rexp ((if j = ⟨1, by omega⟩ then
      (if 0 ≤ z ⟨0, by omega⟩ then max (z ⟨1, by omega⟩) (z ⟨d, by omega⟩)
       else min (z ⟨1, by omega⟩) (z ⟨d, by omega⟩))
    else z ⟨j.val, by omega⟩) - 1 / 2)

lemma measurable_asymMap {d : ℕ} (hd : 2 ≤ d) : Measurable (asymMap hd) := by
  rw [measurable_pi_iff]
  intro j
  have h1 : Measurable (fun x : ℝ => rexp (x - 1 / 2)) :=
    measurable_of_continuous_real (rexp_continuous.comp (continuous_id.sub continuous_const))
  refine h1.comp ?_
  by_cases hj : j = ⟨1, by omega⟩
  · have heq : (fun z : Fin (d + 1) → ℝ =>
        if j = ⟨1, by omega⟩ then
          (if 0 ≤ z ⟨0, by omega⟩ then max (z ⟨1, by omega⟩) (z ⟨d, by omega⟩)
           else min (z ⟨1, by omega⟩) (z ⟨d, by omega⟩))
        else z ⟨j.val, by omega⟩) =
        fun z => if z ∈ {w : Fin (d + 1) → ℝ | 0 ≤ w ⟨0, by omega⟩} then
          max (z ⟨1, by omega⟩) (z ⟨d, by omega⟩)
        else min (z ⟨1, by omega⟩) (z ⟨d, by omega⟩) := by
      ext z; simp [hj]
    rw [heq]
    have hset : MeasurableSet {w : Fin (d + 1) → ℝ | 0 ≤ w ⟨0, by omega⟩} := by
      change MeasurableSet ((fun w : Fin (d + 1) → ℝ => w ⟨0, by omega⟩) ⁻¹' Set.Ici 0)
      exact (measurable_pi_apply (⟨0, by omega⟩ : Fin (d + 1))) (measurableSet_Ici_real 0)
    exact measurable_ite_real hset
      (measurable_max_real (measurable_pi_apply (⟨1, by omega⟩ : Fin (d + 1)))
        (measurable_pi_apply (⟨d, by omega⟩ : Fin (d + 1))))
      (measurable_min_real (measurable_pi_apply (⟨1, by omega⟩ : Fin (d + 1)))
        (measurable_pi_apply (⟨d, by omega⟩ : Fin (d + 1))))
  · have heq : (fun z : Fin (d + 1) → ℝ =>
        if j = ⟨1, by omega⟩ then
          (if 0 ≤ z ⟨0, by omega⟩ then max (z ⟨1, by omega⟩) (z ⟨d, by omega⟩)
           else min (z ⟨1, by omega⟩) (z ⟨d, by omega⟩))
        else z ⟨j.val, by omega⟩) = fun z => z ⟨j.val, by omega⟩ := by
      ext z; simp [hj]
    rw [heq]
    exact measurable_pi_apply (⟨j.val, by omega⟩ : Fin (d + 1))

/-- Asymmetric spectral law `ν₁` on `ℝ^d` (`d ≥ 2`) with EXACT `logNormal1` univariate marginals. -/
noncomputable def nu1 {d : ℕ} (hd : 2 ≤ d) : SubProbMeasure (Fin d → ℝ) :=
  (stdNormalPi (d + 1)).map (asymMap hd) (measurable_asymMap hd)

lemma nu1_univ {d : ℕ} (hd : 2 ≤ d) : (nu1 hd).prob Set.univ = 1 :=
  stdNormalPi_univ (d + 1)

lemma nu1_marginal {d : ℕ} (hd : 2 ≤ d) (j : Fin d) :
    SubProbEq ((nu1 hd).map (fun w => w j) (measurable_pi_apply j)) logNormal1 := by
  let g : ℝ → ℝ := fun x => rexp (x - 1 / 2)
  have hg : Measurable g :=
    measurable_of_continuous_real (rexp_continuous.comp (continuous_id.sub continuous_const))
  by_cases hj : j = ⟨1, by omega⟩
  · -- Coordinate 1: Y₁ = if 0 ≤ Z₀ then max Z₁ Z_d else min Z₁ Z_d has EXACT stdNormal law!
    let k₀ : Fin (d + 1) := ⟨0, by omega⟩
    let k₁ : Fin (d + 1) := ⟨1, by omega⟩
    let kd : Fin (d + 1) := ⟨d, by omega⟩
    have h01 : k₀ ≠ k₁ := Fin.ne_of_val_ne (by simp [k₀, k₁])
    have h0d : k₀ ≠ kd := Fin.ne_of_val_ne (by simp [k₀, kd]; omega)
    have h1d : k₁ ≠ kd := Fin.ne_of_val_ne (by simp [k₁, kd]; omega)
    let Y1 : (Fin (d + 1) → ℝ) → ℝ := fun z =>
      if 0 ≤ z k₀ then max (z k₁) (z kd) else min (z k₁) (z kd)
    have hY1_m : Measurable Y1 := by
      have hset : MeasurableSet {w : Fin (d + 1) → ℝ | 0 ≤ w k₀} := by
        change MeasurableSet ((fun w : Fin (d + 1) → ℝ => w k₀) ⁻¹' Set.Ici 0)
        exact (measurable_pi_apply k₀) (measurableSet_Ici_real 0)
      exact measurable_ite_real hset
        (measurable_max_real (measurable_pi_apply k₁) (measurable_pi_apply kd))
        (measurable_min_real (measurable_pi_apply k₁) (measurable_pi_apply kd))
    have hY1_std : SubProbEq ((stdNormalPi (d + 1)).map Y1 hY1_m) stdNormal := by
      refine SubProbMeasure.ext_of_Iic ?_ fun c => ?_
      · exact (stdNormalPi_univ (d + 1)).trans stdNormal_univ.symm
      · change (stdNormalPi (d + 1)).prob {z | Y1 z ≤ c} = stdNormal.prob (Set.Iic c)
        let A : Set (Fin (d + 1) → ℝ) := {z | 0 ≤ z k₀ ∧ z k₁ ≤ c ∧ z kd ≤ c}
        let B₁ : Set (Fin (d + 1) → ℝ) := {z | z k₀ < 0 ∧ z k₁ ≤ c}
        let B₂ : Set (Fin (d + 1) → ℝ) := {z | z k₀ < 0 ∧ c < z k₁ ∧ z kd ≤ c}
        have hboxA : A = {z | ∀ k : Fin (d + 1), z k ∈
            (if k = k₀ then Set.Ici 0 else if k = k₁ then Set.Iic c else if k = kd then Set.Iic c else Set.univ)} := by
          ext z; simp only [A, Set.mem_setOf_eq]
          constructor
          · rintro ⟨h0, h1, hd'⟩ k; split_ifs with e0 e1 ed
            · subst e0; exact h0
            · subst e1; exact h1
            · subst ed; exact hd'
            · trivial
          · intro h
            have h0 := h k₀; simp only [↓reduceIte] at h0
            have h1 := h k₁; simp only [h01.symm, ↓reduceIte] at h1
            have hd' := h kd; simp only [h0d.symm, h1d.symm, ↓reduceIte] at hd'
            exact ⟨h0, h1, hd'⟩
        have hboxB1 : B₁ = {z | ∀ k : Fin (d + 1), z k ∈
            (if k = k₀ then Set.Iio 0 else if k = k₁ then Set.Iic c else Set.univ)} := by
          ext z; simp only [B₁, Set.mem_setOf_eq]
          constructor
          · rintro ⟨h0, h1⟩ k; split_ifs with e0 e1
            · subst e0; exact h0
            · subst e1; exact h1
            · trivial
          · intro h
            have h0 := h k₀; simp only [↓reduceIte] at h0
            have h1 := h k₁; simp only [h01.symm, ↓reduceIte] at h1
            exact ⟨h0, h1⟩
        have hboxB2 : B₂ = {z | ∀ k : Fin (d + 1), z k ∈
            (if k = k₀ then Set.Iio 0 else if k = k₁ then Set.Ioi c else if k = kd then Set.Iic c else Set.univ)} := by
          ext z; simp only [B₂, Set.mem_setOf_eq]
          constructor
          · rintro ⟨h0, h1, hd'⟩ k; split_ifs with e0 e1 ed
            · subst e0; exact h0
            · subst e1; exact h1
            · subst ed; exact hd'
            · trivial
          · intro h
            have h0 := h k₀; simp only [↓reduceIte] at h0
            have h1 := h k₁; simp only [h01.symm, ↓reduceIte] at h1
            have hd' := h kd; simp only [h0d.symm, h1d.symm, ↓reduceIte] at hd'
            exact ⟨h0, h1, hd'⟩
        have hA_m : MeasurableSet A := by
          rw [hboxA]
          have : {z : Fin (d + 1) → ℝ | ∀ k, z k ∈
              (if k = k₀ then Set.Ici 0 else if k = k₁ then Set.Iic c else if k = kd then Set.Iic c else Set.univ)} =
              ⋂ k, (fun z : Fin (d + 1) → ℝ => z k) ⁻¹'
                (if k = k₀ then Set.Ici 0 else if k = k₁ then Set.Iic c else if k = kd then Set.Iic c else Set.univ) := by
            ext z; simp
          rw [this]
          refine MeasurableSet.iInter fun k => (measurable_pi_apply k) ?_
          split_ifs
          · exact measurableSet_Ici_real 0
          · exact measurableSet_Iic_real c
          · exact measurableSet_Iic_real c
          · exact MeasurableSet.univ
        have hB1_m : MeasurableSet B₁ := by
          rw [hboxB1]
          have : {z : Fin (d + 1) → ℝ | ∀ k, z k ∈
              (if k = k₀ then Set.Iio 0 else if k = k₁ then Set.Iic c else Set.univ)} =
              ⋂ k, (fun z : Fin (d + 1) → ℝ => z k) ⁻¹'
                (if k = k₀ then Set.Iio 0 else if k = k₁ then Set.Iic c else Set.univ) := by
            ext z; simp
          rw [this]
          refine MeasurableSet.iInter fun k => (measurable_pi_apply k) ?_
          split_ifs
          · exact measurableSet_Iio_real 0
          · exact measurableSet_Iic_real c
          · exact MeasurableSet.univ
        have hB2_m : MeasurableSet B₂ := by
          rw [hboxB2]
          have : {z : Fin (d + 1) → ℝ | ∀ k, z k ∈
              (if k = k₀ then Set.Iio 0 else if k = k₁ then Set.Ioi c else if k = kd then Set.Iic c else Set.univ)} =
              ⋂ k, (fun z : Fin (d + 1) → ℝ => z k) ⁻¹'
                (if k = k₀ then Set.Iio 0 else if k = k₁ then Set.Ioi c else if k = kd then Set.Iic c else Set.univ) := by
            ext z; simp
          rw [this]
          refine MeasurableSet.iInter fun k => (measurable_pi_apply k) ?_
          split_ifs
          · exact measurableSet_Iio_real 0
          · exact measurableSet_Ioi_real c
          · exact measurableSet_Iic_real c
          · exact MeasurableSet.univ
        have hunion : {z : Fin (d + 1) → ℝ | Y1 z ≤ c} = A ∪ (B₁ ∪ B₂) := by
          ext z; simp only [Set.mem_setOf_eq, Set.mem_union, Y1, A, B₁, B₂]
          by_cases h0 : 0 ≤ z k₀
          · simp only [h0, ↓reduceIte, max_le_iff, not_lt.mpr h0, false_and, or_false, true_and]
          · have hlt : z k₀ < 0 := lt_of_not_ge h0
            simp only [h0, ↓reduceIte, min_le_iff, hlt, false_and, false_or, true_and]
            by_cases h1 : z k₁ ≤ c
            · simp [h1]
            · simp [h1, lt_of_not_ge h1]
        have hdisj1 : Disjoint A (B₁ ∪ B₂) := by
          rw [Set.disjoint_left]; rintro z ⟨h0, _, _⟩ (⟨hlt, _⟩ | ⟨hlt, _, _⟩) <;> linarith
        have hdisj2 : Disjoint B₁ B₂ := by
          rw [Set.disjoint_left]; rintro z ⟨_, h1⟩ ⟨_, h2, _⟩; linarith
        rw [hunion, (stdNormalPi (d + 1)).prob_union hA_m (hB1_m.union hB2_m) hdisj1,
          (stdNormalPi (d + 1)).prob_union hB1_m hB2_m hdisj2]
        have hpA : (stdNormalPi (d + 1)).prob A = (1 / 2) * (normalCDF c) ^ 2 := by
          rw [hboxA, stdNormalPi, SubProbMeasure.iidSubProb_box stdNormal (fun k => by
            split_ifs
            · exact measurableSet_Ici_real 0
            · exact measurableSet_Iic_real c
            · exact measurableSet_Iic_real c
            · exact MeasurableSet.univ)]
          have hterm : ∀ k : Fin (d + 1), stdNormal.prob
              (if k = k₀ then Set.Ici 0 else if k = k₁ then Set.Iic c else if k = kd then Set.Iic c else Set.univ) =
              (if k = k₀ then 1 / 2 else 1) * (if k = k₁ then normalCDF c else 1) *
              (if k = kd then normalCDF c else 1) := fun k => by
            by_cases e0 : k = k₀
            · subst e0; simp [h01, h0d, stdNormal, probMeasureOfCDF_Ici, normalCDF_zero]; norm_num
            · by_cases e1 : k = k₁
              · subst e1; simp [h01.symm, h1d, stdNormal_Iic]
              · by_cases ed : k = kd
                · subst ed; simp [h0d.symm, h1d.symm, stdNormal_Iic]
                · simp [e0, e1, ed, stdNormal_univ]
          simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq']
          simp [sq]; ring
        have hpB1 : (stdNormalPi (d + 1)).prob B₁ = (1 / 2) * normalCDF c := by
          rw [hboxB1, stdNormalPi, SubProbMeasure.iidSubProb_box stdNormal (fun k => by
            split_ifs
            · exact measurableSet_Iio_real 0
            · exact measurableSet_Iic_real c
            · exact MeasurableSet.univ)]
          have hterm : ∀ k : Fin (d + 1), stdNormal.prob
              (if k = k₀ then Set.Iio 0 else if k = k₁ then Set.Iic c else Set.univ) =
              (if k = k₀ then 1 / 2 else 1) * (if k = k₁ then normalCDF c else 1) := fun k => by
            by_cases e0 : k = k₀
            · subst e0; simp [h01, stdNormal, probMeasureOfCDF_Iio, normalCDF_zero]
            · by_cases e1 : k = k₁
              · subst e1; simp [h01.symm, stdNormal_Iic]
              · simp [e0, e1, stdNormal_univ]
          simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq']
          simp
        have hpB2 : (stdNormalPi (d + 1)).prob B₂ = (1 / 2) * (1 - normalCDF c) * normalCDF c := by
          rw [hboxB2, stdNormalPi, SubProbMeasure.iidSubProb_box stdNormal (fun k => by
            split_ifs
            · exact measurableSet_Iio_real 0
            · exact measurableSet_Ioi_real c
            · exact measurableSet_Iic_real c
            · exact MeasurableSet.univ)]
          have hterm : ∀ k : Fin (d + 1), stdNormal.prob
              (if k = k₀ then Set.Iio 0 else if k = k₁ then Set.Ioi c else if k = kd then Set.Iic c else Set.univ) =
              (if k = k₀ then 1 / 2 else 1) * (if k = k₁ then 1 - normalCDF c else 1) *
              (if k = kd then normalCDF c else 1) := fun k => by
            by_cases e0 : k = k₀
            · subst e0; simp [h01, h0d, stdNormal, probMeasureOfCDF_Iio, normalCDF_zero]
            · by_cases e1 : k = k₁
              · subst e1; simp [h01.symm, h1d, stdNormal_Ioi]
              · by_cases ed : k = kd
                · subst ed; simp [h0d.symm, h1d.symm, stdNormal_Iic]
                · simp [e0, e1, ed, stdNormal_univ]
          simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq']
          simp
        rw [hpA, hpB1, hpB2, stdNormal_Iic]
        ring
    refine (SubProbMeasure.map_comp (stdNormalPi (d + 1)) (measurable_asymMap hd) (measurable_pi_apply j)).trans ?_
    refine (SubProbMeasure.map_congr (stdNormalPi (d + 1)) _ (hg.comp hY1_m) fun z => by
      simp [Function.comp_apply, asymMap, hj, g, Y1, k₀, k₁, kd]).trans ?_
    exact (SubProbMeasure.map_comp (stdNormalPi (d + 1)) hY1_m hg).symm.trans (hY1_std.map hg)
  · -- Coordinate j ≠ 1: directly g (z j)!
    let kj : Fin (d + 1) := ⟨j.val, by omega⟩
    refine (SubProbMeasure.map_comp (stdNormalPi (d + 1)) (measurable_asymMap hd) (measurable_pi_apply j)).trans ?_
    refine (SubProbMeasure.map_congr (stdNormalPi (d + 1)) _ (hg.comp (measurable_pi_apply kj)) fun z => by
      simp [Function.comp_apply, asymMap, hj, g, kj]).trans ?_
    exact (SubProbMeasure.map_comp (stdNormalPi (d + 1)) (measurable_pi_apply kj) hg).symm.trans
      ((stdNormalPi_coord (d + 1) kj).map hg)

/-! #### 1D Gaussian Tilting Lemma (`stdNormal_tilted_expect_tendsto`) -/

/-- Smooth-ramp compact cutoff equal to `1` on `[-R, R]` and `0` for `|x| ≥ R + 1`. -/
private noncomputable def cutoff1D (R x : ℝ) : ℝ :=
  min 1 (max 0 (R + 1 - |x|))

private lemma cutoff1D_continuous (R : ℝ) : Continuous (cutoff1D R) :=
  continuous_const.min (continuous_const.max (continuous_const.sub continuous_abs))

private lemma cutoff1D_nonneg (R x : ℝ) : 0 ≤ cutoff1D R x :=
  le_min zero_le_one (le_max_left _ _)

private lemma cutoff1D_le_one (R x : ℝ) : cutoff1D R x ≤ 1 :=
  min_le_left _ _

private lemma cutoff1D_eq_one {R x : ℝ} (hx : |x| ≤ R) : cutoff1D R x = 1 := by
  unfold cutoff1D
  have h1 : 1 ≤ R + 1 - |x| := by linarith
  rw [max_eq_right (le_trans zero_le_one h1), min_eq_left h1]

private lemma cutoff1D_eq_zero {R x : ℝ} (hx : R + 1 ≤ |x|) : cutoff1D R x = 0 := by
  unfold cutoff1D
  have h0 : R + 1 - |x| ≤ 0 := by linarith
  rw [max_eq_left h0, min_eq_right zero_le_one]

private lemma cutoff1D_mono {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (x : ℝ) : cutoff1D R₁ x ≤ cutoff1D R₂ x :=
  min_le_min_left 1 (max_le_max_left 0 (by linarith))

private lemma rexp_mul_gaussWeight (x : ℝ) :
    rexp (x - 1 / 2) * gaussWeight x = gaussWeight (x - 1) := by
  unfold gaussWeight
  rw [← rexp_add]
  congr 1; ring

/-- Uniform tail bound for `t * E[(1 - cutoff1D R X) * min 1 (exp(X - 1/2) / (t * c))]`. -/
private lemma stdNormal_tilted_tail_le {R c t : ℝ} (hR : 2 ≤ R) (hc : 0 < c) (ht : 0 < t) :
    t * stdNormal.expect (fun x => (1 - cutoff1D R x) * min 1 (rexp (x - 1 / 2) / (t * c))) ≤
      (1 / c) * (normalCDF (-(R - 1)) + (1 - normalCDF (R - 1))) := by
  let h : ℝ → ℝ := fun x => (1 - cutoff1D R x) * min 1 (rexp (x - 1 / 2) / (t * c))
  have hh_cont : Continuous h :=
    (continuous_const.sub (cutoff1D_continuous R)).mul
      (continuous_const.min ((rexp_continuous.comp (continuous_id.sub continuous_const)).div_const (t * c)))
  have hh0 : ∀ x, 0 ≤ h x := fun x =>
    mul_nonneg (sub_nonneg.mpr (cutoff1D_le_one R x))
      (le_min zero_le_one (div_nonneg (rexp_pos _).le (mul_pos ht hc).le))
  have hh1 : ∀ x, h x ≤ 1 := fun x =>
    mul_le_one₀ (by linarith [cutoff1D_nonneg R x]) (le_min zero_le_one (div_nonneg (rexp_pos _).le (mul_pos ht hc).le))
      (min_le_left _ _)
  let fK : ℕ → ℝ → ℝ := fun K x => cutoff1D (R + 1 + (K : ℝ)) x * h x
  have hfK_cont : ∀ K, Continuous (fK K) := fun K => (cutoff1D_continuous _).mul hh_cont
  have hfK_mono : ∀ x, Monotone (fun K => fK K x) := fun x i j hij =>
    mul_le_mul_of_nonneg_right (cutoff1D_mono (by linarith [Nat.cast_le (α := ℝ).mpr hij]) x) (hh0 x)
  have hfK_lim : ∀ x, Tendsto (fun K => fK K x) atTop (𝓝 (h x)) := fun x => by
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt |x|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop K₀] with K hK
    have hle : |x| ≤ R + 1 + (K : ℝ) := by
      have : |x| < (K : ℝ) := lt_of_lt_of_le hK₀ (by exact_mod_cast hK)
      linarith
    simp [fK, cutoff1D_eq_one hle]
  have hmct := stdNormal.expect_mct (fun K => measurable_of_continuous_real (hfK_cont K))
    (measurable_of_continuous_real hh_cont) hfK_mono hfK_lim
  refine le_of_tendsto (hmct.const_mul t) (Eventually.of_forall fun K => ?_)
  let M : ℝ := R + 2 + (K : ℝ)
  have hM_pos : 0 < M := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hM_le : -M ≤ M := by linarith
  have hsupp : ∀ x, M ≤ |x| → fK K x = 0 := fun x hx => by
    simp only [fK, cutoff1D_eq_zero (R := R + 1 + (K : ℝ)) (by linarith : R + 1 + (K : ℝ) + 1 ≤ |x|), zero_mul]
  rw [stdNormal_expect_continuous hM_pos (hfK_cont K)
    (fun x => mul_nonneg (cutoff1D_nonneg _ x) (hh0 x))
    (fun x => mul_le_one₀ (cutoff1D_le_one _ x) (hh0 x) (hh1 x)) hsupp]
  rw [← riemannInt_const_mul t hM_le ((hfK_cont K).mul gaussWeight_continuous |>.div_const gaussZ).continuousOn]
  have hdom_cont : Continuous (fun x => (1 / c) * ((1 - cutoff1D R x) * gaussWeight (x - 1) / gaussZ)) :=
    continuous_const.mul
      (((continuous_const.sub (cutoff1D_continuous R)).mul
        (gaussWeight_continuous.comp (continuous_id.sub continuous_const))).div_const gaussZ)
  have hstep1 : riemannInt (fun x => t * (fK K x * gaussWeight x / gaussZ)) (-M) M ≤
      riemannInt (fun x => (1 / c) * ((1 - cutoff1D R x) * gaussWeight (x - 1) / gaussZ)) (-M) M := by
    refine riemannInt_mono hM_le
      (continuous_const.mul (((hfK_cont K).mul gaussWeight_continuous).div_const gaussZ)).continuousOn
      hdom_cont.continuousOn fun x _ => ?_
    have h1 : fK K x ≤ (1 - cutoff1D R x) * (rexp (x - 1 / 2) / (t * c)) := by
      have hcut : fK K x ≤ h x := by
        simpa [fK] using mul_le_mul_of_nonneg_right (cutoff1D_le_one (R + 1 + (K : ℝ)) x) (hh0 x)
      refine le_trans hcut ?_
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr (cutoff1D_le_one R x))
    have h2 : t * (fK K x * gaussWeight x / gaussZ) ≤
        t * (((1 - cutoff1D R x) * (rexp (x - 1 / 2) / (t * c))) * gaussWeight x / gaussZ) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (gaussWeight_pos x).le) gaussZ_pos.le) ht.le
    have h3 : t * (((1 - cutoff1D R x) * (rexp (x - 1 / 2) / (t * c))) * gaussWeight x / gaussZ) =
        (1 / c) * ((1 - cutoff1D R x) * gaussWeight (x - 1) / gaussZ) := by
      rw [← rexp_mul_gaussWeight x]
      field_simp [ht.ne', hc.ne', gaussZ_pos.ne']
    linarith
  refine le_trans hstep1 ?_
  have hsub_cont : ContinuousOn (fun x => (1 - cutoff1D R x) * gaussWeight (x - 1) / gaussZ) (Set.Icc (-M) M) :=
    (((continuous_const.sub (cutoff1D_continuous R)).mul
      (gaussWeight_continuous.comp (continuous_id.sub continuous_const))).div_const gaussZ).continuousOn
  rw [riemannInt_const_mul (f := fun x => (1 - cutoff1D R x) * gaussWeight (x - 1) / gaussZ) (1 / c) hM_le hsub_cont]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- Translate y = x - 1!
  let F : ℝ → ℝ := fun y => (1 - cutoff1D R (y + 1)) * gaussWeight y / gaussZ
  have hF_cont : Continuous F :=
    (((continuous_const.sub ((cutoff1D_continuous R).comp (continuous_id.add continuous_const))).mul
      gaussWeight_continuous).div_const gaussZ)
  have htr : riemannInt (fun x => (1 - cutoff1D R x) * gaussWeight (x - 1) / gaussZ) (-M) M =
      riemannInt F (-M - 1) (M - 1) := by
    have h := riemannInt_translate F (-M - 1) (M - 1) 1
    have h1 : -M - 1 + 1 = -M := by ring
    have h2 : M - 1 + 1 = M := by ring
    have h3 : (fun x => F (x - 1)) = fun x => (1 - cutoff1D R x) * gaussWeight (x - 1) / gaussZ := by
      ext x; simp [F]
    rwa [h1, h2, h3] at h
  rw [htr]
  have hle1 : -M - 1 ≤ -(R - 1) := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hle2 : -(R - 1) ≤ R - 1 := by linarith
  have hle3 : R - 1 ≤ M - 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
  rw [← riemannInt_split hle1 (le_trans hle2 hle3) hF_cont.continuousOn,
    ← riemannInt_split hle2 hle3 hF_cont.continuousOn]
  have hmid : riemannInt F (-(R - 1)) (R - 1) = 0 := by
    refine riemannInt_eq_zero_of_eq_zero hle2 fun y hy => ?_
    have habs : |y + 1| ≤ R := by
      rw [abs_le]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    simp [F, cutoff1D_eq_one habs]
  have hleft : riemannInt F (-M - 1) (-(R - 1)) ≤ normalCDF (-(R - 1)) := by
    have hdom : riemannInt F (-M - 1) (-(R - 1)) ≤
        riemannInt (fun y => gaussWeight y / gaussZ) (-M - 1) (-(R - 1)) := by
      refine riemannInt_mono hle1 hF_cont.continuousOn (gaussWeight_continuous.div_const gaussZ).continuousOn fun y _ => ?_
      have hle : (1 - cutoff1D R (y + 1)) * gaussWeight y ≤ 1 * gaussWeight y :=
        mul_le_mul_of_nonneg_right (by linarith [cutoff1D_nonneg R (y + 1)]) (gaussWeight_pos y).le
      rw [one_mul] at hle
      exact div_le_div_of_nonneg_right hle gaussZ_pos.le
    have hval : riemannInt (fun y => gaussWeight y / gaussZ) (-M - 1) (-(R - 1)) =
        normalCDF (-(R - 1)) - normalCDF (-M - 1) := by
      rw [normalCDF_sub hle1, show (fun y => gaussWeight y / gaussZ) = fun y => (1 / gaussZ) * gaussWeight y by
        ext y; ring, riemannInt_const_mul (1 / gaussZ) hle1 gaussWeight_continuous.continuousOn]
      ring
    linarith [normalCDF_pos (-M - 1)]
  have hright : riemannInt F (R - 1) (M - 1) ≤ 1 - normalCDF (R - 1) := by
    have hdom : riemannInt F (R - 1) (M - 1) ≤
        riemannInt (fun y => gaussWeight y / gaussZ) (R - 1) (M - 1) := by
      refine riemannInt_mono hle3 hF_cont.continuousOn (gaussWeight_continuous.div_const gaussZ).continuousOn fun y _ => ?_
      have hle : (1 - cutoff1D R (y + 1)) * gaussWeight y ≤ 1 * gaussWeight y :=
        mul_le_mul_of_nonneg_right (by linarith [cutoff1D_nonneg R (y + 1)]) (gaussWeight_pos y).le
      rw [one_mul] at hle
      exact div_le_div_of_nonneg_right hle gaussZ_pos.le
    have hval : riemannInt (fun y => gaussWeight y / gaussZ) (R - 1) (M - 1) =
        normalCDF (M - 1) - normalCDF (R - 1) := by
      rw [normalCDF_sub hle3, show (fun y => gaussWeight y / gaussZ) = fun y => (1 / gaussZ) * gaussWeight y by
        ext y; ring, riemannInt_const_mul (1 / gaussZ) hle3 gaussWeight_continuous.continuousOn]
      ring
    linarith [normalCDF_lt_one (M - 1)]
  linarith

/-- Global upper bound: for every `t > 0` and `c > 0`,
`t * E_{Z ~ N(0,1)}[min 1 (exp(Z - 1/2) / (t * c))] ≤ 1 / c`. -/
lemma logNormal1_tail_expect_le {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    t * stdNormal.expect (fun x => min 1 (rexp (x - 1 / 2) / (t * c))) ≤ 1 / c := by
  let h : ℝ → ℝ := fun x => min 1 (rexp (x - 1 / 2) / (t * c))
  have hh_cont : Continuous h :=
    continuous_const.min ((rexp_continuous.comp (continuous_id.sub continuous_const)).div_const (t * c))
  have hh0 : ∀ x, 0 ≤ h x := fun x => le_min zero_le_one (div_nonneg (rexp_pos _).le (mul_pos ht hc).le)
  have hh1 : ∀ x, h x ≤ 1 := fun x => min_le_left _ _
  let fK : ℕ → ℝ → ℝ := fun K x => cutoff1D ((K : ℝ) + 1) x * h x
  have hfK_cont : ∀ K, Continuous (fK K) := fun K => (cutoff1D_continuous _).mul hh_cont
  have hfK_mono : ∀ x, Monotone (fun K => fK K x) := fun x i j hij =>
    mul_le_mul_of_nonneg_right (cutoff1D_mono (by linarith [Nat.cast_le (α := ℝ).mpr hij]) x) (hh0 x)
  have hfK_lim : ∀ x, Tendsto (fun K => fK K x) atTop (𝓝 (h x)) := fun x => by
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt |x|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop K₀] with K hK
    have hle : |x| ≤ (K : ℝ) + 1 := by
      have : |x| < (K : ℝ) := lt_of_lt_of_le hK₀ (by exact_mod_cast hK)
      linarith
    simp [fK, cutoff1D_eq_one hle]
  have hmct := stdNormal.expect_mct (fun K => measurable_of_continuous_real (hfK_cont K))
    (measurable_of_continuous_real hh_cont) hfK_mono hfK_lim
  refine le_of_tendsto (hmct.const_mul t) (Eventually.of_forall fun K => ?_)
  let M : ℝ := (K : ℝ) + 2
  have hM_pos : 0 < M := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hM_le : -M ≤ M := by linarith
  have hsupp : ∀ x, M ≤ |x| → fK K x = 0 := fun x hx => by
    simp only [fK, cutoff1D_eq_zero (R := (K : ℝ) + 1) (by linarith : (K : ℝ) + 1 + 1 ≤ |x|), zero_mul]
  rw [stdNormal_expect_continuous hM_pos (hfK_cont K)
    (fun x => mul_nonneg (cutoff1D_nonneg _ x) (hh0 x))
    (fun x => mul_le_one₀ (cutoff1D_le_one _ x) (hh0 x) (hh1 x)) hsupp]
  rw [← riemannInt_const_mul t hM_le ((hfK_cont K).mul gaussWeight_continuous |>.div_const gaussZ).continuousOn]
  have hstep1 : riemannInt (fun x => t * (fK K x * gaussWeight x / gaussZ)) (-M) M ≤
      riemannInt (fun x => (1 / c) * (gaussWeight (x - 1) / gaussZ)) (-M) M := by
    refine riemannInt_mono hM_le
      (continuous_const.mul (((hfK_cont K).mul gaussWeight_continuous).div_const gaussZ)).continuousOn
      (continuous_const.mul ((gaussWeight_continuous.comp (continuous_id.sub continuous_const)).div_const gaussZ)).continuousOn
      fun x _ => ?_
    have h1 : fK K x ≤ rexp (x - 1 / 2) / (t * c) := by
      have hcut : fK K x ≤ h x := by
        have hm := mul_le_mul_of_nonneg_right (cutoff1D_le_one ((K : ℝ) + 1) x) (hh0 x)
        simpa [fK] using hm
      exact le_trans hcut (min_le_right _ _)
    have h2 : t * (fK K x * gaussWeight x / gaussZ) ≤
        t * ((rexp (x - 1 / 2) / (t * c)) * gaussWeight x / gaussZ) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (gaussWeight_pos x).le) gaussZ_pos.le) ht.le
    have h3 : t * ((rexp (x - 1 / 2) / (t * c)) * gaussWeight x / gaussZ) =
        (1 / c) * (gaussWeight (x - 1) / gaussZ) := by
      rw [← rexp_mul_gaussWeight x]
      field_simp [ht.ne', hc.ne', gaussZ_pos.ne']
    linarith
  refine le_trans hstep1 ?_
  have hgw_cont : ContinuousOn (fun x => gaussWeight (x - 1) / gaussZ) (Set.Icc (-M) M) :=
    ((gaussWeight_continuous.comp (continuous_id.sub continuous_const)).div_const gaussZ).continuousOn
  rw [riemannInt_const_mul (f := fun x => gaussWeight (x - 1) / gaussZ) (1 / c) hM_le hgw_cont]
  have htr : riemannInt (fun x => gaussWeight (x - 1) / gaussZ) (-M) M =
      riemannInt (fun y => gaussWeight y / gaussZ) (-M - 1) (M - 1) := by
    have h := riemannInt_translate (fun y => gaussWeight y / gaussZ) (-M - 1) (M - 1) 1
    have h1 : -M - 1 + 1 = -M := by ring
    have h2 : M - 1 + 1 = M := by ring
    rwa [h1, h2] at h
  rw [htr, show (fun y => gaussWeight y / gaussZ) = fun y => (1 / gaussZ) * gaussWeight y by ext y; ring,
    riemannInt_const_mul (1 / gaussZ) (by linarith : -M - 1 ≤ M - 1) gaussWeight_continuous.continuousOn]
  have hval : 1 / gaussZ * riemannInt gaussWeight (-M - 1) (M - 1) =
      normalCDF (M - 1) - normalCDF (-M - 1) := by
    rw [normalCDF_sub (by linarith : -M - 1 ≤ M - 1)]; ring
  rw [hval]
  have hle1 : normalCDF (M - 1) - normalCDF (-M - 1) ≤ 1 := by
    linarith [normalCDF_lt_one (M - 1), normalCDF_pos (-M - 1)]
  calc 1 / c * (normalCDF (M - 1) - normalCDF (-M - 1)) ≤ 1 / c * 1 :=
        mul_le_mul_of_nonneg_left hle1 (by positivity)
    _ = 1 / c := mul_one _

/-- **1D Gaussian Tilting Lemma:** for any continuous `g : ℝ → [0, 1]` and `c > 0`,
`t * E_{Z ~ N(0,1)}[g(Z) * min 1 (exp(Z - 1/2) / (t * c))] → (1 / c) * E_{Y ~ N(0,1)}[g(Y + 1)]`. -/
lemma stdNormal_tilted_expect_tendsto {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => t * stdNormal.expect (fun x => g x * min 1 (rexp (x - 1 / 2) / (t * c))))
      atTop (𝓝 ((1 / c) * stdNormal.expect (fun y => g (y + 1)))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htail_lim : Tendsto (fun R : ℝ => (1 / c) * (normalCDF (-(R - 1)) + (1 - normalCDF (R - 1))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => normalCDF (-(R - 1))) atTop (𝓝 0) :=
      normalCDF_tendsto_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_add tendsto_const_nhds))
    have h2 : Tendsto (fun R : ℝ => 1 - normalCDF (R - 1)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (normalCDF_tendsto_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds))
    simpa using (h1.add h2).const_mul (1 / c)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp ((tendsto_order.mp htail_lim).2 (ε / 3) (by linarith))
  let R : ℝ := max R₀ 2
  have hR2 : 2 ≤ R := le_max_right _ _
  have hR_tail : (1 / c) * (normalCDF (-(R - 1)) + (1 - normalCDF (R - 1))) < ε / 3 :=
    hR₀ R (le_max_left _ _)
  let T₀ : ℝ := max 1 (rexp (R + 1) / c)
  filter_upwards [eventually_ge_atTop T₀] with t ht
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) ht)
  have ht_exp : rexp (R + 1) / c ≤ t := le_trans (le_max_right _ _) ht
  -- Split LHS into cutoff1D R + (1 - cutoff1D R)!
  let main_t : ℝ → ℝ := fun x => cutoff1D R x * (g x * min 1 (rexp (x - 1 / 2) / (t * c)))
  let rem_t : ℝ → ℝ := fun x => (1 - cutoff1D R x) * (g x * min 1 (rexp (x - 1 / 2) / (t * c)))
  have hmin_cont : Continuous (fun x => min 1 (rexp (x - 1 / 2) / (t * c))) :=
    continuous_const.min ((rexp_continuous.comp (continuous_id.sub continuous_const)).div_const (t * c))
  have hmin0 : ∀ x, 0 ≤ min 1 (rexp (x - 1 / 2) / (t * c)) := fun x =>
    le_min zero_le_one (div_nonneg (rexp_pos _).le (mul_pos ht_pos hc).le)
  have hmain_cont : Continuous main_t := (cutoff1D_continuous R).mul (hg_cont.mul hmin_cont)
  have hrem_cont : Continuous rem_t := (continuous_const.sub (cutoff1D_continuous R)).mul (hg_cont.mul hmin_cont)
  have hsplit_lhs : stdNormal.expect (fun x => g x * min 1 (rexp (x - 1 / 2) / (t * c))) =
      stdNormal.expect main_t + stdNormal.expect rem_t := by
    have hsum : (fun x => g x * min 1 (rexp (x - 1 / 2) / (t * c))) = fun x => main_t x + rem_t x := by
      ext x; simp only [main_t, rem_t]; ring
    rw [hsum]
    exact stdNormal.expect_add_fun (measurable_of_continuous_real hmain_cont)
      (measurable_of_continuous_real hrem_cont)
      (fun x => mul_nonneg (cutoff1D_nonneg R x) (mul_nonneg (hg0 x) (hmin0 x)))
      (fun x => mul_nonneg (sub_nonneg.mpr (cutoff1D_le_one R x)) (mul_nonneg (hg0 x) (hmin0 x)))
      (fun x => by
        rw [← congrFun hsum x]
        exact mul_le_one₀ (hg1 x) (hmin0 x) (min_le_left _ _))
  -- Exact evaluation of t * stdNormal.expect main_t = (1 / c) * stdNormal.expect (fun y => cutoff1D R (y + 1) * g (y + 1))!
  have hmain_eq : t * stdNormal.expect main_t =
      (1 / c) * stdNormal.expect (fun y => cutoff1D R (y + 1) * g (y + 1)) := by
    have hM1 : 0 < R + 1 := by linarith
    have hsupp1 : ∀ x, R + 1 ≤ |x| → main_t x = 0 := fun x hx => by
      simp [main_t, cutoff1D_eq_zero hx]
    rw [stdNormal_expect_continuous hM1 hmain_cont
      (fun x => mul_nonneg (cutoff1D_nonneg R x) (mul_nonneg (hg0 x) (hmin0 x)))
      (fun x => mul_le_one₀ (cutoff1D_le_one R x) (mul_nonneg (hg0 x) (hmin0 x))
        (mul_le_one₀ (hg1 x) (hmin0 x) (min_le_left _ _))) hsupp1]
    rw [← riemannInt_const_mul t (by linarith : -(R + 1) ≤ R + 1)
      ((hmain_cont.mul gaussWeight_continuous).div_const gaussZ).continuousOn]
    have hcongr1 : ∀ x ∈ Set.Icc (-(R + 1)) (R + 1),
        t * (main_t x * gaussWeight x / gaussZ) =
        (1 / c) * (cutoff1D R x * g x * gaussWeight (x - 1) / gaussZ) := fun x hx => by
      have hle1 : rexp (x - 1 / 2) / (t * c) ≤ 1 := by
        rw [div_le_one (mul_pos ht_pos hc)]
        have h1 : rexp (x - 1 / 2) ≤ rexp (R + 1) :=
          rexp_strictMono.monotone (by linarith [hx.2])
        have h2 : rexp (R + 1) ≤ t * c := (div_le_iff₀ hc).mp ht_exp
        linarith
      simp only [main_t, min_eq_right hle1]
      rw [← rexp_mul_gaussWeight x]
      field_simp [ht_pos.ne', hc.ne', gaussZ_pos.ne']
    have hcg_cont : ContinuousOn (fun x => cutoff1D R x * g x * gaussWeight (x - 1) / gaussZ)
        (Set.Icc (-(R + 1)) (R + 1)) :=
      ((((cutoff1D_continuous R).mul hg_cont).mul
        (gaussWeight_continuous.comp (continuous_id.sub continuous_const))).div_const gaussZ).continuousOn
    rw [riemannInt_congr (by linarith : -(R + 1) ≤ R + 1) hcongr1,
      riemannInt_const_mul (f := fun x => cutoff1D R x * g x * gaussWeight (x - 1) / gaussZ)
        (1 / c) (by linarith : -(R + 1) ≤ R + 1) hcg_cont]
    congr 1
    let G : ℝ → ℝ := fun y => cutoff1D R (y + 1) * g (y + 1) * gaussWeight y / gaussZ
    have hG_cont : Continuous G :=
      ((((cutoff1D_continuous R).comp (continuous_id.add continuous_const)).mul
        (hg_cont.comp (continuous_id.add continuous_const))).mul gaussWeight_continuous).div_const gaussZ
    have htr : riemannInt (fun x => cutoff1D R x * g x * gaussWeight (x - 1) / gaussZ) (-(R + 1)) (R + 1) =
        riemannInt G (-(R + 2)) R := by
      have h := riemannInt_translate G (-(R + 2)) R 1
      have h1 : -(R + 2) + 1 = -(R + 1) := by ring
      have h2 : R + 1 = R + 1 := rfl
      have h3 : (fun x => G (x - 1)) = fun x => cutoff1D R x * g x * gaussWeight (x - 1) / gaussZ := by
        ext x; simp [G]
      rwa [h1, h3] at h
    rw [htr]
    have hM2 : 0 < R + 2 := by linarith
    have hsupp2 : ∀ y, R + 2 ≤ |y| → cutoff1D R (y + 1) * g (y + 1) = 0 := fun y hy => by
      have habs : R + 1 ≤ |y + 1| := by
        have htri : |y| ≤ |y + 1| + |(-1 : ℝ)| := by
          have : y = (y + 1) + (-1 : ℝ) := by ring
          calc |y| = |(y + 1) + (-1 : ℝ)| := congrArg abs this
            _ ≤ |y + 1| + |(-1 : ℝ)| := abs_add_le _ _
        norm_num at htri; linarith
      simp [cutoff1D_eq_zero habs]
    have hG_zero : ∀ y, y < -(R + 2) ∨ R < y → G y = 0 := fun y hy => by
      rcases hy with h1 | h2
      · have habs : R + 1 ≤ |y + 1| := by rw [abs_of_neg (by linarith)]; linarith
        simp [G, cutoff1D_eq_zero habs]
      · have habs : R + 1 ≤ |y + 1| := by rw [abs_of_pos (by linarith)]; linarith
        simp [G, cutoff1D_eq_zero habs]
    rw [← riemannInt_extend_zero (a := -(R + 2)) (b := R) (A := -(R + 2)) (B := R + 2)
      le_rfl (by linarith) (by linarith) hG_cont hG_zero]
    symm
    exact stdNormal_expect_continuous hM2
      (((cutoff1D_continuous R).comp (continuous_id.add continuous_const)).mul
        (hg_cont.comp (continuous_id.add continuous_const)))
      (fun y => mul_nonneg (cutoff1D_nonneg R _) (hg0 _))
      (fun y => mul_le_one₀ (cutoff1D_le_one R _) (hg0 _) (hg1 _)) hsupp2
  -- Bound the two remainders!
  have hrem_lhs_nn : 0 ≤ t * stdNormal.expect rem_t :=
    mul_nonneg ht_pos.le (stdNormal.expect_nonneg (measurable_of_continuous_real hrem_cont))
  have hrem_lhs_le : t * stdNormal.expect rem_t < ε / 3 := by
    have hmono : stdNormal.expect rem_t ≤
        stdNormal.expect (fun x => (1 - cutoff1D R x) * min 1 (rexp (x - 1 / 2) / (t * c))) := by
      refine stdNormal.expect_mono (measurable_of_continuous_real hrem_cont)
        (measurable_of_continuous_real ((continuous_const.sub (cutoff1D_continuous R)).mul hmin_cont)) fun x => ?_
      simp only [rem_t]
      have hle : g x * min 1 (rexp (x - 1 / 2) / (t * c)) ≤ 1 * min 1 (rexp (x - 1 / 2) / (t * c)) :=
        mul_le_mul_of_nonneg_right (hg1 x) (hmin0 x)
      rw [one_mul] at hle
      exact mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr (cutoff1D_le_one R x))
    exact lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_left hmono ht_pos.le)
      (stdNormal_tilted_tail_le hR2 hc ht_pos)) hR_tail
  -- Split RHS into cutoff1D R (y + 1) * g (y + 1) + (1 - cutoff1D R (y + 1)) * g (y + 1)!
  let main_r : ℝ → ℝ := fun y => cutoff1D R (y + 1) * g (y + 1)
  let rem_r : ℝ → ℝ := fun y => (1 - cutoff1D R (y + 1)) * g (y + 1)
  have hmain_r_cont : Continuous main_r :=
    ((cutoff1D_continuous R).comp (continuous_id.add continuous_const)).mul
      (hg_cont.comp (continuous_id.add continuous_const))
  have hrem_r_cont : Continuous rem_r :=
    (continuous_const.sub ((cutoff1D_continuous R).comp (continuous_id.add continuous_const))).mul
      (hg_cont.comp (continuous_id.add continuous_const))
  have hsplit_rhs : stdNormal.expect (fun y => g (y + 1)) =
      stdNormal.expect main_r + stdNormal.expect rem_r := by
    have hsum : (fun y => g (y + 1)) = fun y => main_r y + rem_r y := by
      ext y; simp only [main_r, rem_r]; ring
    rw [hsum]
    exact stdNormal.expect_add_fun (measurable_of_continuous_real hmain_r_cont)
      (measurable_of_continuous_real hrem_r_cont)
      (fun y => mul_nonneg (cutoff1D_nonneg R _) (hg0 _))
      (fun y => mul_nonneg (sub_nonneg.mpr (cutoff1D_le_one R _)) (hg0 _))
      (fun y => by rw [← congrFun hsum y]; exact hg1 (y + 1))
  have hrem_rhs_nn : 0 ≤ (1 / c) * stdNormal.expect rem_r :=
    mul_nonneg (by positivity) (stdNormal.expect_nonneg (measurable_of_continuous_real hrem_r_cont))
  have hrem_rhs_le : (1 / c) * stdNormal.expect rem_r < ε / 3 := by
    let Tset : Set ℝ := Set.Iio (-(R - 1)) ∪ Set.Ioi (R - 1)
    have hT_m : MeasurableSet Tset := (measurableSet_Iio_real _).union (measurableSet_Ioi_real _)
    have hle_ind : stdNormal.expect rem_r ≤ stdNormal.prob Tset := by
      classical
      rw [← stdNormal.expect_indicator]
      refine stdNormal.expect_mono (measurable_of_continuous_real hrem_r_cont)
        (measurable_ite_real hT_m measurable_const measurable_const) fun y => ?_
      by_cases hy : y ∈ Tset
      · rw [if_pos hy]
        exact mul_le_one₀ (by linarith [cutoff1D_nonneg R (y + 1)]) (hg0 _) (hg1 _)
      · rw [if_neg hy]
        have h1 : -(R - 1) ≤ y ∧ y ≤ R - 1 := by
          simp only [Tset, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_or, not_lt] at hy
          exact hy
        have habs : |y + 1| ≤ R := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
        simp [rem_r, cutoff1D_eq_one habs]
    have hprob_T : stdNormal.prob Tset ≤ normalCDF (-(R - 1)) + (1 - normalCDF (R - 1)) := by
      have h := stdNormal.prob_union_le (measurableSet_Iio_real (-(R - 1))) (measurableSet_Ioi_real (R - 1))
      rw [stdNormal, probMeasureOfCDF_Iio, probMeasureOfCDF_Ioi] at h
      exact h
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_trans hle_ind hprob_T) (by positivity)) hR_tail
  rw [Real.dist_eq, hsplit_lhs, hsplit_rhs, mul_add, mul_add, hmain_eq]
  have hdiff : (1 / c * stdNormal.expect main_r + t * stdNormal.expect rem_t) -
      (1 / c * stdNormal.expect main_r + 1 / c * stdNormal.expect rem_r) =
      t * stdNormal.expect rem_t - 1 / c * stdNormal.expect rem_r := by ring
  rw [hdiff, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- 1D product tail limit: `t * (pareto1 × logNormal1) {r * w > t * c} → 1 / c` as `t → ∞`. -/
lemma pareto_prod_logNormal1_tail_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => t * (pareto1.prod logNormal1).prob {p : ℝ × ℝ | t * c < p.1 * p.2})
      atTop (𝓝 (1 / c)) := by
  have hprob : ∀ t : ℝ, 0 < t →
      (pareto1.prod logNormal1).prob {p : ℝ × ℝ | t * c < p.1 * p.2} =
      stdNormal.expect (fun x => min 1 (rexp (x - 1 / 2) / (t * c))) := fun t ht => by
    have hE_m : MeasurableSet {p : ℝ × ℝ | t * c < p.1 * p.2} :=
      measurable_real_iff.mp (measurable_mul_real measurable_fst measurable_snd) (t * c)
    have hcomm := SubProbMeasure.prod_comm pareto1 logNormal1 {p : ℝ × ℝ | t * c < p.2 * p.1}
      (measurable_real_iff.mp (measurable_mul_real measurable_snd measurable_fst) (t * c))
    change (pareto1.prod logNormal1).prob {p : ℝ × ℝ | t * c < p.1 * p.2} =
      (logNormal1.prod pareto1).prob {p : ℝ × ℝ | t * c < p.2 * p.1} at hcomm
    rw [hcomm]
    change logNormal1.expect (fun w => pareto1.prob {r : ℝ | t * c < r * w}) = _
    rw [logNormal1, SubProbMeasure.expect_map]
    refine stdNormal.expect_congr fun x => ?_
    dsimp only [Function.comp_apply]
    have hw_pos : 0 < rexp (x - 1 / 2) := rexp_pos _
    have hset : {r : ℝ | t * c < r * rexp (x - 1 / 2)} = Set.Ioi (t * c / rexp (x - 1 / 2)) := by
      ext r; simp only [Set.mem_setOf_eq, Set.mem_Ioi, div_lt_iff₀ hw_pos]
    rw [hset, pareto1_Ioi]
    have hratio_pos : 0 < rexp (x - 1 / 2) / (t * c) := div_pos hw_pos (mul_pos ht hc)
    rcases le_total 1 (t * c / rexp (x - 1 / 2)) with hle | hge
    · rw [max_eq_right hle]
      have hinv : rexp (x - 1 / 2) / (t * c) ≤ 1 := by
        rw [div_le_one (mul_pos ht hc)]
        exact (one_le_div hw_pos).mp hle
      rw [min_eq_right hinv]
      field_simp [ht.ne', hc.ne', hw_pos.ne']
    · rw [max_eq_left hge, div_one]
      have hinv : 1 ≤ rexp (x - 1 / 2) / (t * c) := by
        rw [one_le_div (mul_pos ht hc)]
        exact (div_le_one hw_pos).mp hge
      rw [min_eq_left hinv]
  have h1 := stdNormal_tilted_expect_tendsto (g := fun _ => (1 : ℝ)) continuous_const
    (fun _ => zero_le_one) (fun _ => le_rfl) hc
  simp only [one_mul, stdNormal.expect_const zero_le_one le_rfl, stdNormal_univ, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [hprob t ht]

/-! #### General Tail Exponent `tailProb`, `tailExp`, Monotonicity, Homogeneity & `V_{ν₀} = V_{Γ₀}` -/

/-- Exceedance probability `P_{(R, W)}(∃ j, R * W_j > t * z_j)` for `R ~ Pareto(1)`, `W ~ ν`. -/
noncomputable def tailProb {d : ℕ} (ν : SubProbMeasure (Fin d → ℝ)) (t : ℝ) (z : Fin d → ℝ) : ℝ :=
  (pareto1.prod ν).prob {p : ℝ × (Fin d → ℝ) | ∃ j : Fin d, t * z j < p.1 * p.2 j}

/-- Canonical tail exponent `V_ν(z) = sup_{n ≥ 1} n * tailProb ν n z`. -/
noncomputable def tailExp {d : ℕ} (ν : SubProbMeasure (Fin d → ℝ)) (z : Fin d → ℝ) : ℝ :=
  ⨆ n : ℕ, ((n + 1 : ℕ) : ℝ) * tailProb ν ((n + 1 : ℕ) : ℝ) z

lemma measurableSet_tailEvent {d : ℕ} (t : ℝ) (z : Fin d → ℝ) :
    MeasurableSet {p : ℝ × (Fin d → ℝ) | ∃ j : Fin d, t * z j < p.1 * p.2 j} := by
  have heq : {p : ℝ × (Fin d → ℝ) | ∃ j : Fin d, t * z j < p.1 * p.2 j} =
      ⋃ j : Fin d, {p : ℝ × (Fin d → ℝ) | t * z j < p.1 * p.2 j} := by ext p; simp
  rw [heq]
  exact MeasurableSet.iUnion fun j =>
    measurable_real_iff.mp (measurable_mul_real measurable_fst ((measurable_pi_apply j).comp measurable_snd)) (t * z j)

/-- Exact Tonelli representation of `tailProb ν t z` as `E_ν[min 1 (sup_j (max 0 (W_j) / z_j) / t)]`. -/
lemma tailProb_eq_expect {d : ℕ} (hd : 1 ≤ d) (ν : SubProbMeasure (Fin d → ℝ))
    {t : ℝ} (ht : 0 < t) {z : Fin d → ℝ} (hz : ∀ j, 0 < z j) :
    tailProb ν t z =
      ν.expect (fun w => min 1 ((Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun j => max 0 (w j) / z j)) / t)) := by
  have hE_swap : MeasurableSet {p : (Fin d → ℝ) × ℝ | ∃ j : Fin d, t * z j < p.2 * p.1 j} := by
    have heq : {p : (Fin d → ℝ) × ℝ | ∃ j : Fin d, t * z j < p.2 * p.1 j} =
        ⋃ j : Fin d, {p : (Fin d → ℝ) × ℝ | t * z j < p.2 * p.1 j} := by ext p; simp
    rw [heq]
    exact MeasurableSet.iUnion fun j =>
      measurable_real_iff.mp (measurable_mul_real measurable_snd ((measurable_pi_apply j).comp measurable_fst)) (t * z j)
  have hcomm := SubProbMeasure.prod_comm pareto1 ν _ hE_swap
  change tailProb ν t z = (ν.prod pareto1).prob {p : (Fin d → ℝ) × ℝ | ∃ j : Fin d, t * z j < p.2 * p.1 j} at hcomm
  rw [hcomm]
  change ν.expect (fun w => pareto1.prob {r : ℝ | ∃ j : Fin d, t * z j < r * w j}) = _
  refine ν.expect_congr fun w => ?_
  let S : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j => max 0 (w j) / z j)
  have hS_nn : 0 ≤ S :=
    le_trans (div_nonneg (le_max_left _ _) (hz ⟨0, by omega⟩).le)
      (Finset.le_sup' (fun j => max 0 (w j) / z j) (Finset.mem_univ ⟨0, by omega⟩))
  have hA_m : MeasurableSet {r : ℝ | ∃ j : Fin d, t * z j < r * w j} := by
    have heq : {r : ℝ | ∃ j : Fin d, t * z j < r * w j} = ⋃ j : Fin d, {r : ℝ | t * z j < r * w j} := by
      ext r; simp
    rw [heq]
    exact MeasurableSet.iUnion fun j =>
      measurable_real_iff.mp (measurable_mul_real measurable_id measurable_const) (t * z j)
  have hIic0 : pareto1.prob (Set.Iic 0) = 0 := by
    rw [pareto1_Iic]; simp [paretoCDF]
  have hdrop0 : pareto1.prob {r : ℝ | ∃ j : Fin d, t * z j < r * w j} =
      pareto1.prob ({r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Ioi 0) := by
    have hsplit : {r : ℝ | ∃ j : Fin d, t * z j < r * w j} =
        ({r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Ioi 0) ∪
        ({r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Iic 0) := by
      ext r; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iic]
      rcases lt_or_ge 0 r with h | h <;> simp [h, not_lt.mpr]
    have hdisj : Disjoint ({r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Ioi 0)
        ({r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Iic 0) := by
      rw [Set.disjoint_left]; rintro r ⟨_, h1⟩ ⟨_, h2⟩
      exact not_le.mpr (Set.mem_Ioi.mp h1) (Set.mem_Iic.mp h2)
    have hzero : pareto1.prob ({r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Iic 0) = 0 :=
      le_antisymm (le_trans (pareto1.prob_mono (hA_m.inter (measurableSet_Iic_real 0))
        (measurableSet_Iic_real 0) Set.inter_subset_right) hIic0.le) (pareto1.prob_nonneg _)
    calc pareto1.prob {r : ℝ | ∃ j : Fin d, t * z j < r * w j}
        = pareto1.prob (({r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Ioi 0) ∪
            ({r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Iic 0)) := congrArg pareto1.prob hsplit
      _ = pareto1.prob ({r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Ioi 0) +
            pareto1.prob ({r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Iic 0) :=
          pareto1.prob_union (hA_m.inter (measurableSet_Ioi_real 0))
            (hA_m.inter (measurableSet_Iic_real 0)) hdisj
      _ = pareto1.prob ({r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Ioi 0) := by linarith
  rw [hdrop0]
  by_cases hS0 : S = 0
  · have hemp : {r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Ioi 0 = ∅ := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨j, hj⟩, hr⟩
      have hle0 : max 0 (w j) / z j ≤ S := Finset.le_sup' (fun k => max 0 (w k) / z k) (Finset.mem_univ j)
      rw [hS0] at hle0
      have h1 : max 0 (w j) ≤ 0 := by
        have hmul := mul_nonpos_of_nonpos_of_nonneg hle0 (hz j).le
        rwa [div_mul_cancel₀ _ (hz j).ne'] at hmul
      have hw0 : w j ≤ 0 := le_trans (le_max_right 0 (w j)) h1
      have hmul : r * w j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le hw0
      linarith [mul_pos ht (hz j)]
    change pareto1.prob ({r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Ioi 0) = min 1 (S / t)
    rw [hemp, pareto1.prob_empty, hS0, zero_div, min_eq_right zero_le_one]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hset : {r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Ioi 0 = Set.Ioi (t / S) := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ioi]
      constructor
      · rintro ⟨⟨j, hj⟩, hr⟩
        have hw_pos : 0 < w j := by
          by_contra hle; push_neg at hle
          linarith [mul_nonpos_of_nonneg_of_nonpos hr.le hle, mul_pos ht (hz j)]
        have hle_S : w j / z j ≤ S := by
          have : max 0 (w j) / z j ≤ S := Finset.le_sup' (fun k => max 0 (w k) / z k) (Finset.mem_univ j)
          rwa [max_eq_right hw_pos.le] at this
        rw [div_lt_iff₀ hS_pos]
        have h1 : t < r * (w j / z j) := by
          rw [mul_div_assoc']; exact (lt_div_iff₀ (hz j)).mpr (by linarith : t * z j < r * w j)
        have h2 : r * (w j / z j) ≤ r * S := mul_le_mul_of_nonneg_left hle_S hr.le
        linarith
      · intro hr
        have hr_pos : 0 < r := lt_trans (div_pos ht hS_pos) hr
        refine ⟨?_, hr_pos⟩
        have hlt_S : t / r < S := by
          rw [div_lt_iff₀ hr_pos, mul_comm]; exact (div_lt_iff₀ hS_pos).mp hr
        obtain ⟨j, _, hj⟩ := (Finset.lt_sup'_iff _).mp hlt_S
        have hpos_j : 0 < max 0 (w j) / z j := lt_trans (div_pos ht hr_pos) hj
        have hmax_pos : 0 < max 0 (w j) := (div_pos_iff_of_pos_right (hz j)).mp hpos_j
        have hw_pos : 0 < w j := by
          by_contra hle; push_neg at hle; rw [max_eq_left hle] at hmax_pos; exact lt_irrefl 0 hmax_pos
        rw [max_eq_right hw_pos.le] at hj
        refine ⟨j, ?_⟩
        have h1 := (div_lt_div_iff₀ hr_pos (hz j)).mp hj
        linarith
    rw [hset, pareto1_Ioi]
    rcases le_total 1 (t / S) with hle | hge
    · rw [max_eq_right hle]
      have hinv : S / t ≤ 1 := by rw [div_le_one ht]; exact (one_le_div hS_pos).mp hle
      rw [min_eq_right hinv]; field_simp [ht.ne', hS_pos.ne']
    · rw [max_eq_left hge, div_one]
      have hinv : 1 ≤ S / t := by rw [one_le_div ht]; exact (div_le_one hS_pos).mp hge
      rw [min_eq_left hinv]

/-- Monotonicity of `t ↦ t * tailProb ν t z` on `(0, ∞)`. -/
lemma tailProb_mono_mul {d : ℕ} (hd : 1 ≤ d) (ν : SubProbMeasure (Fin d → ℝ))
    {z : Fin d → ℝ} (hz : ∀ j, 0 < z j) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h12 : t₁ ≤ t₂) :
    t₁ * tailProb ν t₁ z ≤ t₂ * tailProb ν t₂ z := by
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ h12
  rw [tailProb_eq_expect hd ν ht₁ hz, tailProb_eq_expect hd ν ht₂ hz]
  let S : (Fin d → ℝ) → ℝ := fun w =>
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j => max 0 (w j) / z j)
  have hS_m : Measurable S :=
    measurable_finset_sup'_real Finset.univ _ fun j _ =>
      measurable_div_const_real (measurable_max_real measurable_const (measurable_pi_apply j)) (z j)
  have hS_nn : ∀ w, 0 ≤ S w := fun w =>
    le_trans (div_nonneg (le_max_left _ _) (hz ⟨0, by omega⟩).le)
      (Finset.le_sup' (fun j => max 0 (w j) / z j) (Finset.mem_univ ⟨0, by omega⟩))
  have hf1_m : Measurable (fun w => min 1 (S w / t₁)) :=
    measurable_min_real measurable_const (measurable_div_const_real hS_m t₁)
  have hf2_m : Measurable (fun w => min 1 (S w / t₂)) :=
    measurable_min_real measurable_const (measurable_div_const_real hS_m t₂)
  have hlam0 : 0 ≤ t₁ / t₂ := div_nonneg ht₁.le ht₂.le
  have hlam1 : t₁ / t₂ ≤ 1 := (div_le_one ht₂).mpr h12
  have hcm := ν.expect_const_mul_fun hlam0 hlam1 hf1_m
    (fun w => le_min zero_le_one (div_nonneg (hS_nn w) ht₁.le)) (fun w => min_le_left _ _)
  have hle : ν.expect (fun w => (t₁ / t₂) * min 1 (S w / t₁)) ≤ ν.expect (fun w => min 1 (S w / t₂)) := by
    refine ν.expect_mono (measurable_const_mul_real _ hf1_m) hf2_m fun w => ?_
    refine le_min ?_ ?_
    · exact le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hlam0) (by linarith)
    · have h1 := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) (S w / t₁)) hlam0
      have h2 : (t₁ / t₂) * (S w / t₁) = S w / t₂ := by field_simp [ht₁.ne', ht₂.ne']
      linarith
  rw [hcm] at hle
  have hmul := mul_le_mul_of_nonneg_left hle ht₂.le
  have hl : t₂ * (t₁ / t₂ * ν.expect (fun w => min 1 (S w / t₁))) =
      t₁ * ν.expect (fun w => min 1 (S w / t₁)) := by field_simp [ht₂.ne']
  linarith

/-- Union upper bound: if every coordinate marginal of `ν` is `logNormal1`, then
`t * tailProb ν t z ≤ ∑ j, 1 / z j` for all `t > 0`. -/
lemma tailProb_le_sum {d : ℕ} {ν : SubProbMeasure (Fin d → ℝ)}
    (hmarg : ∀ j : Fin d, SubProbEq (ν.map (fun w => w j) (measurable_pi_apply j)) logNormal1)
    {t : ℝ} (ht : 0 < t) {z : Fin d → ℝ} (hz : ∀ j, 0 < z j) :
    t * tailProb ν t z ≤ ∑ j : Fin d, 1 / z j := by
  have hunion : {p : ℝ × (Fin d → ℝ) | ∃ j : Fin d, t * z j < p.1 * p.2 j} =
      ⋃ j ∈ (Finset.univ : Finset (Fin d)), {p : ℝ × (Fin d → ℝ) | t * z j < p.1 * p.2 j} := by
    ext p; simp
  have hle_u : tailProb ν t z ≤ ∑ j : Fin d, (pareto1.prod ν).prob {p | t * z j < p.1 * p.2 j} := by
    unfold tailProb; rw [hunion]
    exact (pareto1.prod ν).prob_finset_biUnion_le Finset.univ
      (f := fun j => {p : ℝ × (Fin d → ℝ) | t * z j < p.1 * p.2 j})
      (fun j _ => measurable_real_iff.mp
        (measurable_mul_real measurable_fst ((measurable_pi_apply j).comp measurable_snd)) (t * z j))
  calc t * tailProb ν t z
      ≤ t * ∑ j : Fin d, (pareto1.prod ν).prob {p | t * z j < p.1 * p.2 j} :=
        mul_le_mul_of_nonneg_left hle_u ht.le
    _ = ∑ j : Fin d, t * (pareto1.prod ν).prob {p | t * z j < p.1 * p.2 j} := Finset.mul_sum _ _ _
    _ ≤ ∑ j : Fin d, 1 / z j := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hproj : (pareto1.prod ν).prob {p | t * z j < p.1 * p.2 j} =
            (pareto1.prod logNormal1).prob {q : ℝ × ℝ | t * z j < q.1 * q.2} := by
          have hpm := (SubProbMeasure.prod_map pareto1 ν measurable_id (measurable_pi_apply j)).symm
          have heq1 := SubProbMeasure.prod_congr (μ₁ := pareto1.map id measurable_id) (μ₂ := pareto1)
            (fun s _ => rfl) (hmarg j)
          exact (hpm.trans heq1) {q : ℝ × ℝ | t * z j < q.1 * q.2}
            (measurable_real_iff.mp (measurable_mul_real measurable_fst measurable_snd) (t * z j))
        rw [hproj]
        have hcomm := SubProbMeasure.prod_comm pareto1 logNormal1 {q : ℝ × ℝ | t * z j < q.2 * q.1}
          (measurable_real_iff.mp (measurable_mul_real measurable_snd measurable_fst) (t * z j))
        change (pareto1.prod logNormal1).prob {q : ℝ × ℝ | t * z j < q.1 * q.2} =
          (logNormal1.prod pareto1).prob {q : ℝ × ℝ | t * z j < q.2 * q.1} at hcomm
        rw [hcomm]
        change t * logNormal1.expect (fun w => pareto1.prob {r : ℝ | t * z j < r * w}) ≤ 1 / z j
        rw [logNormal1, SubProbMeasure.expect_map]
        have hcongr : ∀ x : ℝ, ((fun w => pareto1.prob {r : ℝ | t * z j < r * w}) ∘ fun x => rexp (x - 1 / 2)) x =
            min 1 (rexp (x - 1 / 2) / (t * z j)) := fun x => by
          dsimp only [Function.comp_apply]
          have hw_pos : 0 < rexp (x - 1 / 2) := rexp_pos _
          have hset : {r : ℝ | t * z j < r * rexp (x - 1 / 2)} = Set.Ioi (t * z j / rexp (x - 1 / 2)) := by
            ext r; simp only [Set.mem_setOf_eq, Set.mem_Ioi, div_lt_iff₀ hw_pos]
          rw [hset, pareto1_Ioi]
          rcases le_total 1 (t * z j / rexp (x - 1 / 2)) with hle | hge
          · rw [max_eq_right hle]
            have hinv : rexp (x - 1 / 2) / (t * z j) ≤ 1 := by
              rw [div_le_one (mul_pos ht (hz j))]; exact (one_le_div hw_pos).mp hle
            rw [min_eq_right hinv]; field_simp [ht.ne', (hz j).ne', hw_pos.ne']
          · rw [max_eq_left hge, div_one]
            have hinv : 1 ≤ rexp (x - 1 / 2) / (t * z j) := by
              rw [one_le_div (mul_pos ht (hz j))]; exact (div_le_one hw_pos).mp hge
            rw [min_eq_left hinv]
        rw [stdNormal.expect_congr hcongr]
        exact logNormal1_tail_expect_le (hz j) ht

/-- Automatic convergence `t * tailProb ν t z → tailExp ν z` as `t → ∞` (for continuous `t : ℝ`),
for EVERY spectral law `ν` with `logNormal1` univariate marginals! -/
lemma tailProb_tendsto_tailExp {d : ℕ} (hd : 1 ≤ d) {ν : SubProbMeasure (Fin d → ℝ)}
    (hmarg : ∀ j : Fin d, SubProbEq (ν.map (fun w => w j) (measurable_pi_apply j)) logNormal1)
    {z : Fin d → ℝ} (hz : ∀ j, 0 < z j) :
    Tendsto (fun t : ℝ => t * tailProb ν t z) atTop (𝓝 (tailExp ν z)) := by
  have hmono_nat : Monotone (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * tailProb ν ((n + 1 : ℕ) : ℝ) z) :=
    fun i j hij => tailProb_mono_mul hd ν hz (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hbdd : BddAbove (Set.range (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * tailProb ν ((n + 1 : ℕ) : ℝ) z)) :=
    ⟨∑ j : Fin d, 1 / z j, by
      rintro _ ⟨n, rfl⟩
      exact tailProb_le_sum hmarg (by positivity) hz⟩
  have hnat : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * tailProb ν ((n + 1 : ℕ) : ℝ) z) atTop (𝓝 (tailExp ν z)) :=
    tendsto_atTop_ciSup hmono_nat hbdd
  have hfloor : Tendsto (fun t : ℝ => Nat.floor t - 1) atTop atTop := by
    rw [tendsto_atTop]
    intro N
    filter_upwards [eventually_ge_atTop ((N + 1 : ℕ) : ℝ)] with t ht
    have h1 : N + 1 ≤ Nat.floor t := Nat.le_floor ht
    omega
  have hceil : Tendsto (fun t : ℝ => Nat.floor t) atTop atTop := by
    rw [tendsto_atTop]
    intro N
    filter_upwards [eventually_ge_atTop (N : ℝ)] with t ht
    exact Nat.le_floor ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hnat.comp hfloor) (hnat.comp hceil) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hfl1 : 1 ≤ Nat.floor t := Nat.le_floor (by norm_num; exact ht : ((1 : ℕ) : ℝ) ≤ t)
    have hcast : (((Nat.floor t - 1) + 1 : ℕ) : ℝ) = (Nat.floor t : ℝ) := by
      rw [Nat.sub_add_cancel hfl1]
    simp only [Function.comp_apply, hcast]
    exact tailProb_mono_mul hd ν hz (by exact_mod_cast hfl1) (Nat.floor_le (by linarith))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    simp only [Function.comp_apply]
    exact tailProb_mono_mul hd ν hz (by linarith) (by
      push_cast; exact (Nat.lt_floor_add_one t).le)

lemma tailExp_nonneg {d : ℕ} (hd : 1 ≤ d) {ν : SubProbMeasure (Fin d → ℝ)}
    (hmarg : ∀ j : Fin d, SubProbEq (ν.map (fun w => w j) (measurable_pi_apply j)) logNormal1)
    {z : Fin d → ℝ} (hz : ∀ j, 0 < z j) : 0 ≤ tailExp ν z :=
  ge_of_tendsto (tailProb_tendsto_tailExp hd hmarg hz)
    (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht => mul_nonneg ht.le ((pareto1.prod ν).prob_nonneg _))

lemma tailExp_hom {d : ℕ} (hd : 1 ≤ d) {ν : SubProbMeasure (Fin d → ℝ)}
    (hmarg : ∀ j : Fin d, SubProbEq (ν.map (fun w => w j) (measurable_pi_apply j)) logNormal1)
    {c : ℝ} (hc : 0 < c) {z : Fin d → ℝ} (hz : ∀ j, 0 < z j) :
    tailExp ν (fun j => c * z j) = tailExp ν z / c := by
  have h1 := tailProb_tendsto_tailExp hd hmarg (fun j => mul_pos hc (hz j))
  have h2 := ((tailProb_tendsto_tailExp hd hmarg hz).comp (tendsto_id.atTop_mul_const hc)).div_const c
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Function.comp_apply, id_eq]
  have heq : tailProb ν (t * c) z = tailProb ν t (fun j => c * z j) := by
    unfold tailProb
    congr 1; ext p; simp only [Set.mem_setOf_eq, mul_assoc]
  rw [heq]; field_simp [hc.ne']

lemma tailExp_le_sum {d : ℕ} (hd : 1 ≤ d) {ν : SubProbMeasure (Fin d → ℝ)}
    (hmarg : ∀ j : Fin d, SubProbEq (ν.map (fun w => w j) (measurable_pi_apply j)) logNormal1)
    {z : Fin d → ℝ} (hz : ∀ j, 0 < z j) :
    tailExp ν z ≤ ∑ j : Fin d, 1 / z j :=
  le_of_tendsto (tailProb_tendsto_tailExp hd hmarg hz)
    (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht => tailProb_le_sum hmarg ht hz)

lemma tailExp_antitone {d : ℕ} (hd : 1 ≤ d) {ν : SubProbMeasure (Fin d → ℝ)}
    (hmarg : ∀ j : Fin d, SubProbEq (ν.map (fun w => w j) (measurable_pi_apply j)) logNormal1)
    {z w : Fin d → ℝ} (hz : ∀ j, 0 < z j) (hzw : ∀ j, z j ≤ w j) :
    tailExp ν w ≤ tailExp ν z := by
  have hw : ∀ j, 0 < w j := fun j => lt_of_lt_of_le (hz j) (hzw j)
  refine le_of_tendsto_of_tendsto (tailProb_tendsto_tailExp hd hmarg hw)
    (tailProb_tendsto_tailExp hd hmarg hz) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  refine mul_le_mul_of_nonneg_left ?_ ht.le
  exact (pareto1.prod ν).prob_mono (measurableSet_tailEvent t w) (measurableSet_tailEvent t z)
    fun p ⟨j, hj⟩ => ⟨j, lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hzw j) ht.le) hj⟩

lemma tailExp_ge_inv_coord {d : ℕ} (hd : 1 ≤ d) {ν : SubProbMeasure (Fin d → ℝ)}
    (hmarg : ∀ j : Fin d, SubProbEq (ν.map (fun w => w j) (measurable_pi_apply j)) logNormal1)
    {z : Fin d → ℝ} (hz : ∀ j, 0 < z j) (j : Fin d) :
    1 / z j ≤ tailExp ν z := by
  have hlo_t : ∀ t : ℝ, 0 < t →
      t * (pareto1.prod logNormal1).prob {q : ℝ × ℝ | t * z j < q.1 * q.2} ≤
      t * tailProb ν t z := fun t ht => by
    refine mul_le_mul_of_nonneg_left ?_ ht.le
    have hpm := (SubProbMeasure.prod_map pareto1 ν measurable_id (measurable_pi_apply j)).symm
    have hc := SubProbMeasure.prod_congr (μ₁ := pareto1.map id measurable_id) (μ₂ := pareto1)
      (fun _ _ => rfl) (hmarg j)
    have hproj := (hpm.trans hc) {q : ℝ × ℝ | t * z j < q.1 * q.2}
      (measurable_real_iff.mp (measurable_mul_real measurable_fst measurable_snd) _)
    change (pareto1.prod logNormal1).prob {q : ℝ × ℝ | t * z j < q.1 * q.2} ≤ tailProb ν t z
    rw [← hproj]
    exact (pareto1.prod ν).prob_mono
      (measurable_real_iff.mp (measurable_mul_real measurable_fst ((measurable_pi_apply j).comp measurable_snd)) _)
      (measurableSet_tailEvent t z)
      (fun p hp => ⟨j, hp⟩)
  exact le_of_tendsto_of_tendsto (pareto_prod_logNormal1_tail_tendsto (hz j))
    (tailProb_tendsto_tailExp hd hmarg hz)
    (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht => hlo_t t ht)

/-! #### Exact Evaluation `tailExp (nu0 d) z = huslerReissExponent (isoVariogram d) z` -/

/-- Left-inverse of `deleteIdx m`, inserting `x` at coordinate `m` and `u` at the remaining `d - 1` coordinates. -/
def insertIdx {d : ℕ} (m : Fin d) (x : ℝ) (u : Fin (d - 1) → ℝ) : Fin d → ℝ :=
  fun k =>
    if hkm : k = m then x
    else if h : k.val < m.val then u ⟨k.val, by omega⟩
    else u ⟨k.val - 1, by have : k.val ≠ m.val := fun e => hkm (Fin.ext e); omega⟩

lemma insertIdx_self {d : ℕ} (m : Fin d) (x : ℝ) (u : Fin (d - 1) → ℝ) :
    insertIdx m x u m = x := by
  simp [insertIdx]

lemma insertIdx_deleteIdx {d : ℕ} (m : Fin d) (x : ℝ) (u : Fin (d - 1) → ℝ) (i : Fin (d - 1)) :
    insertIdx m x u (deleteIdx m i) = u i := by
  have hne : deleteIdx m i ≠ m := deleteIdx_ne m i
  unfold insertIdx
  rw [dif_neg hne]
  by_cases h : i.val < m.val
  · have hdel : deleteIdx m i = ⟨i.val, by omega⟩ := by unfold deleteIdx; simp [h]
    simp only [hdel, h, ↓reduceDIte]
  · have hdel : deleteIdx m i = ⟨i.val + 1, by omega⟩ := by unfold deleteIdx; simp [h]
    have hnot : ¬ (i.val + 1 < m.val) := by omega
    simp only [hdel, hnot, ↓reduceDIte]
    exact congrArg u (Fin.ext (by dsimp only; omega))

lemma measurable_insertIdx {d : ℕ} (m : Fin d) :
    Measurable (fun p : ℝ × (Fin (d - 1) → ℝ) => insertIdx m p.1 p.2) := by
  rw [measurable_pi_iff]
  intro k
  unfold insertIdx
  by_cases hkm : k = m
  · simp only [hkm, ↓reduceDIte]; exact measurable_fst
  · simp only [hkm, ↓reduceDIte]
    by_cases hlt : k.val < m.val
    · simp only [hlt, ↓reduceDIte]
      exact (measurable_pi_apply (⟨k.val, by omega⟩ : Fin (d - 1))).comp measurable_snd
    · simp only [hlt, ↓reduceDIte]
      have hval_ne : k.val ≠ m.val := fun e => hkm (Fin.ext e)
      exact (measurable_pi_apply (⟨k.val - 1, by omega⟩ : Fin (d - 1))).comp measurable_snd

/-- Inserting an independent `N(0, 1)` coordinate at index `m` into `stdNormalPi (d - 1)` yields `stdNormalPi d`. -/
lemma stdNormalPi_insertIdx {d : ℕ} (m : Fin d) :
    SubProbEq ((stdNormal.prod (stdNormalPi (d - 1))).map (fun p => insertIdx m p.1 p.2) (measurable_insertIdx m))
      (stdNormalPi d) := by
  refine SubProbMeasure.ext_of_pi_fin fun s hs => ?_
  change (stdNormal.prod (stdNormalPi (d - 1))).prob
    ((fun p : ℝ × (Fin (d - 1) → ℝ) => insertIdx m p.1 p.2) ⁻¹' {z | ∀ k, z k ∈ s k}) =
    (stdNormalPi d).prob {z | ∀ k, z k ∈ s k}
  have hpre : (fun p : ℝ × (Fin (d - 1) → ℝ) => insertIdx m p.1 p.2) ⁻¹' {z | ∀ k, z k ∈ s k} =
      s m ×ˢ {u : Fin (d - 1) → ℝ | ∀ i : Fin (d - 1), u i ∈ s (deleteIdx m i)} := by
    ext ⟨x, u⟩
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa [insertIdx_self] using h m, fun i => ?_⟩
      simpa [insertIdx_deleteIdx] using h (deleteIdx m i)
    · rintro ⟨hm, hu⟩ k
      by_cases hkm : k = m
      · subst hkm; simpa [insertIdx_self] using hm
      · obtain ⟨i, rfl⟩ := deleteIdx_surjective m hkm
        simpa [insertIdx_deleteIdx] using hu i
  have hB_m : MeasurableSet {u : Fin (d - 1) → ℝ | ∀ i : Fin (d - 1), u i ∈ s (deleteIdx m i)} := by
    have : {u : Fin (d - 1) → ℝ | ∀ i : Fin (d - 1), u i ∈ s (deleteIdx m i)} =
        ⋂ i, (fun u : Fin (d - 1) → ℝ => u i) ⁻¹' s (deleteIdx m i) := by ext u; simp
    rw [this]; exact MeasurableSet.iInter fun i => (measurable_pi_apply i) (hs (deleteIdx m i))
  rw [hpre, SubProbMeasure.prod_rect stdNormal (stdNormalPi (d - 1)) (hs m) hB_m,
    stdNormalPi, stdNormalPi,
    SubProbMeasure.iidSubProb_box stdNormal (fun i => hs (deleteIdx m i)),
    SubProbMeasure.iidSubProb_box stdNormal hs]
  -- Split ∏ k : Fin d into m and Finset.univ.erase m via deleteIdx bijection!
  rw [← Finset.mul_prod_erase Finset.univ (fun k => stdNormal.prob (s k)) (Finset.mem_univ m)]
  congr 1
  refine Finset.prod_bij (fun (i : Fin (d - 1)) _ => deleteIdx m i) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_erase.mpr ⟨deleteIdx_ne m i, Finset.mem_univ _⟩
  · intro i₁ _ i₂ _ h; exact deleteIdx_injective m h
  · intro k hk
    obtain ⟨i, hi⟩ := deleteIdx_surjective m (Finset.mem_erase.mp hk).1
    exact ⟨i, Finset.mem_univ i, hi⟩
  · intro _ _; rfl

/-- Exact evaluation of the baseline spectral tail exponent:
`tailExp (nu0 d) z = huslerReissExponent (isoVariogram d) z` for every `d ≥ 1` and `z ∈ (0, ∞)^d`! -/
theorem tailExp_nu0_eq_huslerReissExponent {d : ℕ} (hd : 1 ≤ d) {z : Fin d → ℝ}
    (hz : ∀ j : Fin d, 0 < z j) :
    tailExp (nu0 d) z = huslerReissExponent (isoVariogram d) (isoVariogram_strict d).toVariogram z := by
  -- For each m, define the strict-argmax region A_m = {Z | ∀ j ≠ m, Z j - log z j < Z m - log z m}
  let A : Fin d → Set (Fin d → ℝ) := fun m =>
    {Z : Fin d → ℝ | ∀ j : Fin d, j ≠ m → Z j - rlog (z j) < Z m - rlog (z m)}
  have hA_m : ∀ m : Fin d, MeasurableSet (A m) := fun m => by
    have heq : A m = ⋂ j ∈ Finset.univ.erase m, {Z : Fin d → ℝ | Z j - rlog (z j) < Z m - rlog (z m)} := by
      ext Z; simp [A]
    rw [heq]
    refine MeasurableSet.biInter (Finset.univ.erase m).countable_toSet fun j _ => ?_
    have hsub : {Z : Fin d → ℝ | Z j - rlog (z j) < Z m - rlog (z m)} =
        {Z : Fin d → ℝ | rlog (z m) - rlog (z j) < Z m - Z j} := by
      ext Z; simp only [Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
    rw [hsub]
    exact measurable_real_iff.mp (measurable_sub_real (measurable_pi_apply m) (measurable_pi_apply j)) _
  have hA_disj : Pairwise (Disjoint on A) := by
    intro m₁ m₂ hne
    change Disjoint (A m₁) (A m₂)
    rw [Set.disjoint_left]; intro Z h1 h2
    linarith [h1 m₂ hne.symm, h2 m₁ hne]
  -- Complement of ⋃ m, A m has probability 0 under stdNormalPi d!
  have hcompl0 : (stdNormalPi d).prob (⋃ m : Fin d, A m)ᶜ = 0 := by
    let P : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.1 ≠ p.2)
    let E : (Fin d × Fin d) → Set (Fin d → ℝ) :=
      fun p => {Z : Fin d → ℝ | Z p.1 - Z p.2 = rlog (z p.1) - rlog (z p.2)}
    have hE_m : ∀ p : Fin d × Fin d, MeasurableSet (E p) := fun p =>
      (measurable_sub_real (measurable_pi_apply p.1) (measurable_pi_apply p.2)) (measurableSet_singleton_real _)
    have hsub : (⋃ m : Fin d, A m)ᶜ ⊆ ⋃ p ∈ P, E p := by
      intro Z hZ
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hZ
      obtain ⟨m₀, _, hm₀⟩ := Finset.exists_max_image Finset.univ (fun j => Z j - rlog (z j))
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hnot := hZ m₀
      simp only [A, Set.mem_setOf_eq, not_forall, not_lt] at hnot
      obtain ⟨j, hjm, hge⟩ := hnot
      have heq : Z j - rlog (z j) = Z m₀ - rlog (z m₀) := le_antisymm (hm₀ j (Finset.mem_univ j)) hge
      refine Set.mem_iUnion₂.mpr ⟨(j, m₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm⟩, ?_⟩
      change Z j - Z m₀ = rlog (z j) - rlog (z m₀)
      linarith
    have hU_m : MeasurableSet (⋃ p ∈ P, E p) :=
      MeasurableSet.biUnion P.countable_toSet fun p _ => hE_m p
    have hle1 := (stdNormalPi d).prob_mono (MeasurableSet.iUnion hA_m).compl hU_m hsub
    have hle2 := (stdNormalPi d).prob_finset_biUnion_le P (fun p _ => hE_m p)
    have hsum0 : ∑ p ∈ P, (stdNormalPi d).prob (E p) = 0 :=
      Finset.sum_eq_zero fun p hp => stdNormalPi_diff_eq_zero (Finset.mem_filter.mp hp).2 _
    exact le_antisymm (by linarith) ((stdNormalPi d).prob_nonneg _)
  -- Rewrite t * tailProb (nu0 d) t z as sum over m : Fin d of 1D tilted expectations!
  let g : Fin d → ℝ → ℝ := fun m x =>
    ∏ i : Fin (d - 1), normalCDF (x + rlog (z (deleteIdx m i) / z m))
  have hg_cont : ∀ m, Continuous (g m) := fun m =>
    continuous_finset_prod Finset.univ fun i _ =>
      normalCDF_continuous.comp (continuous_id.add continuous_const)
  have hg0 : ∀ m x, 0 ≤ g m x := fun m x =>
    Finset.prod_nonneg fun i _ => (normalCDF_pos _).le
  have hg1 : ∀ m x, g m x ≤ 1 := fun m x =>
    Finset.prod_le_one (fun i _ => (normalCDF_pos _).le) (fun i _ => (normalCDF_lt_one _).le)
  have hdecomp : ∀ t : ℝ, 0 < t →
      tailProb (nu0 d) t z =
        ∑ m : Fin d, stdNormal.expect (fun x => g m x * min 1 (rexp (x - 1 / 2) / (t * z m))) := fun t ht => by
    rw [tailProb_eq_expect hd (nu0 d) ht hz, nu0, SubProbMeasure.expect_map]
    let H : (Fin d → ℝ) → ℝ := fun Z =>
      min 1 ((Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun j => max 0 (rexp (Z j - 1 / 2)) / z j)) / t)
    have hH_m : Measurable H := by
      refine measurable_min_real measurable_const (measurable_div_const_real ?_ t)
      refine measurable_finset_sup'_real Finset.univ _ fun j _ =>
        measurable_div_const_real (measurable_max_real measurable_const
          ((measurable_of_continuous_real (rexp_continuous.comp (continuous_id.sub continuous_const))).comp
            (measurable_pi_apply j))) (z j)
    have hH0 : ∀ Z, 0 ≤ H Z := fun Z => by
      refine le_min zero_le_one (div_nonneg ?_ ht.le)
      exact le_trans (div_nonneg (le_max_left _ _) (hz ⟨0, by omega⟩).le)
        (Finset.le_sup' (fun j => max 0 (rexp (Z j - 1 / 2)) / z j) (Finset.mem_univ ⟨0, by omega⟩))
    have hH1 : ∀ Z, H Z ≤ 1 := fun Z => min_le_left _ _
    let fm : Fin d → (Fin d → ℝ) → ℝ := fun m Z =>
      by classical exact if Z ∈ A m then min 1 (rexp (Z m - 1 / 2) / (t * z m)) else 0
    have hfm_m : ∀ m, Measurable (fm m) := fun m => by
      classical
      exact measurable_ite_real (hA_m m)
        (measurable_min_real measurable_const
          (measurable_div_const_real
            ((measurable_of_continuous_real (rexp_continuous.comp (continuous_id.sub continuous_const))).comp
              (measurable_pi_apply m)) (t * z m)))
        measurable_const
    -- On ⋃ m, A m, H Z = ∑ m, fm m Z! And outside ⋃ m, A m has measure 0!
    have hsum_eq_ae : ∀ Z ∈ ⋃ m : Fin d, A m, H Z = ∑ m : Fin d, fm m Z := by
      intro Z hZ
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hZ
      have hsum_m : ∑ k : Fin d, fm k Z = min 1 (rexp (Z m - 1 / 2) / (t * z m)) := by
        classical
        rw [Finset.sum_eq_single m]
        · simp [fm, hm]
        · intro k _ hkm
          have hnot : Z ∉ A k := Set.disjoint_left.mp (hA_disj hkm.symm) hm
          simp [fm, hnot]
        · intro hm'; exact (hm' (Finset.mem_univ m)).elim
      rw [hsum_m]
      have hsup : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun j => max 0 (rexp (Z j - 1 / 2)) / z j) = rexp (Z m - 1 / 2) / z m := by
        apply le_antisymm
        · rw [Finset.sup'_le_iff]
          intro j _
          rw [max_eq_right (rexp_pos _).le]
          by_cases hjm : j = m
          · subst hjm; exact le_rfl
          · have hlt : Z j - rlog (z j) < Z m - rlog (z m) := hm j hjm
            have h1 : rexp (Z j - 1 / 2 - rlog (z j)) = rexp (Z j - 1 / 2) / z j := by
              rw [rexp_sub, rexp_rlog (hz j)]
            have h2 : rexp (Z m - 1 / 2 - rlog (z m)) = rexp (Z m - 1 / 2) / z m := by
              rw [rexp_sub, rexp_rlog (hz m)]
            rw [← h1, ← h2]
            exact (rexp_strictMono (by linarith)).le
        · have hle := Finset.le_sup' (fun j => max 0 (rexp (Z j - 1 / 2)) / z j) (Finset.mem_univ m)
          rwa [max_eq_right (rexp_pos _).le] at hle
      simp only [H, hsup, div_div, mul_comm (z m) t]
    -- Compare expect H and expect (∑ m, fm m) using prob ((⋃ m, A m)ᶜ) = 0!
    have hsum_le1 : ∀ Z, ∑ m : Fin d, fm m Z ≤ 1 := fun Z => by
      classical
      by_cases hZ : ∃ m : Fin d, Z ∈ A m
      · obtain ⟨m, hm⟩ := hZ
        rw [Finset.sum_eq_single m]
        · simp only [fm, if_pos hm]; exact min_le_left _ _
        · intro k _ hkm
          have hnot : Z ∉ A k := Set.disjoint_left.mp (hA_disj hkm.symm) hm
          simp [fm, hnot]
        · intro hm'; exact (hm' (Finset.mem_univ m)).elim
      · push_neg at hZ
        rw [Finset.sum_eq_zero fun m _ => by simp [fm, hZ m]]
        exact zero_le_one
    have hH_eq_sum : (stdNormalPi d).expect H = (stdNormalPi d).expect (fun Z => ∑ m : Fin d, fm m Z) := by
      classical
      let B := (⋃ m : Fin d, A m)ᶜ
      have hB_m : MeasurableSet B := (MeasurableSet.iUnion hA_m).compl
      have hle1 : (stdNormalPi d).expect H ≤ (stdNormalPi d).expect (fun Z => ∑ m : Fin d, fm m Z) := by
        have h1 : ∀ Z, H Z ≤ (∑ m : Fin d, fm m Z) + if Z ∈ B then (1 : ℝ) else 0 := fun Z => by
          by_cases hZ : Z ∈ B
          · rw [if_pos hZ]
            have hnn : 0 ≤ ∑ m : Fin d, fm m Z := Finset.sum_nonneg fun m _ => by
              simp only [fm]; split_ifs
              · exact le_min zero_le_one (div_nonneg (rexp_pos _).le (mul_pos ht (hz m)).le)
              · exact le_rfl
            linarith [hH1 Z]
          · rw [if_neg hZ, add_zero, hsum_eq_ae Z (by simpa [B] using hZ)]
        -- Bound expect H via expect_mono + expect_add_fun on (∑ fm) and (if Z ∈ B then H Z else 0)!
        have hdom : (stdNormalPi d).expect H ≤
            (stdNormalPi d).expect (fun Z => (∑ m : Fin d, fm m Z) + if Z ∈ B then H Z else 0) := by
          refine (stdNormalPi d).expect_mono hH_m
            (measurable_add_real (measurable_finset_sum_real Finset.univ fun m _ => hfm_m m)
              (measurable_ite_real hB_m hH_m measurable_const)) fun Z => ?_
          by_cases hZ : Z ∈ B
          · rw [if_pos hZ]
            have hnn : 0 ≤ ∑ m : Fin d, fm m Z := Finset.sum_nonneg fun m _ => by
              simp only [fm]; split_ifs
              · exact le_min zero_le_one (div_nonneg (rexp_pos _).le (mul_pos ht (hz m)).le)
              · exact le_rfl
            linarith
          · rw [if_neg hZ, add_zero, hsum_eq_ae Z (by simpa [B] using hZ)]
        have hsum1 : ∀ Z, (∑ m : Fin d, fm m Z) + (if Z ∈ B then H Z else 0) ≤ 1 := fun Z => by
          by_cases hZ : Z ∈ B
          · rw [if_pos hZ]
            have h0 : ∑ m : Fin d, fm m Z = 0 := Finset.sum_eq_zero fun m _ => by
              have hnot : Z ∉ A m := fun hm => hZ (Set.mem_iUnion.mpr ⟨m, hm⟩)
              simp [fm, hnot]
            rw [h0, zero_add]; exact hH1 Z
          · rw [if_neg hZ, add_zero]; exact hsum_le1 Z
        rw [(stdNormalPi d).expect_add_fun
          (measurable_finset_sum_real Finset.univ fun m _ => hfm_m m)
          (measurable_ite_real hB_m hH_m measurable_const)
          (fun Z => Finset.sum_nonneg fun m _ => by
            simp only [fm]; split_ifs
            · exact le_min zero_le_one (div_nonneg (rexp_pos _).le (mul_pos ht (hz m)).le)
            · exact le_rfl)
          (fun Z => by split_ifs <;> [exact hH0 Z; exact le_rfl]) hsum1] at hdom
        have hB0 : (stdNormalPi d).expect (fun Z => if Z ∈ B then H Z else 0) = 0 := by
          apply le_antisymm _ ((stdNormalPi d).expect_nonneg (measurable_ite_real hB_m hH_m measurable_const))
          have hleB : (stdNormalPi d).expect (fun Z => if Z ∈ B then H Z else 0) ≤ (stdNormalPi d).prob B := by
            rw [← (stdNormalPi d).expect_indicator]
            exact (stdNormalPi d).expect_mono (measurable_ite_real hB_m hH_m measurable_const)
              (measurable_ite_real hB_m measurable_const measurable_const)
              (fun Z => by split_ifs <;> [exact hH1 Z; exact le_rfl])
          linarith [hcompl0]
        linarith
      have hle2 : (stdNormalPi d).expect (fun Z => ∑ m : Fin d, fm m Z) ≤ (stdNormalPi d).expect H := by
        refine (stdNormalPi d).expect_mono
          (measurable_finset_sum_real Finset.univ fun m _ => hfm_m m) hH_m fun Z => ?_
        by_cases hZ : Z ∈ ⋃ m : Fin d, A m
        · rw [hsum_eq_ae Z hZ]
        · have h0 : ∑ m : Fin d, fm m Z = 0 := Finset.sum_eq_zero fun m _ => by
            have hnot : Z ∉ A m := fun hm => hZ (Set.mem_iUnion.mpr ⟨m, hm⟩)
            simp [fm, hnot]
          rw [h0]; exact hH0 Z
      exact le_antisymm hle1 hle2
    change (stdNormalPi d).expect H = _
    rw [hH_eq_sum, (stdNormalPi d).expect_finset_sum_fun Finset.univ (fun m _ => hfm_m m)
      (fun m _ Z => by
        classical simp only [fm]; split_ifs
        · exact le_min zero_le_one (div_nonneg (rexp_pos _).le (mul_pos ht (hz m)).le)
        · exact le_rfl) hsum_le1]
    refine Finset.sum_congr rfl fun m _ => ?_
    -- Compute (stdNormalPi d).expect (fm m) via stdNormalPi_insertIdx m + expect_prod!
    rw [← (stdNormalPi_insertIdx m).expect_eq (hfm_m m), SubProbMeasure.expect_map]
    have hcomp_m : Measurable (fun p : ℝ × (Fin (d - 1) → ℝ) => fm m (insertIdx m p.1 p.2)) :=
      (hfm_m m).comp (measurable_insertIdx m)
    change (stdNormal.prod (stdNormalPi (d - 1))).expect (fun p => fm m (insertIdx m p.1 p.2)) = _
    rw [SubProbMeasure.expect_prod stdNormal (stdNormalPi (d - 1)) hcomp_m]
    refine stdNormal.expect_congr fun x => ?_
    let c_x : ℝ := min 1 (rexp (x - 1 / 2) / (t * z m))
    let box_x : Set (Fin (d - 1) → ℝ) :=
      {u : Fin (d - 1) → ℝ | ∀ i : Fin (d - 1), u i ∈ Set.Iio (x + rlog (z (deleteIdx m i) / z m))}
    have hbox_m : MeasurableSet box_x := by
      have : box_x = ⋂ i, (fun u : Fin (d - 1) → ℝ => u i) ⁻¹' Set.Iio (x + rlog (z (deleteIdx m i) / z m)) := by
        ext u; simp [box_x]
      rw [this]; exact MeasurableSet.iInter fun i => (measurable_pi_apply i) (measurableSet_Iio_real _)
    have hslice_eq : ∀ u : Fin (d - 1) → ℝ,
        fm m (insertIdx m x u) = c_x * (by classical exact if u ∈ box_x then (1 : ℝ) else 0) := fun u => by
      classical
      have hiff : insertIdx m x u ∈ A m ↔ u ∈ box_x := by
        simp only [A, box_x, Set.mem_setOf_eq, Set.mem_Iio, insertIdx_self]
        constructor
        · intro h i
          have hi := h (deleteIdx m i) (deleteIdx_ne m i)
          rw [insertIdx_deleteIdx] at hi
          rw [rlog_div (hz (deleteIdx m i)) (hz m)]
          linarith
        · intro h j hjm
          obtain ⟨i, rfl⟩ := deleteIdx_surjective m hjm
          have hi := h i
          rw [insertIdx_deleteIdx]
          rw [rlog_div (hz (deleteIdx m i)) (hz m)] at hi
          linarith
      simp only [fm, insertIdx_self, c_x, hiff]
      split_ifs <;> ring
    classical
    rw [(stdNormalPi (d - 1)).expect_congr hslice_eq,
      (stdNormalPi (d - 1)).expect_const_mul_fun
        (le_min zero_le_one (div_nonneg (rexp_pos _).le (mul_pos ht (hz m)).le)) (min_le_left _ _)
        (measurable_ite_real hbox_m measurable_const measurable_const)
        (fun _ => by split_ifs <;> norm_num) (fun _ => by split_ifs <;> norm_num),
      (stdNormalPi (d - 1)).expect_indicator,
      stdNormalPi, SubProbMeasure.iidSubProb_box stdNormal (fun i => measurableSet_Iio_real _)]
    have hprob_iio : ∀ i : Fin (d - 1),
        stdNormal.prob (Set.Iio (x + rlog (z (deleteIdx m i) / z m))) =
        normalCDF (x + rlog (z (deleteIdx m i) / z m)) := fun i =>
      probMeasureOfCDF_Iio _ _ _ _ _
    simp_rw [hprob_iio]
    change c_x * g m x = g m x * c_x
    ring
  -- Now take t → ∞!
  have ht_left := tailProb_tendsto_tailExp hd (nu0_marginal d) hz
  have ht_right : Tendsto (fun t : ℝ => ∑ m : Fin d,
      t * stdNormal.expect (fun x => g m x * min 1 (rexp (x - 1 / 2) / (t * z m))))
      atTop (𝓝 (huslerReissExponent (isoVariogram d) (isoVariogram_strict d).toVariogram z)) := by
    unfold huslerReissExponent
    refine tendsto_finset_sum Finset.univ fun m _ => ?_
    have hlim_m := stdNormal_tilted_expect_tendsto (hg_cont m) (hg0 m) (hg1 m) (hz m)
    -- Identify stdNormal.expect (fun y => g m (y + 1)) with gaussianCDF (hrCovMatrix (isoVariogram d) m) ...!
    have hgauss_eq : stdNormal.expect (fun y => g m (y + 1)) =
        gaussianCDF (hrCovMatrix (isoVariogram d) m)
          (hrCovMatrix_posSemidef (isoVariogram_strict d).toVariogram m)
          (fun i => rlog (z (deleteIdx m i) / z m) + isoVariogram d (deleteIdx m i) m / 2) := by
      have harg_eq : ∀ (y : ℝ) (i : Fin (d - 1)),
          y + 1 + rlog (z (deleteIdx m i) / z m) =
          y + (rlog (z (deleteIdx m i) / z m) + isoVariogram d (deleteIdx m i) m / 2) := fun y i => by
        simp [isoVariogram, deleteIdx_ne m i]; ring
      let u_thr : Fin (d - 1) → ℝ := fun i =>
        rlog (z (deleteIdx m i) / z m) + isoVariogram d (deleteIdx m i) m / 2
      have hbox_eq : ∀ y : ℝ, g m (y + 1) =
          (stdNormalPi (d - 1)).prob {u : Fin (d - 1) → ℝ | ∀ i, u i ≤ y + u_thr i} := fun y => by
        have hbox : {u : Fin (d - 1) → ℝ | ∀ i, u i ≤ y + u_thr i} =
            {u : Fin (d - 1) → ℝ | ∀ i, u i ∈ Set.Iic (y + u_thr i)} := rfl
        rw [hbox, stdNormalPi, SubProbMeasure.iidSubProb_box stdNormal (fun i => measurableSet_Iic_real _)]
        simp only [g, u_thr, stdNormal_Iic]
        refine Finset.prod_congr rfl fun i _ => congrArg normalCDF (harg_eq y i)
      rw [stdNormal.expect_congr hbox_eq]
      change (stdNormal.prod (stdNormalPi (d - 1))).prob
        {p : ℝ × (Fin (d - 1) → ℝ) | ∀ i : Fin (d - 1), p.2 i ≤ p.1 + u_thr i} = _
      have hset_m : MeasurableSet {Z : Fin d → ℝ | ∀ i : Fin (d - 1), Z (deleteIdx m i) - Z m ≤ u_thr i} := by
        have : {Z : Fin d → ℝ | ∀ i : Fin (d - 1), Z (deleteIdx m i) - Z m ≤ u_thr i} =
            ⋂ i, (fun Z : Fin d → ℝ => Z (deleteIdx m i) - Z m) ⁻¹' Set.Iic (u_thr i) := by ext Z; simp
        rw [this]
        exact MeasurableSet.iInter fun i =>
          (measurable_sub_real (measurable_pi_apply (deleteIdx m i)) (measurable_pi_apply m)) (measurableSet_Iic_real _)
      have hpre : (fun p : ℝ × (Fin (d - 1) → ℝ) => insertIdx m p.1 p.2) ⁻¹'
          {Z : Fin d → ℝ | ∀ i : Fin (d - 1), Z (deleteIdx m i) - Z m ≤ u_thr i} =
          {p : ℝ × (Fin (d - 1) → ℝ) | ∀ i : Fin (d - 1), p.2 i ≤ p.1 + u_thr i} := by
        ext ⟨y, u⟩
        simp only [Set.mem_preimage, Set.mem_setOf_eq, insertIdx_self, insertIdx_deleteIdx]
        refine forall_congr' fun i => by constructor <;> intro h <;> linarith
      rw [← hpre]
      have h1 := stdNormalPi_insertIdx m _ hset_m
      change (stdNormal.prod (stdNormalPi (d - 1))).prob _ =
        (stdNormalPi d).prob {Z : Fin d → ℝ | ∀ i : Fin (d - 1), Z (deleteIdx m i) - Z m ≤ u_thr i} at h1
      rw [h1]
      have h2 := isoVariogram_hrCov_realization m {v : Fin (d - 1) → ℝ | ∀ i, v i ≤ u_thr i} (by
        have : {v : Fin (d - 1) → ℝ | ∀ i, v i ≤ u_thr i} = ⋂ i, (fun v : Fin (d - 1) → ℝ => v i) ⁻¹' Set.Iic (u_thr i) := by
          ext v; simp
        rw [this]; exact MeasurableSet.iInter fun i => (measurable_pi_apply i) (measurableSet_Iic_real _))
      exact h2
    rwa [hgauss_eq] at hlim_m
  refine tendsto_nhds_unique ht_left (ht_right.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [hdecomp t ht, Finset.mul_sum]

end SpectralLawsAndTilting

/-! ### Section 5B: Standard Exponential Law `exp1` & Strict Bivariate Asymmetry of `nu1` -/

section AsymmetricTailExponent

lemma measurable_rlog : Measurable rlog := by
  rw [measurable_real_iff]
  intro c
  by_cases hc : 0 ≤ c
  · have hset : {x : ℝ | c < rlog x} = Set.Ioi (rexp c) := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_Ioi]
      constructor
      · intro h
        have hx : 0 < x := by
          by_contra hle; push_neg at hle
          have h0 : rlog x = 0 := by unfold rlog; rw [dif_neg (not_lt.mpr hle)]
          linarith
        have := rexp_strictMono h
        rwa [rexp_rlog hx] at this
      · intro h
        have hx : 0 < x := lt_trans (rexp_pos c) h
        rw [← rlog_rexp c]
        exact rlog_strictMonoOn (rexp_pos c) hx h
    rw [hset]; exact measurableSet_Ioi_real _
  · push_neg at hc
    have hset : {x : ℝ | c < rlog x} = Set.Iic 0 ∪ Set.Ioi (rexp c) := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
      constructor
      · intro h
        by_cases hx : x ≤ 0
        · exact Or.inl hx
        · right
          have hxpos : 0 < x := lt_of_not_ge hx
          have := rexp_strictMono h
          rwa [rexp_rlog hxpos] at this
      · rintro (hx | hx)
        · have h0 : rlog x = 0 := by unfold rlog; rw [dif_neg (not_lt.mpr hx)]
          linarith
        · have hxpos : 0 < x := lt_trans (rexp_pos c) hx
          rw [← rlog_rexp c]
          exact rlog_strictMonoOn (rexp_pos c) hxpos hx
    rw [hset]; exact (measurableSet_Iic_real 0).union (measurableSet_Ioi_real _)

/-- Standard `Exp(1)` CDF: `0` for `x ≤ 0`, `1 - exp(-x)` for `x > 0`. -/
noncomputable def exp1CDF (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else 1 - rexp (-x)

lemma exp1CDF_eq_max (x : ℝ) : exp1CDF x = 1 - rexp (-(max 0 x)) := by
  unfold exp1CDF
  by_cases hx : x ≤ 0
  · rw [if_pos hx, max_eq_left hx, neg_zero, rexp_zero, sub_self]
  · rw [if_neg hx, max_eq_right (le_of_not_ge hx)]

lemma exp1CDF_mono : Monotone exp1CDF := by
  intro x y hxy
  rw [exp1CDF_eq_max, exp1CDF_eq_max]
  have h1 : -(max 0 y) ≤ -(max 0 x) := neg_le_neg (max_le_max_left 0 hxy)
  linarith [rexp_strictMono.monotone h1]

lemma exp1CDF_continuous : Continuous exp1CDF := by
  have heq : exp1CDF = fun x => 1 - rexp (-(max 0 x)) := funext exp1CDF_eq_max
  rw [heq]
  exact continuous_const.sub (rexp_continuous.comp (continuous_neg.comp (continuous_const.max continuous_id)))

lemma exp1CDF_tendsto_atBot : Tendsto exp1CDF atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
  simp [exp1CDF, hx]

lemma exp1CDF_tendsto_atTop : Tendsto exp1CDF atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => 1 - rexp (-x)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (rexp_tendsto_atBot.comp tendsto_neg_atTop_atBot)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp [exp1CDF, not_le.mpr hx]

/-- Exact standard `Exp(1)` probability measure on `ℝ`. -/
noncomputable def exp1 : SubProbMeasure ℝ :=
  probMeasureOfCDF exp1CDF exp1CDF_mono exp1CDF_continuous exp1CDF_tendsto_atBot exp1CDF_tendsto_atTop

lemma exp1_univ : exp1.prob Set.univ = 1 := probMeasureOfCDF_univ _ _ _ _
lemma exp1_Iic (x : ℝ) : exp1.prob (Set.Iic x) = exp1CDF x := probMeasureOfCDF_Iic _ _ _ _ x
lemma exp1_Ioi (x : ℝ) : exp1.prob (Set.Ioi x) = 1 - exp1CDF x := probMeasureOfCDF_Ioi _ _ _ _ x
lemma exp1_Ioc {a b : ℝ} (hab : a ≤ b) : exp1.prob (Set.Ioc a b) = exp1CDF b - exp1CDF a :=
  probMeasureOfCDF_Ioc _ _ _ _ hab

lemma exp1_Ioi_of_nonneg {x : ℝ} (hx : 0 ≤ x) : exp1.prob (Set.Ioi x) = rexp (-x) := by
  rw [exp1_Ioi, exp1CDF_eq_max, max_eq_right hx]; ring

/-- Pushforward of `pareto1` by `rlog` is exact `exp1`. -/
lemma pareto1_map_rlog_eq_exp1 :
    SubProbEq (pareto1.map rlog measurable_rlog) exp1 := by
  refine SubProbMeasure.ext_of_Iic (pareto1_univ.trans exp1_univ.symm) fun c => ?_
  rw [exp1_Iic]
  change pareto1.prob {r : ℝ | rlog r ≤ c} = exp1CDF c
  by_cases hc : c ≤ 0
  · rw [exp1CDF, if_pos hc]
    have hsub : {r : ℝ | rlog r ≤ c} ⊆ Set.Iic 1 := by
      intro r hr
      simp only [Set.mem_setOf_eq] at hr
      simp only [Set.mem_Iic]
      by_contra hgt; push_neg at hgt
      have hpos : 0 < r := lt_trans one_pos hgt
      have hlt : 0 < rlog r := by
        rw [← rlog_one]; exact rlog_strictMonoOn (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr hpos) hgt
      linarith
    have h1 : pareto1.prob (Set.Iic 1) = 0 := by rw [pareto1_Iic]; simp [paretoCDF]
    exact le_antisymm (le_trans (pareto1.prob_mono (measurable_rlog (measurableSet_Iic_real c))
      (measurableSet_Iic_real 1) hsub) h1.le) (pareto1.prob_nonneg _)
  · push_neg at hc
    have hset : {r : ℝ | rlog r ≤ c} = Set.Iic (rexp c) := by
      ext r; simp only [Set.mem_setOf_eq, Set.mem_Iic]
      constructor
      · intro hr
        by_cases hr0 : r ≤ 0
        · linarith [rexp_pos c]
        · push_neg at hr0
          have := rexp_strictMono.monotone hr
          rwa [rexp_rlog hr0] at this
      · intro hr
        by_cases hr0 : r ≤ 0
        · have h0 : rlog r = 0 := by unfold rlog; rw [dif_neg (not_lt.mpr hr0)]
          linarith
        · push_neg at hr0
          rw [← rlog_rexp c]
          exact rlog_strictMonoOn.monotoneOn hr0 (rexp_pos c) hr
    have hgt1 : 1 < rexp c := by rw [← rexp_zero]; exact rexp_strictMono hc
    rw [hset, pareto1_Iic, paretoCDF, if_neg (not_le.mpr hgt1), exp1CDF, if_neg (not_le.mpr hc),
      rexp_neg, one_div]

/-- Exact Riemann integral formula for `exp1.expect g` on continuous `g : ℝ → [0, 1]` vanishing on `[B, ∞)`. -/
lemma exp1_expect_continuous {g : ℝ → ℝ} {B : ℝ} (hB : 0 < B)
    (hg_cont : Continuous g) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hsupp : ∀ x, B ≤ x → g x = 0) :
    exp1.expect g = riemannInt (fun x => g x * rexp (-x)) 0 B := by
  have hg_meas : Measurable g := measurable_of_continuous_real hg_cont
  have hB_le : (0 : ℝ) ≤ B := hB.le
  have hfg_cont : Continuous (fun x => g x * rexp (-x)) :=
    hg_cont.mul (rexp_continuous.comp continuous_neg)
  have hg_uc : UniformContinuousOn g (Set.Icc 0 B) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
  have hw_uc : UniformContinuousOn (fun x => rexp (-x)) (Set.Icc 0 B) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (rexp_continuous.comp continuous_neg).continuousOn
  -- Replace g by g_pos = if 0 < x then g x else 0 (equal exp1.expect since exp1(Iic 0) = 0)!
  classical
  let g_pos : ℝ → ℝ := fun x => if x ∈ Set.Ioi (0 : ℝ) then g x else 0
  have hgpos_m : Measurable g_pos := measurable_ite_real (measurableSet_Ioi_real 0) hg_meas measurable_const
  have hIic0 : exp1.prob (Set.Iic 0) = 0 := by rw [exp1_Iic]; simp [exp1CDF]
  have hexp_eq_pos : exp1.expect g = exp1.expect g_pos := by
    apply le_antisymm
    · let g_neg : ℝ → ℝ := fun x => if x ∈ Set.Iic (0 : ℝ) then g x else 0
      have hgneg_m : Measurable g_neg := measurable_ite_real (measurableSet_Iic_real 0) hg_meas measurable_const
      have hsum : g = fun x => g_pos x + g_neg x := by
        ext x; simp only [g_pos, g_neg, Set.mem_Ioi, Set.mem_Iic]
        rcases lt_or_ge 0 x with h | h <;> simp [h, not_lt.mpr, not_le.mpr]
      have hadd := exp1.expect_add_fun hgpos_m hgneg_m
        (fun x => by simp only [g_pos]; split_ifs <;> [exact hg0 x; exact le_rfl])
        (fun x => by simp only [g_neg]; split_ifs <;> [exact hg0 x; exact le_rfl])
        (fun x => by rw [← congrFun hsum x]; exact hg1 x)
      have hneg0 : exp1.expect g_neg = 0 := by
        apply le_antisymm _ (exp1.expect_nonneg hgneg_m)
        have h1 : exp1.expect g_neg ≤ exp1.prob (Set.Iic 0) := by
          rw [← exp1.expect_indicator]
          exact exp1.expect_mono hgneg_m (measurable_ite_real (measurableSet_Iic_real 0) measurable_const measurable_const)
            (fun x => by simp only [g_neg]; split_ifs <;> [exact hg1 x; exact le_rfl])
        linarith
      rw [hsum, hadd, hneg0, add_zero]
    · exact exp1.expect_mono hgpos_m hg_meas fun x => by
        simp only [g_pos]; split_ifs <;> [exact le_rfl; exact hg0 x]
  rw [hexp_eq_pos]
  refine eq_of_forall_dist_le fun ε hε => ?_
  rw [Real.dist_eq]
  obtain ⟨δ₁, hδ₁, huc₁⟩ := Metric.uniformContinuousOn_iff.mp hg_uc (min (ε / 3) (ε / (6 * B))) (by positivity)
  obtain ⟨δ₂, hδ₂, huc₂⟩ := Metric.uniformContinuousOn_iff.mp hw_uc (ε / (6 * B)) (by positivity)
  have hriem := unifSum_tendsto hB_le hfg_cont.continuousOn
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hriem (ε / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (B / min δ₁ δ₂)
  let N := max (max N₁ N₂) 1
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_ge1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN_ge2 : N₂ ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hmesh_lt : B / (N : ℝ) < min δ₁ δ₂ := by
    have hmin_pos : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
    have hN_gt : B / min δ₁ δ₂ < (N : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hN_ge2)
    rw [div_lt_iff₀ hNr]
    have := (div_lt_iff₀ hmin_pos).mp hN_gt
    linarith
  have hmesh_δ₁ : B / (N : ℝ) < δ₁ := lt_of_lt_of_le hmesh_lt (min_le_left _ _)
  have hmesh_δ₂ : B / (N : ℝ) < δ₂ := lt_of_lt_of_le hmesh_lt (min_le_right _ _)
  let xpt : ℕ → ℝ := fun k => (k : ℝ) * B / (N : ℝ)
  have hxpt_step : ∀ k : ℕ, xpt (k + 1) - xpt k = B / (N : ℝ) := fun k => by
    simp only [xpt]; push_cast; ring
  have hxpt_mono : ∀ k : ℕ, xpt k ≤ xpt (k + 1) := fun k => by
    linarith [hxpt_step k, div_pos hB hNr]
  have hxpt_mem : ∀ k ≤ N, xpt k ∈ Set.Icc 0 B := fun k hk => by
    have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    simp only [xpt, Set.mem_Icc]
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hNr]
    have := mul_le_mul_of_nonneg_right hk' hB.le
    linarith
  let s : ℝ → ℝ := fun x =>
    ∑ k ∈ Finset.range N, if x ∈ Set.Ioc (xpt k) (xpt (k + 1)) then g (xpt (k + 1)) else 0
  have hs_meas : Measurable s :=
    measurable_finset_sum_real _ fun k _ =>
      measurable_ite_real (measurableSet_Ioc_real _ _) measurable_const measurable_const
  have hIoc_disj : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ →
      Disjoint (Set.Ioc (xpt k₁) (xpt (k₁ + 1))) (Set.Ioc (xpt k₂) (xpt (k₂ + 1))) := by
    intro k₁ k₂ hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact (this k₂ k₁ hne.symm (by omega)).symm
    rw [Set.disjoint_left]; intro x h1 h2
    have hle : xpt (k₁ + 1) ≤ xpt k₂ := by
      simp only [xpt]
      have hcast : ((k₁ + 1 : ℕ) : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast (by omega : k₁ + 1 ≤ k₂)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcast hB.le) hNr.le
    linarith [h1.2, h2.1]
  have hs_range : ∀ x : ℝ, 0 ≤ s x ∧ s x ≤ 1 := fun x => by
    constructor
    · exact Finset.sum_nonneg fun k _ => by split_ifs <;> [exact hg0 _; exact le_rfl]
    · by_cases hex : ∃ k ∈ Finset.range N, x ∈ Set.Ioc (xpt k) (xpt (k + 1))
      · obtain ⟨k, hk, hxk⟩ := hex
        have hsingle : s x = g (xpt (k + 1)) := by
          simp only [s]; rw [Finset.sum_eq_single k]
          · simp [hxk]
          · intro j _ hjk
            have hnot : x ∉ Set.Ioc (xpt j) (xpt (j + 1)) :=
              Set.disjoint_left.mp (hIoc_disj k j hjk.symm) hxk
            simp [hnot]
          · intro hk'; exact (hk' hk).elim
        rw [hsingle]; exact hg1 _
      · push_neg at hex
        have h0 : s x = 0 := Finset.sum_eq_zero fun k hk => by simp [hex k hk]
        rw [h0]; exact zero_le_one
  have hgs_diff : ∀ x : ℝ, |g_pos x - s x| ≤ ε / 3 := by
    intro x
    by_cases hx : x ∈ Set.Ioc 0 B
    · have hxpos : x ∈ Set.Ioi (0 : ℝ) := hx.1
      have hgp : g_pos x = g x := if_pos hxpos
      rw [hgp]
      have hex : ∃ k ∈ Finset.range N, x ∈ Set.Ioc (xpt k) (xpt (k + 1)) := by
        let K := Nat.ceil (x * (N : ℝ) / B) - 1
        have harg_pos : 0 < x * (N : ℝ) / B := div_pos (mul_pos hx.1 hNr) hB
        have hceil_pos : 1 ≤ Nat.ceil (x * (N : ℝ) / B) :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr harg_pos).ne'
        have harg_le : x * (N : ℝ) / B ≤ (N : ℝ) := by
          rw [div_le_iff₀ hB]
          have := mul_le_mul_of_nonneg_right hx.2 hNr.le
          linarith
        have hceil_le : Nat.ceil (x * (N : ℝ) / B) ≤ N := Nat.ceil_le.mpr harg_le
        refine ⟨K, Finset.mem_range.mpr (by omega), ?_, ?_⟩
        · have hlt : K < Nat.ceil (x * (N : ℝ) / B) := by omega
          have hlt' : (K : ℝ) < x * (N : ℝ) / B := Nat.lt_ceil.mp hlt
          simp only [xpt]
          have h1 : (K : ℝ) * B < x * (N : ℝ) := (lt_div_iff₀ hB).mp hlt'
          exact (div_lt_iff₀ hNr).mpr h1
        · have hK1 : ((K + 1 : ℕ) : ℝ) = (Nat.ceil (x * (N : ℝ) / B) : ℝ) := by
            have : K + 1 = Nat.ceil (x * (N : ℝ) / B) := by omega
            exact_mod_cast this
          have hge : x * (N : ℝ) / B ≤ ((K + 1 : ℕ) : ℝ) := by rw [hK1]; exact Nat.le_ceil _
          simp only [xpt]
          have h1 : x * (N : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * B := (div_le_iff₀ hB).mp hge
          exact (le_div_iff₀ hNr).mpr h1
      obtain ⟨k, hk, hxk⟩ := hex
      have hsingle : s x = g (xpt (k + 1)) := by
        simp only [s]; rw [Finset.sum_eq_single k]
        · simp [hxk]
        · intro j _ hjk
          have hnot : x ∉ Set.Ioc (xpt j) (xpt (j + 1)) :=
            Set.disjoint_left.mp (hIoc_disj k j hjk.symm) hxk
          simp [hnot]
        · intro hk'; exact (hk' hk).elim
      rw [hsingle]
      have hk_lt : k < N := Finset.mem_range.mp hk
      have hdist : dist x (xpt (k + 1)) < δ₁ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxk.2)]
        have : xpt (k + 1) - x < xpt (k + 1) - xpt k := by linarith [hxk.1]
        linarith [hxpt_step k]
      have hlt_uc := huc₁ x ⟨hx.1.le, hx.2⟩ (xpt (k + 1)) (hxpt_mem (k + 1) hk_lt) hdist
      rw [Real.dist_eq] at hlt_uc
      exact le_of_lt (lt_of_lt_of_le hlt_uc (min_le_left _ _))
    · have hg0x : g_pos x = 0 := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
        rcases hx with hle | hgt
        · simp [g_pos, not_lt.mpr hle]
        · simp only [g_pos, hsupp x hgt.le, ite_self]
      have hs0x : s x = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk_lt : k < N := Finset.mem_range.mp hk
        have hnot : x ∉ Set.Ioc (xpt k) (xpt (k + 1)) := fun hxk => hx ⟨by
          have := (hxpt_mem k hk_lt.le).1; linarith [hxk.1],
          le_trans hxk.2 (hxpt_mem (k + 1) hk_lt).2⟩
        simp [hnot]
      rw [hg0x, hs0x, sub_zero, abs_zero]; linarith
  have hpart1 : |exp1.expect g_pos - exp1.expect s| ≤ ε / 3 := by
    rw [abs_le]; constructor
    · have hle := exp1.expect_add_const_le hs_meas hgpos_m (by linarith : 0 ≤ ε / 3)
        (fun x => by linarith [(abs_le.mp (hgs_diff x)).1]) (fun x => (hs_range x).1)
        (fun x => by simp only [g_pos]; split_ifs <;> [exact hg0 x; exact le_rfl])
        (fun x => by simp only [g_pos]; split_ifs <;> [exact hg1 x; exact zero_le_one])
      rw [exp1_univ, mul_one] at hle; linarith
    · have hle := exp1.expect_add_const_le hgpos_m hs_meas (by linarith : 0 ≤ ε / 3)
        (fun x => by linarith [(abs_le.mp (hgs_diff x)).2])
        (fun x => by simp only [g_pos]; split_ifs <;> [exact hg0 x; exact le_rfl])
        (fun x => (hs_range x).1) (fun x => (hs_range x).2)
      rw [exp1_univ, mul_one] at hle; linarith
  have hs_exp : exp1.expect s = ∑ k ∈ Finset.range N,
      g (xpt (k + 1)) * riemannInt (fun x => rexp (-x)) (xpt k) (xpt (k + 1)) := by
    have hsum := exp1.expect_finset_sum_fun (Finset.range N)
      (f := fun k x => if x ∈ Set.Ioc (xpt k) (xpt (k + 1)) then g (xpt (k + 1)) else 0)
      (fun k _ => measurable_ite_real (measurableSet_Ioc_real _ _) measurable_const measurable_const)
      (fun k _ x => by dsimp only; split_ifs <;> [exact hg0 _; exact le_rfl])
      (fun x => (hs_range x).2)
    rw [hsum]
    refine Finset.sum_congr rfl fun k hk => ?_
    dsimp only
    have hk_lt : k < N := Finset.mem_range.mp hk
    have hconst : (fun x => if x ∈ Set.Ioc (xpt k) (xpt (k + 1)) then g (xpt (k + 1)) else 0) =
        fun x => g (xpt (k + 1)) * (if x ∈ Set.Ioc (xpt k) (xpt (k + 1)) then (1 : ℝ) else 0) := by
      ext x; split_ifs <;> ring
    rw [hconst, exp1.expect_const_mul_fun (hg0 _) (hg1 _)
      (measurable_ite_real (measurableSet_Ioc_real _ _) measurable_const measurable_const)
      (fun _ => by split_ifs <;> norm_num) (fun _ => by split_ifs <;> norm_num),
      exp1.expect_indicator, exp1_Ioc (hxpt_mono k), riemannInt_rexp_neg (hxpt_mono k)]
    have h1 : 0 ≤ xpt k := (hxpt_mem k hk_lt.le).1
    have h2 : 0 ≤ xpt (k + 1) := (hxpt_mem (k + 1) hk_lt).1
    rw [exp1CDF_eq_max, exp1CDF_eq_max, max_eq_right h1, max_eq_right h2]
    ring
  have hpart2 : |exp1.expect s - unifSum (fun x => g x * rexp (-x)) 0 B N| ≤ ε / 3 := by
    rw [hs_exp]
    have hriem_eq : unifSum (fun x => g x * rexp (-x)) 0 B N =
        ∑ k ∈ Finset.range N, (B / (N : ℝ)) * (g (xpt k) * rexp (-(xpt k))) := by
      unfold unifSum
      rw [sub_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by simp only [xpt, zero_add]
    rw [hriem_eq, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ k ∈ Finset.range N,
        |g (xpt (k + 1)) * riemannInt (fun x => rexp (-x)) (xpt k) (xpt (k + 1)) -
          (B / (N : ℝ)) * (g (xpt k) * rexp (-(xpt k)))| ≤
        (B / (N : ℝ)) * (ε / (3 * B)) := by
      intro k hk
      have hk_lt : k < N := Finset.mem_range.mp hk
      have hint_diff : |riemannInt (fun x => rexp (-x)) (xpt k) (xpt (k + 1)) -
          (B / (N : ℝ)) * rexp (-(xpt k))| ≤ (B / (N : ℝ)) * (ε / (6 * B)) := by
        have hconst : (B / (N : ℝ)) * rexp (-(xpt k)) =
            riemannInt (fun _ => rexp (-(xpt k))) (xpt k) (xpt (k + 1)) := by
          rw [riemannInt_const, hxpt_step k]; ring
        have hrexp_cont : ContinuousOn (fun x : ℝ => rexp (-x)) (Set.Icc (xpt k) (xpt (k + 1))) :=
          (rexp_continuous.comp continuous_neg).continuousOn
        rw [hconst, ← riemannInt_sub (f := fun x => rexp (-x)) (g := fun _ => rexp (-(xpt k)))
          (hxpt_mono k) hrexp_cont continuousOn_const]
        refine le_trans (riemannInt_abs_le (hxpt_mono k) (hrexp_cont.sub continuousOn_const)) ?_
        have hmono := riemannInt_mono (f := fun x => |rexp (-x) - rexp (-(xpt k))|)
          (g := fun _ => ε / (6 * B)) (hxpt_mono k)
          (continuous_abs.comp_continuousOn (hrexp_cont.sub (continuousOn_const (c := rexp (-(xpt k))))))
          continuousOn_const fun x hx => ?_
        · rw [riemannInt_const, hxpt_step k] at hmono
          linarith
        · have hx_mem : x ∈ Set.Icc 0 B := ⟨le_trans (hxpt_mem k hk_lt.le).1 hx.1, le_trans hx.2 (hxpt_mem (k + 1) hk_lt).2⟩
          have hdist : dist x (xpt k) < δ₂ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
            have : x - xpt k ≤ xpt (k + 1) - xpt k := by linarith [hx.2]
            linarith [hxpt_step k]
          exact le_of_lt (by simpa [Real.dist_eq] using huc₂ x hx_mem (xpt k) (hxpt_mem k hk_lt.le) hdist)
      have hg_diff : |g (xpt (k + 1)) - g (xpt k)| ≤ ε / (6 * B) := by
        have hdist : dist (xpt (k + 1)) (xpt k) < δ₁ := by
          rw [Real.dist_eq, hxpt_step k, abs_of_pos (div_pos hB hNr)]; exact hmesh_δ₁
        have hlt := huc₁ (xpt (k + 1)) (hxpt_mem (k + 1) hk_lt) (xpt k) (hxpt_mem k hk_lt.le) hdist
        rw [Real.dist_eq] at hlt
        exact le_of_lt (lt_of_lt_of_le hlt (min_le_right _ _))
      have hexp_le1 : rexp (-(xpt k)) ≤ 1 := by
        rw [← rexp_zero]; exact rexp_strictMono.monotone (by linarith [(hxpt_mem k hk_lt.le).1])
      have hdecomp : g (xpt (k + 1)) * riemannInt (fun x => rexp (-x)) (xpt k) (xpt (k + 1)) -
          (B / (N : ℝ)) * (g (xpt k) * rexp (-(xpt k))) =
          g (xpt (k + 1)) * (riemannInt (fun x => rexp (-x)) (xpt k) (xpt (k + 1)) -
            (B / (N : ℝ)) * rexp (-(xpt k))) +
          ((B / (N : ℝ)) * rexp (-(xpt k))) * (g (xpt (k + 1)) - g (xpt k)) := by ring
      rw [hdecomp]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hg0 _),
        abs_of_nonneg (mul_nonneg (div_nonneg hB.le hNr.le) (rexp_pos _).le)]
      have h1 : g (xpt (k + 1)) * |riemannInt (fun x => rexp (-x)) (xpt k) (xpt (k + 1)) -
          (B / (N : ℝ)) * rexp (-(xpt k))| ≤ 1 * ((B / (N : ℝ)) * (ε / (6 * B))) :=
        mul_le_mul (hg1 _) hint_diff (abs_nonneg _) zero_le_one
      have h2 : (B / (N : ℝ)) * rexp (-(xpt k)) * |g (xpt (k + 1)) - g (xpt k)| ≤
          ((B / (N : ℝ)) * 1) * (ε / (6 * B)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp_le1 (div_nonneg hB.le hNr.le)) hg_diff (abs_nonneg _)
          (by positivity)
      have hsum_eq : 1 * ((B / (N : ℝ)) * (ε / (6 * B))) + ((B / (N : ℝ)) * 1) * (ε / (6 * B)) =
          (B / (N : ℝ)) * (ε / (3 * B)) := by ring
      linarith
    calc ∑ k ∈ Finset.range N,
            |g (xpt (k + 1)) * riemannInt (fun x => rexp (-x)) (xpt k) (xpt (k + 1)) -
              (B / (N : ℝ)) * (g (xpt k) * rexp (-(xpt k)))|
        ≤ ∑ _k ∈ Finset.range N, ((B / (N : ℝ)) * (ε / (3 * B))) := Finset.sum_le_sum hterm
      _ = (N : ℝ) * ((B / (N : ℝ)) * (ε / (3 * B))) := by simp
      _ = ε / 3 := by field_simp [hNr.ne', hB.ne']
  have hpart3 : |unifSum (fun x => g x * rexp (-x)) 0 B N - riemannInt (fun x => g x * rexp (-x)) 0 B| ≤ ε / 3 :=
    le_of_lt (by simpa [Real.dist_eq] using hN₁ N hN_ge1)
  have htri : exp1.expect g_pos - riemannInt (fun x => g x * rexp (-x)) 0 B =
      (exp1.expect g_pos - exp1.expect s) +
      (exp1.expect s - unifSum (fun x => g x * rexp (-x)) 0 B N) +
      (unifSum (fun x => g x * rexp (-x)) 0 B N - riemannInt (fun x => g x * rexp (-x)) 0 B) := by ring
  rw [htri]
  refine le_trans (abs_add_le _ _) ?_
  refine le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_
  linarith

/-! #### Exact Joint Tail Probability `asymSurv`, Antisymmetry `asymDiff` & Strict Bivariate Asymmetry of `nu1` -/

/-- Exact joint survival probability `p(a, b) = P(Z₀ > a ∧ Y₁ > b)` for the asymmetric spectral pair `(Z₀, Y₁)`. -/
noncomputable def asymSurv (a b : ℝ) : ℝ :=
  let Sa := 1 - normalCDF a
  let Sb := 1 - normalCDF b
  if 0 ≤ a then Sa * (2 * Sb - Sb ^ 2) else Sb - Sb ^ 2 + Sa * Sb ^ 2

/-- Asymmetry discrepancy `h(a, b) = p(a, b) - p(b, a)`. -/
noncomputable def asymDiff (a b : ℝ) : ℝ :=
  asymSurv a b - asymSurv b a

lemma asymSurv_nonneg (a b : ℝ) : 0 ≤ asymSurv a b := by
  unfold asymSurv
  have hSa0 : 0 ≤ 1 - normalCDF a := sub_nonneg.mpr (normalCDF_lt_one a).le
  have hSb0 : 0 ≤ 1 - normalCDF b := sub_nonneg.mpr (normalCDF_lt_one b).le
  have hSb1 : 1 - normalCDF b ≤ 1 := by linarith [normalCDF_pos b]
  split_ifs
  · refine mul_nonneg hSa0 ?_
    have : (1 - normalCDF b) ^ 2 ≤ 1 - normalCDF b := by nlinarith
    linarith
  · have : (1 - normalCDF b) ^ 2 ≤ 1 - normalCDF b := by nlinarith
    have h2 : 0 ≤ (1 - normalCDF a) * (1 - normalCDF b) ^ 2 := mul_nonneg hSa0 (sq_nonneg _)
    linarith

lemma asymSurv_le_one (a b : ℝ) : asymSurv a b ≤ 1 := by
  unfold asymSurv
  dsimp only
  have hSa0 : 0 ≤ 1 - normalCDF a := sub_nonneg.mpr (normalCDF_lt_one a).le
  have hSa1 : 1 - normalCDF a ≤ 1 := by linarith [normalCDF_pos a]
  have hSb0 : 0 ≤ 1 - normalCDF b := sub_nonneg.mpr (normalCDF_lt_one b).le
  have hSb1 : 1 - normalCDF b ≤ 1 := by linarith [normalCDF_pos b]
  split_ifs
  · have h1 : 2 * (1 - normalCDF b) - (1 - normalCDF b) ^ 2 = 1 - (normalCDF b) ^ 2 := by ring
    rw [h1]
    have h2 : 1 - (normalCDF b) ^ 2 ≤ 1 := by linarith [sq_nonneg (normalCDF b)]
    have h3 : 0 ≤ 1 - (normalCDF b) ^ 2 := by nlinarith [normalCDF_pos b, normalCDF_lt_one b]
    exact mul_le_one₀ hSa1 h3 h2
  · have h1 : (1 - normalCDF a) * (1 - normalCDF b) ^ 2 ≤ 1 * (1 - normalCDF b) ^ 2 :=
      mul_le_mul_of_nonneg_right hSa1 (sq_nonneg _)
    linarith

lemma asymSurv_continuous : Continuous (fun p : ℝ × ℝ => asymSurv p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => asymSurv p.1 p.2) = fun p =>
      let Sa := 1 - normalCDF p.1
      let Sb := 1 - normalCDF p.2
      min (1 / 2) Sa * (2 * Sb - Sb ^ 2) + max 0 (Sa - 1 / 2) * Sb ^ 2 := by
    ext ⟨a, b⟩
    simp only [asymSurv]
    have hSa_half : 0 ≤ a ↔ 1 - normalCDF a ≤ 1 / 2 := by
      constructor
      · intro ha; linarith [normalCDF_strictMono.monotone ha, normalCDF_zero]
      · intro h; by_contra hlt; push_neg at hlt
        linarith [normalCDF_strictMono hlt, normalCDF_zero]
    by_cases ha : 0 ≤ a
    · have hle : 1 - normalCDF a ≤ 1 / 2 := hSa_half.mp ha
      rw [if_pos ha, min_eq_right hle, max_eq_left (by linarith)]; ring
    · have hgt : 1 / 2 < 1 - normalCDF a := by
        by_contra hle; push_neg at hle; exact ha (hSa_half.mpr hle)
      rw [if_neg ha, min_eq_left hgt.le, max_eq_right (by linarith)]; ring
  rw [heq]
  have hSa : Continuous (fun p : ℝ × ℝ => 1 - normalCDF p.1) :=
    continuous_const.sub (normalCDF_continuous.comp continuous_fst)
  have hSb : Continuous (fun p : ℝ × ℝ => 1 - normalCDF p.2) :=
    continuous_const.sub (normalCDF_continuous.comp continuous_snd)
  exact ((continuous_const.min hSa).mul ((continuous_const.mul hSb).sub (hSb.pow 2))).add
    ((continuous_const.max (hSa.sub continuous_const)).mul (hSb.pow 2))

lemma asymDiff_continuous : Continuous (fun p : ℝ × ℝ => asymDiff p.1 p.2) :=
  asymSurv_continuous.sub (asymSurv_continuous.comp continuous_swap)

/-- Exact reflection antisymmetry: `h(-b, -a) = -h(a, b)` for ALL `a < b`! -/
lemma asymDiff_reflect {a b : ℝ} (hab : a < b) : asymDiff (-b) (-a) = -asymDiff a b := by
  unfold asymDiff asymSurv
  have hSna : 1 - normalCDF (-a) = normalCDF a := by rw [normalCDF_neg]; ring
  have hSnb : 1 - normalCDF (-b) = normalCDF b := by rw [normalCDF_neg]; ring
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ b := by linarith
    have hnb : ¬ (0 ≤ -b) := by linarith
    by_cases ha0 : a = 0
    · subst ha0
      have hnb' : ¬ (0 ≤ -b) := by linarith
      simp only [le_refl, ↓reduceIte, hb, hnb', neg_zero, hSnb, normalCDF_zero]
      ring
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hna' : ¬ (0 ≤ -a) := by linarith
      simp only [ha, hb, hnb, hna', ↓reduceIte, hSna, hSnb]
      ring
  · push_neg at ha
    by_cases hb : 0 ≤ b
    · by_cases hb0 : b = 0
      · subst hb0
        have hna : 0 ≤ -a := by linarith
        simp only [not_le.mpr ha, le_refl, ↓reduceIte, neg_zero, hna, hSna, normalCDF_zero]
        ring
      · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        have hnb : ¬ (0 ≤ -b) := by linarith
        have hna : 0 ≤ -a := by linarith
        simp only [not_le.mpr ha, hb, hnb, hna, ↓reduceIte, hSna, hSnb]
        ring
    · push_neg at hb
      have hnb : 0 ≤ -b := by linarith
      have hna : 0 ≤ -a := by linarith
      simp only [not_le.mpr ha, not_le.mpr hb, hnb, hna, ↓reduceIte, hSna, hSnb]
      ring

/-- Strict positivity on the upper half-plane: `a < b ∧ 0 < a + b → 0 < h(a, b)`! -/
lemma asymDiff_pos {a b : ℝ} (hab : a < b) (hsum : 0 < a + b) : 0 < asymDiff a b := by
  unfold asymDiff asymSurv
  have hb_pos : 0 < b := by linarith
  have hb0 : 0 ≤ b := hb_pos.le
  have hSa_pos : 0 < 1 - normalCDF a := sub_pos.mpr (normalCDF_lt_one a)
  have hSb_pos : 0 < 1 - normalCDF b := sub_pos.mpr (normalCDF_lt_one b)
  by_cases ha : 0 ≤ a
  · simp only [ha, hb0, ↓reduceIte]
    have hfact : (1 - normalCDF a) * (2 * (1 - normalCDF b) - (1 - normalCDF b) ^ 2) -
        (1 - normalCDF b) * (2 * (1 - normalCDF a) - (1 - normalCDF a) ^ 2) =
        (1 - normalCDF a) * (1 - normalCDF b) * (normalCDF b - normalCDF a) := by ring
    rw [hfact]
    exact mul_pos (mul_pos hSa_pos hSb_pos) (sub_pos.mpr (normalCDF_strictMono hab))
  · simp only [ha, hb0, ↓reduceIte]
    have hfact : ((1 - normalCDF b) - (1 - normalCDF b) ^ 2 + (1 - normalCDF a) * (1 - normalCDF b) ^ 2) -
        (1 - normalCDF b) * (2 * (1 - normalCDF a) - (1 - normalCDF a) ^ 2) =
        (1 - normalCDF b) * normalCDF a * (normalCDF a + normalCDF b - 1) := by ring
    rw [hfact]
    have hgt : 0 < normalCDF a + normalCDF b - 1 := by
      have h1 : normalCDF (-a) < normalCDF b := normalCDF_strictMono (by linarith)
      rw [normalCDF_neg] at h1; linarith
    exact mul_pos (mul_pos hSb_pos (normalCDF_pos a)) hgt

/-- Exact evaluation of the bivariate joint survival probability under `nu1 hd`. -/
lemma nu1_joint_surv_eq {d : ℕ} (hd : 2 ≤ d) (a b : ℝ) :
    (nu1 hd).prob {w : Fin d → ℝ | rexp (a - 1 / 2) < w ⟨0, by omega⟩ ∧ rexp (b - 1 / 2) < w ⟨1, by omega⟩} =
      asymSurv a b := by
  let k₀ : Fin (d + 1) := ⟨0, by omega⟩
  let k₁ : Fin (d + 1) := ⟨1, by omega⟩
  let kd : Fin (d + 1) := ⟨d, by omega⟩
  have h01 : k₀ ≠ k₁ := Fin.ne_of_val_ne (by simp [k₀, k₁])
  have h0d : k₀ ≠ kd := Fin.ne_of_val_ne (by simp [k₀, kd]; omega)
  have h1d : k₁ ≠ kd := Fin.ne_of_val_ne (by simp [k₁, kd]; omega)
  have h01_d : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by simp)
  change (stdNormalPi (d + 1)).prob
    ((asymMap hd) ⁻¹' {w | rexp (a - 1 / 2) < w ⟨0, by omega⟩ ∧ rexp (b - 1 / 2) < w ⟨1, by omega⟩}) = asymSurv a b
  have hpre : (asymMap hd) ⁻¹' {w | rexp (a - 1 / 2) < w ⟨0, by omega⟩ ∧ rexp (b - 1 / 2) < w ⟨1, by omega⟩} =
      {z : Fin (d + 1) → ℝ | a < z k₀ ∧
        b < (if 0 ≤ z k₀ then max (z k₁) (z kd) else min (z k₁) (z kd))} := by
    ext z; simp only [Set.mem_preimage, Set.mem_setOf_eq, asymMap, h01_d, ↓reduceIte]
    have hiff : ∀ u v : ℝ, rexp (u - 1 / 2) < rexp (v - 1 / 2) ↔ u < v := fun u v => by
      constructor
      · intro h; by_contra hle; push_neg at hle
        exact not_lt.mpr (rexp_strictMono.monotone (by linarith)) h
      · intro h; exact rexp_strictMono (by linarith)
    rw [hiff, hiff]
  rw [hpre]
  -- Helper: box probability for 3-coordinate events on (k₀, k₁, kd)!
  have hbox3 : ∀ (S0 S1 Sd : Set ℝ), MeasurableSet S0 → MeasurableSet S1 → MeasurableSet Sd →
      (stdNormalPi (d + 1)).prob {z : Fin (d + 1) → ℝ | z k₀ ∈ S0 ∧ z k₁ ∈ S1 ∧ z kd ∈ Sd} =
      stdNormal.prob S0 * stdNormal.prob S1 * stdNormal.prob Sd := by
    intro S0 S1 Sd hS0 hS1 hSd
    let s : Fin (d + 1) → Set ℝ := fun k =>
      if k = k₀ then S0 else if k = k₁ then S1 else if k = kd then Sd else Set.univ
    have hs : ∀ k, MeasurableSet (s k) := fun k => by
      dsimp only [s]; split_ifs
      · exact hS0
      · exact hS1
      · exact hSd
      · exact MeasurableSet.univ
    have heq : {z : Fin (d + 1) → ℝ | z k₀ ∈ S0 ∧ z k₁ ∈ S1 ∧ z kd ∈ Sd} = {z | ∀ k, z k ∈ s k} := by
      ext z; simp only [Set.mem_setOf_eq, s]
      constructor
      · rintro ⟨h0, h1, hd'⟩ k; split_ifs with e0 e1 ed
        · subst e0; exact h0
        · subst e1; exact h1
        · subst ed; exact hd'
        · trivial
      · intro h
        have h0 := h k₀; simp only [↓reduceIte] at h0
        have h1 := h k₁; simp only [h01.symm, ↓reduceIte] at h1
        have hd' := h kd; simp only [h0d.symm, h1d.symm, ↓reduceIte] at hd'
        exact ⟨h0, h1, hd'⟩
    rw [heq, stdNormalPi, SubProbMeasure.iidSubProb_box stdNormal hs]
    have hterm : ∀ k : Fin (d + 1), stdNormal.prob (s k) =
        (if k = k₀ then stdNormal.prob S0 else 1) * (if k = k₁ then stdNormal.prob S1 else 1) *
        (if k = kd then stdNormal.prob Sd else 1) := fun k => by
      dsimp only [s]
      by_cases e0 : k = k₀
      · subst e0; simp [h01, h0d]
      · by_cases e1 : k = k₁
        · subst e1; simp [h01.symm, h1d]
        · by_cases ed : k = kd
          · subst ed; simp [h0d.symm, h1d.symm]
          · simp [e0, e1, ed, stdNormal_univ]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  have hmeas3 : ∀ (S0 S1 Sd : Set ℝ), MeasurableSet S0 → MeasurableSet S1 → MeasurableSet Sd →
      MeasurableSet {z : Fin (d + 1) → ℝ | z k₀ ∈ S0 ∧ z k₁ ∈ S1 ∧ z kd ∈ Sd} := fun S0 S1 Sd h0 h1 hd' =>
    ((measurable_pi_apply k₀) h0).inter (((measurable_pi_apply k₁) h1).inter ((measurable_pi_apply kd) hd'))
  by_cases ha : 0 ≤ a
  · -- Case 0 ≤ a: a < z k₀ implies 0 ≤ z k₀, so max (z k₁) (z kd) > b ↔ (z k₁ > b) ∨ (z k₁ ≤ b ∧ z kd > b)!
    let E1 := {z : Fin (d + 1) → ℝ | z k₀ ∈ Set.Ioi a ∧ z k₁ ∈ Set.Ioi b ∧ z kd ∈ (Set.univ : Set ℝ)}
    let E2 := {z : Fin (d + 1) → ℝ | z k₀ ∈ Set.Ioi a ∧ z k₁ ∈ Set.Iic b ∧ z kd ∈ Set.Ioi b}
    have hunion : {z : Fin (d + 1) → ℝ | a < z k₀ ∧
        b < (if 0 ≤ z k₀ then max (z k₁) (z kd) else min (z k₁) (z kd))} = E1 ∪ E2 := by
      ext z; simp only [Set.mem_setOf_eq, Set.mem_union, E1, E2, Set.mem_Ioi, Set.mem_Iic, Set.mem_univ, and_true]
      constructor
      · rintro ⟨h0, h1⟩
        have h0' : 0 ≤ z k₀ := by linarith
        rw [if_pos h0', lt_max_iff] at h1
        by_cases hz1 : b < z k₁
        · exact Or.inl ⟨h0, hz1⟩
        · exact Or.inr ⟨h0, not_lt.mp hz1, h1.resolve_left hz1⟩
      · rintro (⟨h0, h1⟩ | ⟨h0, _, hd'⟩)
        · have h0' : 0 ≤ z k₀ := by linarith
          exact ⟨h0, by rw [if_pos h0']; exact lt_max_of_lt_left h1⟩
        · have h0' : 0 ≤ z k₀ := by linarith
          exact ⟨h0, by rw [if_pos h0']; exact lt_max_of_lt_right hd'⟩
    have hdisj : Disjoint E1 E2 := by
      rw [Set.disjoint_left]; rintro z ⟨_, h1, _⟩ ⟨_, h2, _⟩
      exact not_le.mpr (Set.mem_Ioi.mp h1) (Set.mem_Iic.mp h2)
    rw [hunion, (stdNormalPi (d + 1)).prob_union
      (hmeas3 _ _ _ (measurableSet_Ioi_real a) (measurableSet_Ioi_real b) MeasurableSet.univ)
      (hmeas3 _ _ _ (measurableSet_Ioi_real a) (measurableSet_Iic_real b) (measurableSet_Ioi_real b)) hdisj,
      hbox3 _ _ _ (measurableSet_Ioi_real a) (measurableSet_Ioi_real b) MeasurableSet.univ,
      hbox3 _ _ _ (measurableSet_Ioi_real a) (measurableSet_Iic_real b) (measurableSet_Ioi_real b),
      stdNormal_Ioi, stdNormal_Ioi, stdNormal_Iic, stdNormal_univ, asymSurv, if_pos ha]
    ring
  · -- Case a < 0: split into (0 ≤ z k₀ ∧ max > b) ∪ (a < z k₀ < 0 ∧ min > b)!
    push_neg at ha
    let E1 := {z : Fin (d + 1) → ℝ | z k₀ ∈ Set.Ici 0 ∧ z k₁ ∈ Set.Ioi b ∧ z kd ∈ (Set.univ : Set ℝ)}
    let E2 := {z : Fin (d + 1) → ℝ | z k₀ ∈ Set.Ici 0 ∧ z k₁ ∈ Set.Iic b ∧ z kd ∈ Set.Ioi b}
    let E3 := {z : Fin (d + 1) → ℝ | z k₀ ∈ Set.Ioo a 0 ∧ z k₁ ∈ Set.Ioi b ∧ z kd ∈ Set.Ioi b}
    have hunion : {z : Fin (d + 1) → ℝ | a < z k₀ ∧
        b < (if 0 ≤ z k₀ then max (z k₁) (z kd) else min (z k₁) (z kd))} = (E1 ∪ E2) ∪ E3 := by
      ext z; simp only [Set.mem_setOf_eq, Set.mem_union, E1, E2, E3, Set.mem_Ici, Set.mem_Ioi,
        Set.mem_Iic, Set.mem_Ioo, Set.mem_univ, and_true]
      constructor
      · rintro ⟨h0, h1⟩
        by_cases hz0 : 0 ≤ z k₀
        · rw [if_pos hz0, lt_max_iff] at h1
          left
          by_cases hz1 : b < z k₁
          · exact Or.inl ⟨hz0, hz1⟩
          · exact Or.inr ⟨hz0, not_lt.mp hz1, h1.resolve_left hz1⟩
        · rw [if_neg hz0, lt_min_iff] at h1
          exact Or.inr ⟨⟨h0, lt_of_not_ge hz0⟩, h1.1, h1.2⟩
      · rintro ((⟨hz0, h1⟩ | ⟨hz0, _, hd'⟩) | ⟨⟨h0, hz0⟩, h1, hd'⟩)
        · exact ⟨by linarith, by rw [if_pos hz0]; exact lt_max_of_lt_left h1⟩
        · exact ⟨by linarith, by rw [if_pos hz0]; exact lt_max_of_lt_right hd'⟩
        · exact ⟨h0, by rw [if_neg (not_le.mpr hz0)]; exact lt_min h1 hd'⟩
    have hdisj12 : Disjoint E1 E2 := by
      rw [Set.disjoint_left]; rintro z ⟨_, h1, _⟩ ⟨_, h2, _⟩
      exact not_le.mpr (Set.mem_Ioi.mp h1) (Set.mem_Iic.mp h2)
    have hdisj123 : Disjoint (E1 ∪ E2) E3 := by
      rw [Set.disjoint_left]; rintro z (⟨h0, _, _⟩ | ⟨h0, _, _⟩) ⟨h3, _, _⟩
      · exact not_lt.mpr (Set.mem_Ici.mp h0) (Set.mem_Ioo.mp h3).2
      · exact not_lt.mpr (Set.mem_Ici.mp h0) (Set.mem_Ioo.mp h3).2
    have hm1 := hmeas3 _ _ _ (measurableSet_Ici_real 0) (measurableSet_Ioi_real b) MeasurableSet.univ
    have hm2 := hmeas3 _ _ _ (measurableSet_Ici_real 0) (measurableSet_Iic_real b) (measurableSet_Ioi_real b)
    have hm3 := hmeas3 _ _ _ (measurableSet_Ioo_real a 0) (measurableSet_Ioi_real b) (measurableSet_Ioi_real b)
    rw [hunion, (stdNormalPi (d + 1)).prob_union (hm1.union hm2) hm3 hdisj123,
      (stdNormalPi (d + 1)).prob_union hm1 hm2 hdisj12,
      hbox3 _ _ _ (measurableSet_Ici_real 0) (measurableSet_Ioi_real b) MeasurableSet.univ,
      hbox3 _ _ _ (measurableSet_Ici_real 0) (measurableSet_Iic_real b) (measurableSet_Ioi_real b),
      hbox3 _ _ _ (measurableSet_Ioo_real a 0) (measurableSet_Ioi_real b) (measurableSet_Ioi_real b),
      stdNormal_Ioi, stdNormal_Iic, stdNormal_univ, stdNormal_Ioo ha.le,
      show stdNormal.prob (Set.Ici 0) = 1 - normalCDF 0 from probMeasureOfCDF_Ici _ _ _ _ 0,
      normalCDF_zero, asymSurv, if_neg (not_le.mpr ha)]
    ring

/-- **Strict Bivariate Asymmetry of `tailExp (nu1 hd)`:** there exists `c₁ > 0` such that for all
`M > 0`, `tailExp (nu1 hd) (bivVec hd 2 1 M) - tailExp (nu1 hd) (bivVec hd 1 2 M) ≥ c₁ - d / M`. -/
theorem tailExp_nu1_biv_asym {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ M : ℝ, 0 < M →
      c₁ - (d : ℝ) / M ≤
        tailExp (nu1 hd) (bivVec hd 2 1 M) - tailExp (nu1 hd) (bivVec hd 1 2 M) := by
  let δ : ℝ := rlog 2
  have hδ_pos : 0 < δ := by
    rw [← rlog_one]
    exact rlog_strictMonoOn (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr two_pos) (by norm_num)
  let q : ℝ → ℝ := fun u => asymDiff (u - δ / 2) (u + δ / 2)
  have hq_cont : Continuous q :=
    asymDiff_continuous.comp ((continuous_id.sub continuous_const).prodMk (continuous_id.add continuous_const))
  have hq_odd : ∀ u : ℝ, q (-u) = -q u := fun u => by
    have h := asymDiff_reflect (a := u - δ / 2) (b := u + δ / 2) (by linarith)
    simp only [q]
    have h1 : -(u + δ / 2) = -u - δ / 2 := by ring
    have h2 : -(u - δ / 2) = -u + δ / 2 := by ring
    rwa [h1, h2] at h
  have hq_pos : ∀ u : ℝ, 0 < u → 0 < q u := fun u hu =>
    asymDiff_pos (by linarith) (by linarith)
  have hq_nn : ∀ u : ℝ, 0 ≤ u → 0 ≤ q u := fun u hu => by
    rcases lt_or_eq_of_le hu with hpos | rfl
    · exact (hq_pos u hpos).le
    · have := hq_odd 0; simp only [neg_zero] at this; linarith
  -- Positive constant c₁ = rexp (-1/2 - δ/2) * ∫_1^2 q(u) * (rexp u - rexp (-u)) du > 0!
  let Φ : ℝ → ℝ := fun u => q u * (rexp u - rexp (-u))
  have hΦ_cont : Continuous Φ :=
    hq_cont.mul (rexp_continuous.sub (rexp_continuous.comp continuous_neg))
  have hΦ_nn : ∀ u : ℝ, 0 ≤ u → 0 ≤ Φ u := fun u hu => by
    refine mul_nonneg (hq_nn u hu) (sub_nonneg.mpr (rexp_strictMono.monotone (by linarith)))
  have hΦ_pos_on : ∀ u ∈ Set.Icc (1 : ℝ) 2, 0 < Φ u := fun u hu =>
    mul_pos (hq_pos u (by linarith [hu.1])) (sub_pos.mpr (rexp_strictMono (by linarith [hu.1])))
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_isMinOn ⟨(1 : ℝ), by norm_num⟩ hΦ_cont.continuousOn
  have hc₀_pos : 0 < Φ u₀ := hΦ_pos_on u₀ hu₀_mem
  have hint12_pos : 0 < riemannInt Φ 1 2 := by
    have hle := riemannInt_mono (f := fun _ => Φ u₀) (by norm_num : (1 : ℝ) ≤ 2)
      continuousOn_const hΦ_cont.continuousOn (fun u hu => hu₀_min hu)
    rw [riemannInt_const] at hle
    linarith
  let c₁ : ℝ := rexp (-1 / 2 - δ / 2) * riemannInt Φ 1 2
  have hc₁_pos : 0 < c₁ := mul_pos (rexp_pos _) hint12_pos
  refine ⟨c₁, hc₁_pos, fun M hM => ?_⟩
  -- For fixed M > 0, compare t * tailProb (nu1 hd) t (bivVec hd 2 1 M) and (bivVec hd 1 2 M) as t → ∞!
  let k₀ : Fin d := ⟨0, by omega⟩
  let k₁ : Fin d := ⟨1, by omega⟩
  have h01 : k₀ ≠ k₁ := Fin.ne_of_val_ne (by simp [k₀, k₁])
  let P2 : ℝ → ℝ → ℝ → ℝ := fun t u v =>
    (pareto1.prod (nu1 hd)).prob {p : ℝ × (Fin d → ℝ) | t * u < p.1 * p.2 k₀ ∨ t * v < p.1 * p.2 k₁}
  let J : ℝ → ℝ → ℝ → ℝ := fun t u v =>
    t * (pareto1.prod (nu1 hd)).prob {p : ℝ × (Fin d → ℝ) | t * u < p.1 * p.2 k₀ ∧ t * v < p.1 * p.2 k₁}
  -- Step 1: Inclusion-exclusion + identical marginals give t * P2 t 2 1 - t * P2 t 1 2 = J t 1 2 - J t 2 1!
  have hP2_diff : ∀ t : ℝ, 0 < t → t * P2 t 2 1 - t * P2 t 1 2 = J t 1 2 - J t 2 1 := fun t _ => by
    have hIE : ∀ u v : ℝ,
        P2 t u v + (pareto1.prod (nu1 hd)).prob {p | t * u < p.1 * p.2 k₀ ∧ t * v < p.1 * p.2 k₁} =
        (pareto1.prod (nu1 hd)).prob {p | t * u < p.1 * p.2 k₀} +
        (pareto1.prod (nu1 hd)).prob {p | t * v < p.1 * p.2 k₁} := fun u v => by
      let A := {p : ℝ × (Fin d → ℝ) | t * u < p.1 * p.2 k₀}
      let B := {p : ℝ × (Fin d → ℝ) | t * v < p.1 * p.2 k₁}
      have hA : MeasurableSet A :=
        measurable_real_iff.mp (measurable_mul_real measurable_fst ((measurable_pi_apply k₀).comp measurable_snd)) _
      have hB : MeasurableSet B :=
        measurable_real_iff.mp (measurable_mul_real measurable_fst ((measurable_pi_apply k₁).comp measurable_snd)) _
      have h1 : A ∪ B = A ∪ (B \ A) := by ext p; by_cases hp : p ∈ A <;> simp [hp]
      have h2 : B = (A ∩ B) ∪ (B \ A) := by ext p; by_cases hp : p ∈ A <;> simp [hp]
      have hd1 : Disjoint A (B \ A) := disjoint_sdiff_self_right
      have hd2 : Disjoint (A ∩ B) (B \ A) := by
        rw [Set.disjoint_left]; rintro p ⟨ha, _⟩ ⟨_, hna⟩; exact hna ha
      have hp1 : (pareto1.prod (nu1 hd)).prob (A ∪ B) =
          (pareto1.prod (nu1 hd)).prob A + (pareto1.prod (nu1 hd)).prob (B \ A) :=
        (congrArg (pareto1.prod (nu1 hd)).prob h1).trans
          ((pareto1.prod (nu1 hd)).prob_union hA (hB.diff hA) hd1)
      have hp2 : (pareto1.prod (nu1 hd)).prob B =
          (pareto1.prod (nu1 hd)).prob (A ∩ B) + (pareto1.prod (nu1 hd)).prob (B \ A) :=
        (congrArg (pareto1.prod (nu1 hd)).prob h2).trans
          ((pareto1.prod (nu1 hd)).prob_union (hA.inter hB) (hB.diff hA) hd2)
      change (pareto1.prod (nu1 hd)).prob (A ∪ B) + (pareto1.prod (nu1 hd)).prob (A ∩ B) =
        (pareto1.prod (nu1 hd)).prob A + (pareto1.prod (nu1 hd)).prob B
      linarith
    have hmarg_eq : ∀ (j : Fin d) (c : ℝ),
        (pareto1.prod (nu1 hd)).prob {p | t * c < p.1 * p.2 j} =
        (pareto1.prod logNormal1).prob {q : ℝ × ℝ | t * c < q.1 * q.2} := fun j c => by
      have hpm := (SubProbMeasure.prod_map pareto1 (nu1 hd) measurable_id (measurable_pi_apply j)).symm
      have heq1 := SubProbMeasure.prod_congr (μ₁ := pareto1.map id measurable_id) (μ₂ := pareto1)
        (fun s _ => rfl) (nu1_marginal hd j)
      exact (hpm.trans heq1) {q : ℝ × ℝ | t * c < q.1 * q.2}
        (measurable_real_iff.mp (measurable_mul_real measurable_fst measurable_snd) _)
    have h21 := hIE 2 1
    have h12 := hIE 1 2
    rw [hmarg_eq k₀ 2, hmarg_eq k₁ 1] at h21
    rw [hmarg_eq k₀ 1, hmarg_eq k₁ 2] at h12
    simp only [J]
    linarith [congrArg (t * ·) (by linarith : P2 t 2 1 - P2 t 1 2 =
      (pareto1.prod (nu1 hd)).prob {p | t * 1 < p.1 * p.2 k₀ ∧ t * 2 < p.1 * p.2 k₁} -
      (pareto1.prod (nu1 hd)).prob {p | t * 2 < p.1 * p.2 k₀ ∧ t * 1 < p.1 * p.2 k₁})]
  -- Step 2: Bound tailProb (nu1 hd) t (bivVec ...) relative to P2!
  have hlow21 : ∀ t : ℝ, 0 < t → t * P2 t 2 1 ≤ t * tailProb (nu1 hd) t (bivVec hd 2 1 M) := fun t ht => by
    refine mul_le_mul_of_nonneg_left ?_ ht.le
    have hA_m : MeasurableSet {p : ℝ × (Fin d → ℝ) | t * 2 < p.1 * p.2 k₀ ∨ t * 1 < p.1 * p.2 k₁} :=
      (measurable_real_iff.mp (measurable_mul_real measurable_fst ((measurable_pi_apply k₀).comp measurable_snd)) _).union
      (measurable_real_iff.mp (measurable_mul_real measurable_fst ((measurable_pi_apply k₁).comp measurable_snd)) _)
    refine (pareto1.prod (nu1 hd)).prob_mono hA_m (measurableSet_tailEvent t _) ?_
    rintro p (h0 | h1)
    · exact ⟨k₀, by simpa [bivVec, k₀] using h0⟩
    · exact ⟨k₁, by simpa [bivVec, k₀, k₁, h01.symm] using h1⟩
  have hhi12 : ∀ t : ℝ, 0 < t →
      t * tailProb (nu1 hd) t (bivVec hd 1 2 M) ≤ t * P2 t 1 2 + (d : ℝ) / M := fun t ht => by
    let S_rest : Finset (Fin d) := (Finset.univ.erase k₀).erase k₁
    have hsub : {p : ℝ × (Fin d → ℝ) | ∃ j : Fin d, t * bivVec hd 1 2 M j < p.1 * p.2 j} ⊆
        {p | t * 1 < p.1 * p.2 k₀ ∨ t * 2 < p.1 * p.2 k₁} ∪
        ⋃ j ∈ S_rest, {p | t * (M + (j.val : ℝ)) < p.1 * p.2 j} := by
      rintro p ⟨j, hj⟩
      by_cases hj0 : j = k₀
      · subst hj0; left; left; simpa [bivVec, k₀] using hj
      · by_cases hj1 : j = k₁
        · subst hj1; left; right; simpa [bivVec, k₀, k₁, h01.symm] using hj
        · right
          refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hj1, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩⟩, ?_⟩
          simpa [bivVec, k₀, k₁, hj0, hj1] using hj
    have hP2_m : MeasurableSet {p : ℝ × (Fin d → ℝ) | t * 1 < p.1 * p.2 k₀ ∨ t * 2 < p.1 * p.2 k₁} :=
      (measurable_real_iff.mp (measurable_mul_real measurable_fst ((measurable_pi_apply k₀).comp measurable_snd)) _).union
      (measurable_real_iff.mp (measurable_mul_real measurable_fst ((measurable_pi_apply k₁).comp measurable_snd)) _)
    have hU_m : MeasurableSet (⋃ j ∈ S_rest, {p : ℝ × (Fin d → ℝ) | t * (M + (j.val : ℝ)) < p.1 * p.2 j}) :=
      MeasurableSet.biUnion S_rest.countable_toSet fun j _ =>
        measurable_real_iff.mp (measurable_mul_real measurable_fst ((measurable_pi_apply j).comp measurable_snd)) _
    have h1 := le_trans ((pareto1.prod (nu1 hd)).prob_mono (measurableSet_tailEvent t _) (hP2_m.union hU_m) hsub)
      ((pareto1.prod (nu1 hd)).prob_union_le hP2_m hU_m)
    have h2 := (pareto1.prod (nu1 hd)).prob_finset_biUnion_le S_rest
      (f := fun j => {p : ℝ × (Fin d → ℝ) | t * (M + (j.val : ℝ)) < p.1 * p.2 j})
      (fun j _ => measurable_real_iff.mp (measurable_mul_real measurable_fst ((measurable_pi_apply j).comp measurable_snd)) _)
    have hterm_j : ∀ j ∈ S_rest, t * (pareto1.prod (nu1 hd)).prob {p | t * (M + (j.val : ℝ)) < p.1 * p.2 j} ≤ 1 / M := by
      intro j _
      have hMj_pos : 0 < M + (j.val : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j.val]
      have hpm := (SubProbMeasure.prod_map pareto1 (nu1 hd) measurable_id (measurable_pi_apply j)).symm
      have heq1 := SubProbMeasure.prod_congr (μ₁ := pareto1.map id measurable_id) (μ₂ := pareto1)
        (fun s _ => rfl) (nu1_marginal hd j)
      have hproj := (hpm.trans heq1) {q : ℝ × ℝ | t * (M + (j.val : ℝ)) < q.1 * q.2}
        (measurable_real_iff.mp (measurable_mul_real measurable_fst measurable_snd) _)
      rw [show (pareto1.prod (nu1 hd)).prob {p : ℝ × (Fin d → ℝ) | t * (M + (j.val : ℝ)) < p.1 * p.2 j} =
          (pareto1.prod logNormal1).prob {q : ℝ × ℝ | t * (M + (j.val : ℝ)) < q.1 * q.2} from hproj]
      have hcomm := SubProbMeasure.prod_comm pareto1 logNormal1 {q : ℝ × ℝ | t * (M + (j.val : ℝ)) < q.2 * q.1}
        (measurable_real_iff.mp (measurable_mul_real measurable_snd measurable_fst) _)
      change t * (pareto1.prod logNormal1).prob {q : ℝ × ℝ | t * (M + (j.val : ℝ)) < q.1 * q.2} ≤ 1 / M
      rw [show (pareto1.prod logNormal1).prob {q : ℝ × ℝ | t * (M + (j.val : ℝ)) < q.1 * q.2} =
          (logNormal1.prod pareto1).prob {q : ℝ × ℝ | t * (M + (j.val : ℝ)) < q.2 * q.1} from hcomm]
      change t * logNormal1.expect (fun w => pareto1.prob {r : ℝ | t * (M + (j.val : ℝ)) < r * w}) ≤ 1 / M
      rw [logNormal1, SubProbMeasure.expect_map]
      have hcongr : ∀ x : ℝ, ((fun w => pareto1.prob {r : ℝ | t * (M + (j.val : ℝ)) < r * w}) ∘
          fun x => rexp (x - 1 / 2)) x = min 1 (rexp (x - 1 / 2) / (t * (M + (j.val : ℝ)))) := fun x => by
        dsimp only [Function.comp_apply]
        have hw_pos : 0 < rexp (x - 1 / 2) := rexp_pos _
        have hset : {r : ℝ | t * (M + (j.val : ℝ)) < r * rexp (x - 1 / 2)} =
            Set.Ioi (t * (M + (j.val : ℝ)) / rexp (x - 1 / 2)) := by
          ext r; simp only [Set.mem_setOf_eq, Set.mem_Ioi, div_lt_iff₀ hw_pos]
        rw [hset, pareto1_Ioi]
        rcases le_total 1 (t * (M + (j.val : ℝ)) / rexp (x - 1 / 2)) with hle | hge
        · rw [max_eq_right hle]
          have hinv : rexp (x - 1 / 2) / (t * (M + (j.val : ℝ))) ≤ 1 := by
            rw [div_le_one (mul_pos ht hMj_pos)]; exact (one_le_div hw_pos).mp hle
          rw [min_eq_right hinv]; field_simp [ht.ne', hMj_pos.ne', hw_pos.ne']
        · rw [max_eq_left hge, div_one]
          have hinv : 1 ≤ rexp (x - 1 / 2) / (t * (M + (j.val : ℝ))) := by
            rw [one_le_div (mul_pos ht hMj_pos)]; exact (div_le_one hw_pos).mp hge
          rw [min_eq_left hinv]
      rw [stdNormal.expect_congr hcongr]
      exact le_trans (logNormal1_tail_expect_le hMj_pos ht)
        (one_div_le_one_div_of_le hM (by linarith [Nat.cast_nonneg (α := ℝ) j.val]))
    have hsum_le : t * ∑ j ∈ S_rest, (pareto1.prod (nu1 hd)).prob {p | t * (M + (j.val : ℝ)) < p.1 * p.2 j} ≤
        (d : ℝ) / M := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ S_rest, t * (pareto1.prod (nu1 hd)).prob {p | t * (M + (j.val : ℝ)) < p.1 * p.2 j}
          ≤ ∑ _j ∈ S_rest, (1 / M) := Finset.sum_le_sum hterm_j
        _ = (S_rest.card : ℝ) * (1 / M) := by simp
        _ ≤ (d : ℝ) * (1 / M) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast le_trans Finset.card_erase_le (le_trans Finset.card_erase_le (by simp))
        _ = (d : ℝ) / M := by ring
    have hmul := mul_le_mul_of_nonneg_left (le_trans h1 (add_le_add le_rfl h2)) ht.le
    rw [mul_add] at hmul
    dsimp only at hmul
    change t * tailProb (nu1 hd) t (bivVec hd 1 2 M) ≤ t * P2 t 1 2 +
      t * ∑ i ∈ S_rest, (pareto1.prod (nu1 hd)).prob {p | t * (M + (i.val : ℝ)) < p.1 * p.2 i} at hmul
    linarith
  -- Step 3: Exact lower bound J t 1 2 - J t 2 1 ≥ c₁ - 3 * rexp (-1 - δ) / t for t ≥ rexp 2!
  have hJ_eval : ∀ (t u v : ℝ), 0 < t → 0 < u → 0 < v →
      J t u v = t * exp1.expect (fun e => asymSurv (rlog t - e + rlog u + 1 / 2) (rlog t - e + rlog v + 1 / 2)) := by
    intro t u v ht hu hv
    unfold J
    congr 1
    change pareto1.expect (fun r => (nu1 hd).prob {w | t * u < r * w k₀ ∧ t * v < r * w k₁}) = _
    let f_e : ℝ → ℝ := fun e => asymSurv (rlog t - e + rlog u + 1 / 2) (rlog t - e + rlog v + 1 / 2)
    have hfe_cont : Continuous f_e :=
      asymSurv_continuous.comp
        (((continuous_const.sub continuous_id).add continuous_const |>.add continuous_const).prodMk
         ((continuous_const.sub continuous_id).add continuous_const |>.add continuous_const))
    have hfe_m : Measurable f_e := measurable_of_continuous_real hfe_cont
    rw [← pareto1_map_rlog_eq_exp1.expect_eq hfe_m, SubProbMeasure.expect_map]
    -- Compare on r > 0 (since pareto1.prob (Iic 0) = 0)!
    have hagree : ∀ r : ℝ, 0 < r →
        (nu1 hd).prob {w | t * u < r * w k₀ ∧ t * v < r * w k₁} = f_e (rlog r) := fun r hr => by
      have ha : rexp ((rlog t - rlog r + rlog u + 1 / 2) - 1 / 2) = t * u / r := by
        have h1 : (rlog t - rlog r + rlog u + 1 / 2) - 1 / 2 = rlog (t * u / r) := by
          rw [rlog_div (mul_pos ht hu) hr, rlog_mul ht hu]; ring
        rw [h1, rexp_rlog (div_pos (mul_pos ht hu) hr)]
      have hb : rexp ((rlog t - rlog r + rlog v + 1 / 2) - 1 / 2) = t * v / r := by
        have h1 : (rlog t - rlog r + rlog v + 1 / 2) - 1 / 2 = rlog (t * v / r) := by
          rw [rlog_div (mul_pos ht hv) hr, rlog_mul ht hv]; ring
        rw [h1, rexp_rlog (div_pos (mul_pos ht hv) hr)]
      have hset : {w : Fin d → ℝ | t * u < r * w k₀ ∧ t * v < r * w k₁} =
          {w : Fin d → ℝ | rexp ((rlog t - rlog r + rlog u + 1 / 2) - 1 / 2) < w k₀ ∧
            rexp ((rlog t - rlog r + rlog v + 1 / 2) - 1 / 2) < w k₁} := by
        ext w; rw [ha, hb]; simp only [Set.mem_setOf_eq, div_lt_iff₀ hr, mul_comm (w _) r]
      rw [hset]
      exact nu1_joint_surv_eq hd _ _
    have hIic0 : pareto1.prob (Set.Iic 0) = 0 := by rw [pareto1_Iic]; simp [paretoCDF]
    have hA_m : MeasurableSet {p : ℝ × (Fin d → ℝ) | t * u < p.1 * p.2 k₀ ∧ t * v < p.1 * p.2 k₁} :=
      (measurable_real_iff.mp (measurable_mul_real measurable_fst ((measurable_pi_apply k₀).comp measurable_snd)) (t * u)).inter
       (measurable_real_iff.mp (measurable_mul_real measurable_fst ((measurable_pi_apply k₁).comp measurable_snd)) (t * v))
    have hmeasL : Measurable (fun r : ℝ => (nu1 hd).prob {w | t * u < r * w k₀ ∧ t * v < r * w k₁}) := by
      have h := SubProbMeasure.measurable_prod_slice (nu1 hd) hA_m
      have heq : (fun x : ℝ => (nu1 hd).prob {y : Fin d → ℝ | (x, y) ∈
            {p : ℝ × (Fin d → ℝ) | t * u < p.1 * p.2 k₀ ∧ t * v < p.1 * p.2 k₁}}) =
          fun r : ℝ => (nu1 hd).prob {w | t * u < r * w k₀ ∧ t * v < r * w k₁} := by
        ext r; congr 1
      rwa [heq] at h
    -- Two [0,1]-valued measurable functions agreeing on Ioi 0 have identical pareto1.expect!
    classical
    have hdrop : ∀ (g : ℝ → ℝ), Measurable g → (∀ r, 0 ≤ g r) → (∀ r, g r ≤ 1) →
        pareto1.expect g = pareto1.expect (fun r => if r ∈ Set.Ioi (0 : ℝ) then g r else 0) := by
      intro g hg hg0 hg1
      let g1 : ℝ → ℝ := fun r => if r ∈ Set.Ioi (0 : ℝ) then g r else 0
      let g2 : ℝ → ℝ := fun r => if r ∈ Set.Iic (0 : ℝ) then g r else 0
      have hg1_m : Measurable g1 := measurable_ite_real (measurableSet_Ioi_real 0) hg measurable_const
      have hg2_m : Measurable g2 := measurable_ite_real (measurableSet_Iic_real 0) hg measurable_const
      have hsum : g = fun r => g1 r + g2 r := by
        ext r; simp only [g1, g2, Set.mem_Ioi, Set.mem_Iic]
        rcases lt_or_ge 0 r with h | h <;> simp [h, not_lt.mpr, not_le.mpr]
      have hadd := pareto1.expect_add_fun hg1_m hg2_m
        (fun r => by simp only [g1]; split_ifs <;> [exact hg0 r; exact le_rfl])
        (fun r => by simp only [g2]; split_ifs <;> [exact hg0 r; exact le_rfl])
        (fun r => by rw [← congrFun hsum r]; exact hg1 r)
      have hg2_0 : pareto1.expect g2 = 0 := by
        apply le_antisymm _ (pareto1.expect_nonneg hg2_m)
        have h1 : pareto1.expect g2 ≤ pareto1.prob (Set.Iic 0) := by
          rw [← pareto1.expect_indicator]
          exact pareto1.expect_mono hg2_m
            (measurable_ite_real (measurableSet_Iic_real 0) measurable_const measurable_const)
            (fun r => by simp only [g2]; split_ifs <;> [exact hg1 r; exact le_rfl])
        linarith
      calc pareto1.expect g
          = pareto1.expect (fun r => g1 r + g2 r) := congrArg pareto1.expect hsum
        _ = pareto1.expect g1 + pareto1.expect g2 := hadd
        _ = pareto1.expect g1 := by linarith
    rw [hdrop _ hmeasL (fun r => (nu1 hd).prob_nonneg _)
        (fun r => (nu1 hd).prob_le_one (((measurable_mul_real measurable_const (measurable_pi_apply k₀)) (measurableSet_Ioi_real (t * u))).inter
          ((measurable_mul_real measurable_const (measurable_pi_apply k₁)) (measurableSet_Ioi_real (t * v))))),
      hdrop (f_e ∘ rlog) (hfe_m.comp measurable_rlog) (fun _ => asymSurv_nonneg _ _) (fun _ => asymSurv_le_one _ _)]
    refine pareto1.expect_congr fun r => ?_
    by_cases hr : r ∈ Set.Ioi (0 : ℝ)
    · rw [if_pos hr, if_pos hr]; exact hagree r hr
    · rw [if_neg hr, if_neg hr]
  have hJ_lower : ∀ t : ℝ, rexp 2 ≤ t → c₁ - 3 * rexp (-1 - δ) / t ≤ J t 1 2 - J t 2 1 := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (rexp_pos 2) ht
    rw [hJ_eval t 1 2 ht_pos one_pos two_pos, hJ_eval t 2 1 ht_pos two_pos one_pos, ← mul_sub]
    let L : ℝ := rlog t + 1 / 2 + δ / 2
    have hL2 : 2 ≤ L := by
      have hrt : 2 ≤ rlog t := by
        rw [← rlog_rexp 2]; exact rlog_strictMonoOn.monotoneOn (rexp_pos 2) ht_pos ht
      simp only [L]; linarith [hδ_pos]
    have hL_pos : 0 < L := by linarith
    let f1 : ℝ → ℝ := fun e => asymSurv (rlog t - e + rlog 1 + 1 / 2) (rlog t - e + rlog 2 + 1 / 2)
    let f2 : ℝ → ℝ := fun e => asymSurv (rlog t - e + rlog 2 + 1 / 2) (rlog t - e + rlog 1 + 1 / 2)
    have hf1_cont : Continuous f1 :=
      asymSurv_continuous.comp
        ((((continuous_const.sub continuous_id).add continuous_const).add continuous_const).prodMk
         (((continuous_const.sub continuous_id).add continuous_const).add continuous_const))
    have hf2_cont : Continuous f2 :=
      asymSurv_continuous.comp
        ((((continuous_const.sub continuous_id).add continuous_const).add continuous_const).prodMk
         (((continuous_const.sub continuous_id).add continuous_const).add continuous_const))
    have hf1_f2 : ∀ e : ℝ, f1 e - f2 e = q (L - e) := fun e => by
      simp only [f1, f2, rlog_one, q, asymDiff, L, δ]
      congr 1 <;> congr 1 <;> ring
    let χ : ℝ → ℝ := fun e => min 1 (max 0 (2 * L + 1 - e))
    have hχ_cont : Continuous χ := continuous_const.min (continuous_const.max (continuous_const.sub continuous_id))
    have hχ0 : ∀ e, 0 ≤ χ e := fun e => le_min zero_le_one (le_max_left _ _)
    have hχ1 : ∀ e, χ e ≤ 1 := fun e => min_le_left _ _
    have hχ_eq1 : ∀ e, e ≤ 2 * L → χ e = 1 := fun e he => by
      simp only [χ]; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    have hχ_eq0 : ∀ e, 2 * L + 1 ≤ e → χ e = 0 := fun e he => by
      simp only [χ]; rw [max_eq_left (by linarith), min_eq_right zero_le_one]
    -- Split exp1.expect f1 and exp1.expect f2 using χ + (1 - χ)!
    have hsplit : ∀ (f : ℝ → ℝ), Continuous f → (∀ e, 0 ≤ f e) → (∀ e, f e ≤ 1) →
        exp1.expect f = riemannInt (fun e => χ e * f e * rexp (-e)) 0 (2 * L + 1) +
          exp1.expect (fun e => (1 - χ e) * f e) := by
      intro f hf hf0 hf1
      have hsum : f = fun e => χ e * f e + (1 - χ e) * f e := by ext e; ring
      have hadd := exp1.expect_add_fun
        (measurable_of_continuous_real (hχ_cont.mul hf))
        (measurable_of_continuous_real ((continuous_const.sub hχ_cont).mul hf))
        (fun e => mul_nonneg (hχ0 e) (hf0 e))
        (fun e => mul_nonneg (sub_nonneg.mpr (hχ1 e)) (hf0 e))
        (fun e => by rw [← congrFun hsum e]; exact hf1 e)
      have heval : exp1.expect (fun e => χ e * f e) =
          riemannInt (fun e => χ e * f e * rexp (-e)) 0 (2 * L + 1) :=
        exp1_expect_continuous (by linarith) (hχ_cont.mul hf)
          (fun e => mul_nonneg (hχ0 e) (hf0 e))
          (fun e => mul_le_one₀ (hχ1 e) (hf0 e) (hf1 e))
          (fun e he => by simp [hχ_eq0 e he])
      calc exp1.expect f
          = exp1.expect (fun e => χ e * f e + (1 - χ e) * f e) := congrArg exp1.expect hsum
        _ = exp1.expect (fun e => χ e * f e) + exp1.expect (fun e => (1 - χ e) * f e) := hadd
        _ = riemannInt (fun e => χ e * f e * rexp (-e)) 0 (2 * L + 1) +
            exp1.expect (fun e => (1 - χ e) * f e) := by rw [heval]
    have hrem_bd : ∀ (f : ℝ → ℝ), Continuous f → (∀ e, 0 ≤ f e) → (∀ e, f e ≤ 1) →
        0 ≤ exp1.expect (fun e => (1 - χ e) * f e) ∧
        exp1.expect (fun e => (1 - χ e) * f e) ≤ rexp (-(2 * L)) := by
      intro f hf hf0 hf1
      constructor
      · exact exp1.expect_nonneg (measurable_of_continuous_real ((continuous_const.sub hχ_cont).mul hf))
      · classical
        rw [← exp1_Ioi_of_nonneg (by linarith : 0 ≤ 2 * L), ← exp1.expect_indicator]
        refine exp1.expect_mono (measurable_of_continuous_real ((continuous_const.sub hχ_cont).mul hf))
          (measurable_ite_real (measurableSet_Ioi_real (2 * L)) measurable_const measurable_const) fun e => ?_
        by_cases he : e ∈ Set.Ioi (2 * L)
        · rw [if_pos he]; exact mul_le_one₀ (by linarith [hχ0 e]) (hf0 e) (hf1 e)
        · rw [if_neg he]; simp only [Set.mem_Ioi, not_lt] at he; simp [hχ_eq1 e he]
    rw [hsplit f1 hf1_cont (fun _ => asymSurv_nonneg _ _) (fun _ => asymSurv_le_one _ _),
        hsplit f2 hf2_cont (fun _ => asymSurv_nonneg _ _) (fun _ => asymSurv_le_one _ _)]
    have hrem1 := hrem_bd f1 hf1_cont (fun _ => asymSurv_nonneg _ _) (fun _ => asymSurv_le_one _ _)
    have hrem2 := hrem_bd f2 hf2_cont (fun _ => asymSurv_nonneg _ _) (fun _ => asymSurv_le_one _ _)
    -- Subtract the two Riemann integrals on [0, 2L + 1] and split at 2L!
    have hint_sub : riemannInt (fun e => χ e * f1 e * rexp (-e)) 0 (2 * L + 1) -
        riemannInt (fun e => χ e * f2 e * rexp (-e)) 0 (2 * L + 1) =
        riemannInt (fun e => q (L - e) * rexp (-e)) 0 (2 * L) +
        riemannInt (fun e => χ e * (f1 e - f2 e) * rexp (-e)) (2 * L) (2 * L + 1) := by
      have hc1 : ContinuousOn (fun e => χ e * f1 e * rexp (-e)) (Set.Icc 0 (2 * L + 1)) :=
        ((hχ_cont.mul hf1_cont).mul (rexp_continuous.comp continuous_neg)).continuousOn
      have hc2 : ContinuousOn (fun e => χ e * f2 e * rexp (-e)) (Set.Icc 0 (2 * L + 1)) :=
        ((hχ_cont.mul hf2_cont).mul (rexp_continuous.comp continuous_neg)).continuousOn
      rw [← riemannInt_sub (f := fun e => χ e * f1 e * rexp (-e)) (g := fun e => χ e * f2 e * rexp (-e))
        (by linarith : (0 : ℝ) ≤ 2 * L + 1) hc1 hc2]
      have hcongr : (fun e => χ e * f1 e * rexp (-e) - χ e * f2 e * rexp (-e)) =
          fun e => χ e * (f1 e - f2 e) * rexp (-e) := by ext e; ring
      rw [hcongr]
      have hcont_all : Continuous (fun e => χ e * (f1 e - f2 e) * rexp (-e)) :=
        (hχ_cont.mul (hf1_cont.sub hf2_cont)).mul (rexp_continuous.comp continuous_neg)
      rw [← riemannInt_split (by linarith : (0 : ℝ) ≤ 2 * L) (by linarith : 2 * L ≤ 2 * L + 1)
        hcont_all.continuousOn]
      congr 1
      refine riemannInt_congr (by linarith) fun e he => ?_
      rw [hχ_eq1 e he.2, one_mul, hf1_f2 e]
    -- Bound tail Riemann integral on [2L, 2L + 1] by rexp (-2L)!
    have htail_int : -rexp (-(2 * L)) ≤
        riemannInt (fun e => χ e * (f1 e - f2 e) * rexp (-e)) (2 * L) (2 * L + 1) := by
      have hcont_all : Continuous (fun e => χ e * (f1 e - f2 e) * rexp (-e)) :=
        (hχ_cont.mul (hf1_cont.sub hf2_cont)).mul (rexp_continuous.comp continuous_neg)
      have hle := riemannInt_mono (f := fun e => -(rexp (-e))) (by linarith : 2 * L ≤ 2 * L + 1)
        (rexp_continuous.comp continuous_neg).neg.continuousOn hcont_all.continuousOn fun e _ => by
          have h1 : -1 ≤ χ e * (f1 e - f2 e) := by
            have habs : |f1 e - f2 e| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith [asymSurv_nonneg (rlog t - e + rlog 1 + 1 / 2) (rlog t - e + rlog 2 + 1 / 2),
                asymSurv_le_one (rlog t - e + rlog 1 + 1 / 2) (rlog t - e + rlog 2 + 1 / 2),
                asymSurv_nonneg (rlog t - e + rlog 2 + 1 / 2) (rlog t - e + rlog 1 + 1 / 2),
                asymSurv_le_one (rlog t - e + rlog 2 + 1 / 2) (rlog t - e + rlog 1 + 1 / 2)]
            have hmul : -1 ≤ (1 : ℝ) * (-1) := by norm_num
            have hlow : -1 ≤ f1 e - f2 e := (abs_le.mp habs).1
            have : -(χ e) ≤ χ e * (f1 e - f2 e) := by
              have := mul_le_mul_of_nonneg_left hlow (hχ0 e); linarith
            linarith [hχ1 e]
          have := mul_le_mul_of_nonneg_right h1 (rexp_pos (-e)).le
          linarith
      have hneg_val : riemannInt (fun e => -(rexp (-e))) (2 * L) (2 * L + 1) =
          -(rexp (-(2 * L)) - rexp (-(2 * L + 1))) := by
        have h1 : (fun e => -(rexp (-e))) = fun e => (-1 : ℝ) * rexp (-e) := by ext e; ring
        have hcr : ContinuousOn (fun e : ℝ => rexp (-e)) (Set.Icc (2 * L) (2 * L + 1)) :=
          (rexp_continuous.comp continuous_neg).continuousOn
        rw [h1, riemannInt_const_mul (f := fun e => rexp (-e)) (-1) (by linarith : 2 * L ≤ 2 * L + 1) hcr,
          riemannInt_rexp_neg (by linarith)]
        ring
      rw [hneg_val] at hle
      linarith [rexp_pos (-(2 * L + 1))]
    -- Evaluate main integral t * ∫_0^{2L} q(L - e) * rexp (-e) de = rexp (-1/2 - δ/2) * ∫_0^L Φ(u) du ≥ c₁!
    have hmain_eq : t * riemannInt (fun e => q (L - e) * rexp (-e)) 0 (2 * L) =
        rexp (-1 / 2 - δ / 2) * riemannInt Φ 0 L := by
      -- Translate e = L + v (v ∈ [-L, L]), then negate v = -u!
      have htr : riemannInt (fun e => q (L - e) * rexp (-e)) 0 (2 * L) =
          riemannInt (fun u => q u * rexp (u - L)) (-L) L := by
        let G : ℝ → ℝ := fun v => q (-v) * rexp (-(v + L))
        have h1 := riemannInt_translate G (-L) L L
        have h1a : -L + L = 0 := by ring
        have h1b : L + L = 2 * L := by ring
        have h1f : (fun e => G (e - L)) = fun e => q (L - e) * rexp (-e) := by
          ext e; simp only [G]; congr 1 <;> congr 1 <;> ring
        rw [h1a, h1b, h1f] at h1
        rw [h1]
        have h2 := riemannInt_neg (f := fun u => q u * rexp (u - L)) (a := -L) (b := L) (by linarith)
          (hq_cont.mul (rexp_continuous.comp (continuous_id.sub continuous_const))).continuousOn
        have h2a : -(-L) = L := by ring
        have h2f : (fun v => q (-v) * rexp (-v - L)) = G := by
          ext v; simp only [G]; congr 1; congr 1; ring
        rw [h2a, h2f] at h2
        exact h2
      rw [htr]
      have hscale : ∀ u : ℝ, t * (q u * rexp (u - L)) = rexp (-1 / 2 - δ / 2) * (q u * rexp u) := fun u => by
        have ht_exp : t = rexp (rlog t) := (rexp_rlog ht_pos).symm
        conv_lhs => rw [ht_exp]
        rw [mul_left_comm, ← rexp_add, mul_left_comm, ← rexp_add]
        congr 2; simp only [L]; ring
      have hquL : ContinuousOn (fun u => q u * rexp (u - L)) (Set.Icc (-L) L) :=
        (hq_cont.mul (rexp_continuous.comp (continuous_id.sub continuous_const))).continuousOn
      rw [← riemannInt_const_mul (f := fun u => q u * rexp (u - L)) t (by linarith : -L ≤ L) hquL]
      have hcongr2 : (fun u => t * (q u * rexp (u - L))) = fun u => rexp (-1 / 2 - δ / 2) * (q u * rexp u) :=
        funext hscale
      rw [hcongr2, riemannInt_const_mul (f := fun u => q u * rexp u) (rexp (-1 / 2 - δ / 2))
        (by linarith : -L ≤ L) (hq_cont.mul rexp_continuous).continuousOn]
      congr 1
      -- Split ∫_{-L}^L q(u) rexp u du at 0 and fold [-L, 0] onto [0, L] using q(-u) = -q(u)!
      rw [← riemannInt_split (by linarith : -L ≤ 0) hL_pos.le (hq_cont.mul rexp_continuous).continuousOn]
      have hqn_cont : ContinuousOn (fun u => -(q u * rexp (-u))) (Set.Icc 0 L) :=
        (hq_cont.mul (rexp_continuous.comp continuous_neg)).neg.continuousOn
      have hleft : riemannInt (fun u => q u * rexp u) (-L) 0 =
          riemannInt (fun u => -(q u * rexp (-u))) 0 L := by
        have h := riemannInt_neg (f := fun u => -(q u * rexp (-u))) (a := 0) (b := L) hL_pos.le hqn_cont
        simp only [neg_zero, neg_neg] at h
        have hf : (fun u => -(q (-u) * rexp u)) = fun u => q u * rexp u := by
          ext u; rw [hq_odd u]; ring
        rwa [hf] at h
      rw [hleft, ← riemannInt_add (f := fun u => -(q u * rexp (-u))) (g := fun u => q u * rexp u)
        hL_pos.le hqn_cont (hq_cont.mul rexp_continuous).continuousOn]
      refine riemannInt_congr hL_pos.le fun u _ => by simp only [Φ]; ring
    have hmain_ge : c₁ ≤ t * riemannInt (fun e => q (L - e) * rexp (-e)) 0 (2 * L) := by
      rw [hmain_eq]
      refine mul_le_mul_of_nonneg_left ?_ (rexp_pos _).le
      rw [← riemannInt_split (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ L) hΦ_cont.continuousOn,
          ← riemannInt_split (by norm_num : (1 : ℝ) ≤ 2) hL2 hΦ_cont.continuousOn]
      have h1 : 0 ≤ riemannInt Φ 0 1 := riemannInt_nonneg (by norm_num) hΦ_cont.continuousOn (fun u hu => hΦ_nn u hu.1)
      have h2 : 0 ≤ riemannInt Φ 2 L := riemannInt_nonneg hL2 hΦ_cont.continuousOn (fun u hu => hΦ_nn u (by linarith [hu.1]))
      linarith
    have htrexp : t * rexp (-(2 * L)) = rexp (-1 - δ) / t := by
      have ht_exp : t = rexp (rlog t) := (rexp_rlog ht_pos).symm
      have hL2' : -(2 * L) = -2 * rlog t - 1 - δ := by simp only [L]; ring
      rw [hL2']
      have h1 : t * rexp (-2 * rlog t - 1 - δ) = rexp (rlog t) * rexp (-2 * rlog t - 1 - δ) := by rw [← ht_exp]
      rw [h1, ← rexp_add]
      have h2 : rlog t + (-2 * rlog t - 1 - δ) = (-1 - δ) - rlog t := by ring
      rw [h2, rexp_sub, rexp_rlog ht_pos]
    rw [show (riemannInt (fun e => χ e * f1 e * rexp (-e)) 0 (2 * L + 1) + exp1.expect (fun e => (1 - χ e) * f1 e)) -
          (riemannInt (fun e => χ e * f2 e * rexp (-e)) 0 (2 * L + 1) + exp1.expect (fun e => (1 - χ e) * f2 e)) =
          (riemannInt (fun e => χ e * f1 e * rexp (-e)) 0 (2 * L + 1) -
            riemannInt (fun e => χ e * f2 e * rexp (-e)) 0 (2 * L + 1)) +
          (exp1.expect (fun e => (1 - χ e) * f1 e) - exp1.expect (fun e => (1 - χ e) * f2 e)) by ring,
        hint_sub, mul_add, mul_add]
    have hmul_tail : -(t * rexp (-(2 * L))) ≤
        t * riemannInt (fun e => χ e * (f1 e - f2 e) * rexp (-e)) (2 * L) (2 * L + 1) := by
      have := mul_le_mul_of_nonneg_left htail_int ht_pos.le; linarith
    have hmul_rem : -(t * rexp (-(2 * L))) ≤
        t * (exp1.expect (fun e => (1 - χ e) * f1 e) - exp1.expect (fun e => (1 - χ e) * f2 e)) := by
      have := mul_le_mul_of_nonneg_left (by linarith [hrem1.1, hrem2.2] : -rexp (-(2 * L)) ≤
        exp1.expect (fun e => (1 - χ e) * f1 e) - exp1.expect (fun e => (1 - χ e) * f2 e)) ht_pos.le
      linarith
    have hpos_err : 0 ≤ rexp (-1 - δ) / t := div_nonneg (rexp_pos _).le ht_pos.le
    have h3 : 3 * rexp (-1 - δ) / t = 3 * (rexp (-1 - δ) / t) := by ring
    linarith
  -- Step 4: Take t → ∞ to get c₁ - d / M ≤ tailExp (nu1 hd) (bivVec hd 2 1 M) - tailExp (nu1 hd) (bivVec hd 1 2 M)!
  have ht21 := tailProb_tendsto_tailExp (by omega) (nu1_marginal hd) (z := bivVec hd 2 1 M) (fun k => by
    unfold bivVec; split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) k.val])
  have ht12 := tailProb_tendsto_tailExp (by omega) (nu1_marginal hd) (z := bivVec hd 1 2 M) (fun k => by
    unfold bivVec; split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) k.val])
  have hdiff_lim := ht21.sub ht12
  have hlow_lim : Tendsto (fun t : ℝ => c₁ - 3 * rexp (-1 - δ) / t - (d : ℝ) / M) atTop (𝓝 (c₁ - (d : ℝ) / M)) := by
    have h0 : Tendsto (fun t : ℝ => 3 * rexp (-1 - δ) / t) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (3 * rexp (-1 - δ))
    have h1 := ((tendsto_const_nhds (x := c₁)).sub h0).sub (tendsto_const_nhds (x := (d : ℝ) / M))
    simpa using h1
  refine le_of_tendsto_of_tendsto hlow_lim hdiff_lim ?_
  filter_upwards [eventually_ge_atTop (rexp 2)] with t ht
  have ht_pos : 0 < t := lt_of_lt_of_le (rexp_pos 2) ht
  have h1 := hlow21 t ht_pos
  have h2 := hhi12 t ht_pos
  have h3 := hP2_diff t ht_pos
  have h4 := hJ_lower t ht
  linarith

end AsymmetricTailExponent

/-! ### Section 5C: Fixed Marginal `rho0`, Standardization `psi`, Exact-Pareto Family `Q_eta` & Tail Theorems -/

section QEtaEngine

/-! #### 5C.1 Algebraic Lemmas for `add`, `withDensity`, `prod`, `map`, `iidSubProb` -/

lemma SubProbEq.add {Ω : Type*} [MeasurableSpace Ω]
    {μ₁ ν₁ μ₂ ν₂ : SubProbMeasure Ω}
    {h1 : μ₁.prob Set.univ + μ₂.prob Set.univ ≤ 1}
    {h2 : ν₁.prob Set.univ + ν₂.prob Set.univ ≤ 1}
    (heq1 : SubProbEq μ₁ ν₁) (heq2 : SubProbEq μ₂ ν₂) :
    SubProbEq (μ₁.add μ₂ h1) (ν₁.add ν₂ h2) := by
  intro s hs
  change μ₁.prob s + μ₂.prob s = ν₁.prob s + ν₂.prob s
  rw [heq1 s hs, heq2 s hs]

lemma SubProbMeasure.map_add {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ₁ μ₂ : SubProbMeasure Ω) (hsum : μ₁.prob Set.univ + μ₂.prob Set.univ ≤ 1)
    {g : Ω → Ω'} (hg : Measurable g) :
    SubProbEq ((μ₁.add μ₂ hsum).map g hg)
      ((μ₁.map g hg).add (μ₂.map g hg) hsum) := by
  intro s _; rfl

lemma SubProbMeasure.add_prod {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ₁ μ₂ : SubProbMeasure Ω) (ν : SubProbMeasure Ω')
    (hsum : μ₁.prob Set.univ + μ₂.prob Set.univ ≤ 1)
    (hsum' : (μ₁.prod ν).prob Set.univ + (μ₂.prod ν).prob Set.univ ≤ 1) :
    SubProbEq ((μ₁.add μ₂ hsum).prod ν) ((μ₁.prod ν).add (μ₂.prod ν) hsum') := by
  refine SubProbMeasure.ext_of_prod fun s hs t ht => ?_
  rw [SubProbMeasure.prod_rect _ _ hs ht]
  change (μ₁.prob s + μ₂.prob s) * ν.prob t = (μ₁.prod ν).prob (s ×ˢ t) + (μ₂.prod ν).prob (s ×ˢ t)
  rw [SubProbMeasure.prod_rect _ _ hs ht, SubProbMeasure.prod_rect _ _ hs ht, add_mul]

lemma SubProbMeasure.withDensity_add {Ω : Type*} [MeasurableSpace Ω] (μ : SubProbMeasure Ω)
    {w₁ w₂ : Ω → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (hw₁0 : ∀ x, 0 ≤ w₁ x) (hw₁1 : ∀ x, w₁ x ≤ 1)
    (hw₂0 : ∀ x, 0 ≤ w₂ x) (hw₂1 : ∀ x, w₂ x ≤ 1)
    (hsum1 : ∀ x, w₁ x + w₂ x ≤ 1)
    (hprob : (μ.withDensity w₁ hw₁ hw₁0 hw₁1).prob Set.univ +
      (μ.withDensity w₂ hw₂ hw₂0 hw₂1).prob Set.univ ≤ 1) :
    SubProbEq ((μ.withDensity w₁ hw₁ hw₁0 hw₁1).add (μ.withDensity w₂ hw₂ hw₂0 hw₂1) hprob)
      (μ.withDensity (fun x => w₁ x + w₂ x) (measurable_add_real hw₁ hw₂)
        (fun x => add_nonneg (hw₁0 x) (hw₂0 x)) hsum1) := by
  intro s hs
  classical
  change μ.expect (fun x => if x ∈ s then w₁ x else 0) + μ.expect (fun x => if x ∈ s then w₂ x else 0) =
    μ.expect (fun x => if x ∈ s then w₁ x + w₂ x else 0)
  have heq : (fun x => if x ∈ s then w₁ x + w₂ x else 0) =
      fun x => (if x ∈ s then w₁ x else 0) + (if x ∈ s then w₂ x else 0) := by
    ext x; split_ifs <;> ring
  rw [heq, μ.expect_add_fun
    (measurable_ite_real hs hw₁ measurable_const) (measurable_ite_real hs hw₂ measurable_const)
    (fun x => by split_ifs <;> [exact hw₁0 x; exact le_rfl])
    (fun x => by split_ifs <;> [exact hw₂0 x; exact le_rfl])
    (fun x => by split_ifs <;> [exact hsum1 x; norm_num])]

lemma SubProbMeasure.withDensity_one {Ω : Type*} [MeasurableSpace Ω] (μ : SubProbMeasure Ω) :
    SubProbEq (μ.withDensity (fun _ => (1 : ℝ)) measurable_const (fun _ => zero_le_one) (fun _ => le_rfl)) μ := by
  intro s _
  classical
  change μ.expect (fun x => if x ∈ s then (1 : ℝ) else 0) = μ.prob s
  exact μ.expect_indicator

lemma SubProbMeasure.withDensity_congr {Ω : Type*} [MeasurableSpace Ω] (μ : SubProbMeasure Ω)
    {w₁ w₂ : Ω → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (hw₁0 : ∀ x, 0 ≤ w₁ x) (hw₁1 : ∀ x, w₁ x ≤ 1)
    (hw₂0 : ∀ x, 0 ≤ w₂ x) (hw₂1 : ∀ x, w₂ x ≤ 1)
    (heq : ∀ x, w₁ x = w₂ x) :
    SubProbEq (μ.withDensity w₁ hw₁ hw₁0 hw₁1) (μ.withDensity w₂ hw₂ hw₂0 hw₂1) := by
  intro s _
  classical
  change μ.expect (fun x => if x ∈ s then w₁ x else 0) = μ.expect (fun x => if x ∈ s then w₂ x else 0)
  exact μ.expect_congr fun x => by rw [heq x]

lemma SubProbMeasure.withDensity_le {Ω : Type*} [MeasurableSpace Ω] (μ : SubProbMeasure Ω)
    {w₁ w₂ : Ω → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (hw₁0 : ∀ x, 0 ≤ w₁ x) (hw₁1 : ∀ x, w₁ x ≤ 1)
    (hw₂0 : ∀ x, 0 ≤ w₂ x) (hw₂1 : ∀ x, w₂ x ≤ 1)
    (hle : ∀ x, w₁ x ≤ w₂ x) {s : Set Ω} (hs : MeasurableSet s) :
    (μ.withDensity w₁ hw₁ hw₁0 hw₁1).prob s ≤ (μ.withDensity w₂ hw₂ hw₂0 hw₂1).prob s := by
  classical
  exact μ.expect_mono (measurable_ite_real hs hw₁ measurable_const)
    (measurable_ite_real hs hw₂ measurable_const) fun x => by
      split_ifs
      · exact hle x
      · exact le_rfl

lemma SubProbMeasure.withDensity_prod_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : SubProbMeasure Ω) (ν : SubProbMeasure Ω')
    {w₁ w₂ : Ω → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (hw₁0 : ∀ x, 0 ≤ w₁ x) (hw₁1 : ∀ x, w₁ x ≤ 1)
    (hw₂0 : ∀ x, 0 ≤ w₂ x) (hw₂1 : ∀ x, w₂ x ≤ 1)
    (hle : ∀ x, w₁ x ≤ w₂ x) {A : Set (Ω × Ω')} (hA : MeasurableSet A) :
    ((μ.withDensity w₁ hw₁ hw₁0 hw₁1).prod ν).prob A ≤
      ((μ.withDensity w₂ hw₂ hw₂0 hw₂1).prod ν).prob A := by
  have h1 : Measurable (fun x : Ω => ν.prob {y : Ω' | (x, y) ∈ A}) := measurable_prod_slice ν hA
  -- Compare expectApprox term-by-term!
  refine ciSup_le fun m => le_trans ?_
    (le_ciSup ((μ.withDensity w₂ hw₂ hw₂0 hw₂1).expectApprox_bddAbove h1) m)
  unfold SubProbMeasure.expectApprox
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
  exact μ.withDensity_le hw₁ hw₂ hw₁0 hw₁1 hw₂0 hw₂1 hle (measurable_real_iff.mp h1 _)

lemma SubProbMeasure.withDensity_const_mul {Ω : Type*} [MeasurableSpace Ω] (μ : SubProbMeasure Ω)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {w : Ω → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    {s : Set Ω} (hs : MeasurableSet s) :
    (μ.withDensity (fun x => c * w x) (measurable_const_mul_real c hw)
      (fun x => mul_nonneg hc0 (hw0 x)) (fun x => mul_le_one₀ hc1 (hw0 x) (hw1 x))).prob s =
      c * (μ.withDensity w hw hw0 hw1).prob s := by
  classical
  change μ.expect (fun x => if x ∈ s then c * w x else 0) = c * μ.expect (fun x => if x ∈ s then w x else 0)
  have heq : (fun x => if x ∈ s then c * w x else 0) = fun x => c * (if x ∈ s then w x else 0) := by
    ext x; split_ifs <;> ring
  rw [heq, μ.expect_const_mul_fun hc0 hc1 (measurable_ite_real hs hw measurable_const)
    (fun x => by split_ifs <;> [exact hw0 x; exact le_rfl])
    (fun x => by split_ifs <;> [exact hw1 x; exact zero_le_one])]

lemma SubProbMeasure.withDensity_prob_univ {Ω : Type*} [MeasurableSpace Ω] (μ : SubProbMeasure Ω)
    {w : Ω → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) :
    (μ.withDensity w hw hw0 hw1).prob Set.univ = μ.expect w := by
  unfold SubProbMeasure.withDensity
  simp only [Set.mem_univ, ↓reduceIte]

lemma SubProbMeasure.withDensity_add_prob_univ_le {Ω : Type*} [MeasurableSpace Ω] (μ : SubProbMeasure Ω)
    {w₁ w₂ : Ω → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (hw₁0 : ∀ x, 0 ≤ w₁ x) (hw₁1 : ∀ x, w₁ x ≤ 1)
    (hw₂0 : ∀ x, 0 ≤ w₂ x) (hw₂1 : ∀ x, w₂ x ≤ 1)
    (hsum : ∀ x, w₁ x + w₂ x ≤ 1) :
    (μ.withDensity w₁ hw₁ hw₁0 hw₁1).prob Set.univ + (μ.withDensity w₂ hw₂ hw₂0 hw₂1).prob Set.univ ≤ 1 := by
  rw [μ.withDensity_prob_univ, μ.withDensity_prob_univ, ← μ.expect_add_fun hw₁ hw₂ hw₁0 hw₂0 hsum]
  exact le_trans (μ.expect_le_univ (measurable_add_real hw₁ hw₂)) μ.prob_univ_le_one

lemma SubProbMeasure.withDensity_const_prod {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : SubProbMeasure Ω) (ν : SubProbMeasure Ω')
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {w : Ω → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    {A : Set (Ω × Ω')} (hA : MeasurableSet A) :
    ((μ.withDensity (fun x => c * w x) (measurable_const_mul_real c hw)
      (fun x => mul_nonneg hc0 (hw0 x)) (fun x => mul_le_one₀ hc1 (hw0 x) (hw1 x))).prod ν).prob A =
      c * ((μ.withDensity w hw hw0 hw1).prod ν).prob A := by
  let μc := μ.withDensity (fun x => c * w x) (measurable_const_mul_real c hw)
    (fun x => mul_nonneg hc0 (hw0 x)) (fun x => mul_le_one₀ hc1 (hw0 x) (hw1 x))
  have hslice_m : Measurable (fun x : Ω => ν.prob {y : Ω' | (x, y) ∈ A}) := SubProbMeasure.measurable_prod_slice ν hA
  have hterm : ∀ m : ℕ, SubProbMeasure.expectApprox μc
      (fun x => ν.prob {y | (x, y) ∈ A}) m =
      c * SubProbMeasure.expectApprox (μ.withDensity w hw hw0 hw1)
        (fun x => ν.prob {y | (x, y) ∈ A}) m := fun m => by
    unfold SubProbMeasure.expectApprox
    have hsum : ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m),
        μc.prob {x | (k : ℝ) / (2 : ℝ) ^ m < ν.prob {y | (x, y) ∈ A}} =
        c * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m),
          (μ.withDensity w hw hw0 hw1).prob {x | (k : ℝ) / (2 : ℝ) ^ m < ν.prob {y | (x, y) ∈ A}} := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ =>
        μ.withDensity_const_mul hc0 hc1 hw hw0 hw1 (measurable_real_iff.mp hslice_m _)
    rw [hsum]; ring
  have ht1 := μc.expectApprox_tendsto hslice_m
  have ht2 := ((μ.withDensity w hw hw0 hw1).expectApprox_tendsto hslice_m).const_mul c
  exact tendsto_nhds_unique ht1 (ht2.congr fun m => (hterm m).symm)

lemma SubProbEq.iidSubProb {Ω : Type*} [MeasurableSpace Ω] {μ ν : SubProbMeasure Ω}
    (h : SubProbEq μ ν) (n : ℕ) : SubProbEq (SubProbMeasure.iidSubProb μ n) (SubProbMeasure.iidSubProb ν n) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih => exact (SubProbMeasure.prod_congr h ih).map SubProbMeasure.measurable_finCons

/-! #### 5C.2 Fixed Univariate Marginal `rho0`, CDF `F0`, and Standardization `psi` -/

/-- Common raw univariate marginal `ρ₀ = Law(R * W)` for `R ~ Pareto(1)`, `W ~ logNormal1`. -/
noncomputable def rho0 : SubProbMeasure ℝ :=
  (pareto1.prod logNormal1).map (fun p : ℝ × ℝ => p.1 * p.2)
    (measurable_mul_real measurable_fst measurable_snd)

lemma rho0_univ : rho0.prob Set.univ = 1 := by
  change (pareto1.prod logNormal1).prob Set.univ = 1
  rw [SubProbMeasure.prod_univ, pareto1_univ, logNormal1_univ, mul_one]

/-- Fixed univariate marginal CDF `F₀(x) = ρ₀((-∞, x])`. -/
noncomputable def F0 (x : ℝ) : ℝ := rho0.prob (Set.Iic x)

lemma F0_mono : Monotone F0 := fun _ _ hxy =>
  rho0.prob_mono (measurableSet_Iic_real _) (measurableSet_Iic_real _) (Set.Iic_subset_Iic.mpr hxy)

lemma F0_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : F0 x = 0 := by
  apply le_antisymm _ (rho0.prob_nonneg _)
  have hle : F0 x ≤ rho0.prob (Set.Iic 0) := F0_mono hx
  refine le_trans hle ?_
  change (pareto1.prod logNormal1).prob {p : ℝ × ℝ | p.1 * p.2 ≤ 0} ≤ 0
  have hsub : {p : ℝ × ℝ | p.1 * p.2 ≤ 0} ⊆ Set.Iic (0 : ℝ) ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Iic (0 : ℝ) := by
    rintro ⟨r, w⟩ hrw
    simp only [Set.mem_setOf_eq] at hrw
    simp only [Set.mem_union, Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, true_and]
    by_contra hnot; push_neg at hnot
    linarith [mul_pos hnot.1 hnot.2]
  have hA_m : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 ≤ 0} :=
    (measurable_mul_real measurable_fst measurable_snd) (measurableSet_Iic_real 0)
  have hB1 : MeasurableSet (Set.Iic (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
    (measurableSet_Iic_real 0).prod MeasurableSet.univ
  have hB2 : MeasurableSet ((Set.univ : Set ℝ) ×ˢ Set.Iic (0 : ℝ)) :=
    MeasurableSet.univ.prod (measurableSet_Iic_real 0)
  have h1 := le_trans ((pareto1.prod logNormal1).prob_mono hA_m (hB1.union hB2) hsub)
    ((pareto1.prod logNormal1).prob_union_le hB1 hB2)
  rw [SubProbMeasure.prod_rect _ _ (measurableSet_Iic_real 0) MeasurableSet.univ,
    SubProbMeasure.prod_rect _ _ MeasurableSet.univ (measurableSet_Iic_real 0)] at h1
  have hp0 : pareto1.prob (Set.Iic 0) = 0 := by rw [pareto1_Iic]; simp [paretoCDF]
  have hw0 : logNormal1.prob (Set.Iic 0) = 0 := by
    change stdNormal.prob {z : ℝ | rexp (z - 1 / 2) ≤ 0} = 0
    have hemp : {z : ℝ | rexp (z - 1 / 2) ≤ 0} = ∅ := by
      ext z; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]; exact rexp_pos _
    rw [hemp, stdNormal.prob_empty]
  rw [hp0, hw0, zero_mul, mul_zero, add_zero] at h1
  exact h1

lemma one_sub_F0_eq_expect {x : ℝ} (hx : 0 < x) :
    1 - F0 x = stdNormal.expect (fun z => min 1 (rexp (z - 1 / 2) / x)) := by
  have hcompl : 1 - F0 x = rho0.prob (Set.Ioi x) := by
    have h := rho0.prob_compl (measurableSet_Iic_real x)
    have hset : (Set.Iic x)ᶜ = Set.Ioi x := by ext t; simp
    rw [hset, rho0_univ] at h; unfold F0; linarith
  rw [hcompl]
  change (pareto1.prod logNormal1).prob {p : ℝ × ℝ | x < p.1 * p.2} = _
  have hcomm := SubProbMeasure.prod_comm pareto1 logNormal1 {p : ℝ × ℝ | x < p.2 * p.1}
    (measurable_real_iff.mp (measurable_mul_real measurable_snd measurable_fst) x)
  change (pareto1.prod logNormal1).prob {p : ℝ × ℝ | x < p.1 * p.2} =
    (logNormal1.prod pareto1).prob {p : ℝ × ℝ | x < p.2 * p.1} at hcomm
  rw [hcomm]
  change logNormal1.expect (fun w => pareto1.prob {r : ℝ | x < r * w}) = _
  rw [logNormal1, SubProbMeasure.expect_map]
  refine stdNormal.expect_congr fun z => ?_
  dsimp only [Function.comp_apply]
  have hw_pos : 0 < rexp (z - 1 / 2) := rexp_pos _
  have hset : {r : ℝ | x < r * rexp (z - 1 / 2)} = Set.Ioi (x / rexp (z - 1 / 2)) := by
    ext r; simp only [Set.mem_setOf_eq, Set.mem_Ioi, div_lt_iff₀ hw_pos]
  rw [hset, pareto1_Ioi]
  rcases le_total 1 (x / rexp (z - 1 / 2)) with hle | hge
  · rw [max_eq_right hle]
    have hinv : rexp (z - 1 / 2) / x ≤ 1 := by rw [div_le_one hx]; exact (one_le_div hw_pos).mp hle
    rw [min_eq_right hinv]; field_simp [hx.ne', hw_pos.ne']
  · rw [max_eq_left hge, div_one]
    have hinv : 1 ≤ rexp (z - 1 / 2) / x := by rw [one_le_div hx]; exact (div_le_one hw_pos).mp hge
    rw [min_eq_left hinv]

lemma one_sub_F0_pos (x : ℝ) : 0 < 1 - F0 x := by
  by_cases hx : x ≤ 0
  · rw [F0_eq_zero_of_nonpos hx]; norm_num
  · push_neg at hx
    rw [one_sub_F0_eq_expect hx]
    have hge : stdNormal.prob (Set.Ioi (rlog x + 1 / 2)) ≤
        stdNormal.expect (fun z => min 1 (rexp (z - 1 / 2) / x)) := by
      classical
      rw [← stdNormal.expect_indicator]
      refine stdNormal.expect_mono
        (measurable_ite_real (measurableSet_Ioi_real _) measurable_const measurable_const)
        (measurable_of_continuous_real (continuous_const.min
          ((rexp_continuous.comp (continuous_id.sub continuous_const)).div_const x))) fun z => ?_
      by_cases hz : z ∈ Set.Ioi (rlog x + 1 / 2)
      · rw [if_pos hz]
        have h1 : x ≤ rexp (z - 1 / 2) := by
          rw [← rexp_rlog hx]; exact rexp_strictMono.monotone (by linarith [Set.mem_Ioi.mp hz])
        rw [min_eq_left ((one_le_div hx).mpr h1)]
      · rw [if_neg hz]
        exact le_min zero_le_one (div_nonneg (rexp_pos _).le hx.le)
    rw [stdNormal_Ioi] at hge
    linarith [normalCDF_lt_one (rlog x + 1 / 2)]

lemma F0_strictMonoOn : StrictMonoOn F0 (Set.Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ h12
  have hx₁_pos : 0 < x₁ := hx₁
  have hx₂_pos : 0 < x₂ := hx₂
  suffices h : 1 - F0 x₂ < 1 - F0 x₁ by linarith
  rw [one_sub_F0_eq_expect hx₁_pos, one_sub_F0_eq_expect hx₂_pos]
  let f1 : ℝ → ℝ := fun z => min 1 (rexp (z - 1 / 2) / x₁)
  let f2 : ℝ → ℝ := fun z => min 1 (rexp (z - 1 / 2) / x₂)
  have hf1_m : Measurable f1 := measurable_of_continuous_real
    (continuous_const.min ((rexp_continuous.comp (continuous_id.sub continuous_const)).div_const x₁))
  have hf2_m : Measurable f2 := measurable_of_continuous_real
    (continuous_const.min ((rexp_continuous.comp (continuous_id.sub continuous_const)).div_const x₂))
  let a : ℝ := rlog x₁ - 1 / 2
  let b : ℝ := rlog x₁ + 1 / 2
  have ha_def : a = rlog x₁ - 1 / 2 := rfl
  have hb_def : b = rlog x₁ + 1 / 2 := rfl
  let δ : ℝ := min (1 / 2) (rexp (a - 1 / 2) * (1 / x₁ - 1 / x₂))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (mul_pos (rexp_pos _) (sub_pos.mpr (one_div_lt_one_div_of_lt hx₁_pos h12)))
  classical
  let bump : ℝ → ℝ := fun z => if z ∈ Set.Ioo a b then δ else 0
  have hbump_m : Measurable bump := measurable_ite_real (measurableSet_Ioo_real a b) measurable_const measurable_const
  have hle : ∀ z : ℝ, f2 z + bump z ≤ f1 z := fun z => by
    by_cases hz : z ∈ Set.Ioo a b
    · rw [show bump z = δ from if_pos hz]
      have hlt1 : rexp (z - 1 / 2) < x₁ := by
        rw [← rexp_rlog hx₁_pos]; exact rexp_strictMono (by linarith [hz.2, hb_def])
      have hlt2 : rexp (z - 1 / 2) < x₂ := lt_trans hlt1 h12
      have hge_a : rexp (a - 1 / 2) ≤ rexp (z - 1 / 2) := rexp_strictMono.monotone (by linarith [hz.1])
      have hf1z : f1 z = rexp (z - 1 / 2) / x₁ := min_eq_right ((div_le_one hx₁_pos).mpr hlt1.le)
      have hf2z : f2 z = rexp (z - 1 / 2) / x₂ := min_eq_right ((div_le_one hx₂_pos).mpr hlt2.le)
      rw [hf1z, hf2z]
      have hdiff : rexp (z - 1 / 2) / x₁ - rexp (z - 1 / 2) / x₂ = rexp (z - 1 / 2) * (1 / x₁ - 1 / x₂) := by ring
      have hδ_le : δ ≤ rexp (a - 1 / 2) * (1 / x₁ - 1 / x₂) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_right hge_a (sub_nonneg.mpr (one_div_le_one_div_of_le hx₁_pos h12.le))
      linarith
    · rw [show bump z = 0 from if_neg hz, add_zero]
      exact min_le_min_left 1 (div_le_div_of_nonneg_left (rexp_pos _).le hx₁_pos h12.le)
  have hsum1 : ∀ z : ℝ, f2 z + bump z ≤ 1 := fun z => le_trans (hle z) (min_le_left _ _)
  have hexp_le := stdNormal.expect_mono (measurable_add_real hf2_m hbump_m) hf1_m hle
  rw [stdNormal.expect_add_fun hf2_m hbump_m
    (fun z => le_min zero_le_one (div_nonneg (rexp_pos _).le hx₂_pos.le))
    (fun z => by simp only [bump]; split_ifs <;> [exact hδ_pos.le; exact le_rfl]) hsum1] at hexp_le
  have hbump_eq : stdNormal.expect bump = δ * (normalCDF b - normalCDF a) := by
    have h1 : bump = fun z => δ * (if z ∈ Set.Ioo a b then (1 : ℝ) else 0) := by
      ext z; simp only [bump]; split_ifs <;> ring
    rw [h1, stdNormal.expect_const_mul_fun hδ_pos.le (le_trans (min_le_left _ _) (by norm_num))
      (measurable_ite_real (measurableSet_Ioo_real a b) measurable_const measurable_const)
      (fun _ => by split_ifs <;> norm_num) (fun _ => by split_ifs <;> norm_num),
      stdNormal.expect_indicator, stdNormal_Ioo (by linarith [ha_def, hb_def] : a ≤ b)]
  have hpos_bump : 0 < stdNormal.expect bump := by
    rw [hbump_eq]; exact mul_pos hδ_pos (sub_pos.mpr (normalCDF_strictMono (by linarith [ha_def, hb_def])))
  linarith

private lemma abs_min_one_div_sub_le {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y) :
    |min 1 (a / y) - min 1 (a / x)| ≤ |y - x| / min x y := by
  have hstep : ∀ u v : ℝ, 0 < u → u ≤ v →
      0 ≤ min 1 (a / u) - min 1 (a / v) ∧ min 1 (a / u) - min 1 (a / v) ≤ (v - u) / u := by
    intro u v hu huv
    have hv : 0 < v := lt_of_lt_of_le hu huv
    have hle : a / v ≤ a / u := div_le_div_of_nonneg_left ha hu huv
    refine ⟨sub_nonneg.mpr (min_le_min_left 1 hle), ?_⟩
    by_cases h1 : 1 ≤ a / v
    · rw [min_eq_left h1, min_eq_left (le_trans h1 hle), sub_self]; exact div_nonneg (by linarith) hu.le
    · push_neg at h1
      rw [min_eq_right h1.le]
      by_cases h2 : a / u ≤ 1
      · rw [min_eq_right h2]
        have hdiff : a / u - a / v = (a / v) * ((v - u) / u) := by field_simp [hu.ne', hv.ne']
        rw [hdiff]
        have := mul_le_mul_of_nonneg_right h1.le (div_nonneg (sub_nonneg.mpr huv) hu.le)
        linarith
      · push_neg at h2
        rw [min_eq_left h2.le]
        have ha_gt : u < a := (one_lt_div hu).mp h2
        have hdiff : 1 - a / v = (v - a) / v := by field_simp [hv.ne']
        rw [hdiff]
        calc (v - a) / v ≤ (v - u) / v := div_le_div_of_nonneg_right (by linarith) hv.le
          _ ≤ (v - u) / u := div_le_div_of_nonneg_left (by linarith) hu huv
  rcases le_total x y with hxy | hyx
  · obtain ⟨h0, hup⟩ := hstep x y hx hxy
    rw [abs_sub_comm, abs_of_nonneg h0, min_eq_left hxy, abs_of_nonneg (by linarith)]
    exact hup
  · obtain ⟨h0, hup⟩ := hstep y x hy hyx
    rw [abs_of_nonneg h0, min_eq_right hyx, abs_sub_comm, abs_of_nonneg (by linarith)]
    exact hup

lemma F0_continuous : Continuous F0 := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · -- x < 0: F0 = 0 on (-∞, 0]
    refine ⟨-x / 2, by linarith, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hy0 : y ≤ 0 := by linarith [(abs_lt.mp hy).2]
    rw [F0_eq_zero_of_nonpos hx_neg.le, F0_eq_zero_of_nonpos hy0, sub_self, abs_zero]
    exact hε
  · -- x = 0: F0 y ≤ normalCDF (rlog y + 1/2) → 0 as y → 0+!
    obtain ⟨M, hM⟩ := eventually_atBot.mp ((tendsto_order.mp normalCDF_tendsto_atBot).2 ε hε)
    refine ⟨rexp (M - 1 / 2), rexp_pos _, fun y hy => ?_⟩
    rw [Real.dist_eq, sub_zero] at hy
    rw [Real.dist_eq, F0_eq_zero_of_nonpos le_rfl, sub_zero]
    by_cases hy0 : y ≤ 0
    · rw [F0_eq_zero_of_nonpos hy0, abs_zero]; exact hε
    · push_neg at hy0
      have hylt : y < rexp (M - 1 / 2) := (abs_lt.mp hy).2
      have hlog : rlog y < M - 1 / 2 := by
        rw [← rlog_rexp (M - 1 / 2)]
        exact rlog_strictMonoOn (Set.mem_Ioi.mpr hy0) (Set.mem_Ioi.mpr (rexp_pos _)) hylt
      have hge : 1 - normalCDF (rlog y + 1 / 2) ≤ 1 - F0 y := by
        rw [one_sub_F0_eq_expect hy0, ← stdNormal_Ioi]
        classical
        rw [← stdNormal.expect_indicator]
        refine stdNormal.expect_mono
          (measurable_ite_real (measurableSet_Ioi_real _) measurable_const measurable_const)
          (measurable_of_continuous_real (continuous_const.min
            ((rexp_continuous.comp (continuous_id.sub continuous_const)).div_const y))) fun z => ?_
        by_cases hz : z ∈ Set.Ioi (rlog y + 1 / 2)
        · rw [if_pos hz]
          have h1 : y ≤ rexp (z - 1 / 2) := by
            rw [← rexp_rlog hy0]; exact rexp_strictMono.monotone (by linarith [Set.mem_Ioi.mp hz])
          rw [min_eq_left ((one_le_div hy0).mpr h1)]
        · rw [if_neg hz]; exact le_min zero_le_one (div_nonneg (rexp_pos _).le hy0.le)
      have hF0_nn : 0 ≤ F0 y := rho0.prob_nonneg _
      rw [abs_of_nonneg hF0_nn]
      have hlt_eps : normalCDF (rlog y + 1 / 2) < ε := hM (rlog y + 1 / 2) (by linarith)
      linarith
  · -- x > 0: local Lipschitz |F0 y - F0 x| ≤ |y - x| / (x / 2)!
    refine ⟨min (x / 2) (ε * (x / 2)), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hlt1 : |y - x| < x / 2 := lt_of_lt_of_le hy (min_le_left _ _)
    have hlt2 : |y - x| < ε * (x / 2) := lt_of_lt_of_le hy (min_le_right _ _)
    have hy_gt : x / 2 < y := by linarith [(abs_lt.mp hlt1).1]
    have hy_pos : 0 < y := by linarith
    have hmin_ge : x / 2 ≤ min x y := le_min (by linarith) hy_gt.le
    let fx : ℝ → ℝ := fun z => min 1 (rexp (z - 1 / 2) / x)
    let fy : ℝ → ℝ := fun z => min 1 (rexp (z - 1 / 2) / y)
    have hfx_m : Measurable fx := measurable_of_continuous_real
      (continuous_const.min ((rexp_continuous.comp (continuous_id.sub continuous_const)).div_const x))
    have hfy_m : Measurable fy := measurable_of_continuous_real
      (continuous_const.min ((rexp_continuous.comp (continuous_id.sub continuous_const)).div_const y))
    have hpw : ∀ z : ℝ, |fy z - fx z| ≤ |y - x| / (x / 2) := fun z =>
      le_trans (abs_min_one_div_sub_le (rexp_pos _).le hx_pos hy_pos)
        (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hmin_ge)
    have hdiff_eq : F0 y - F0 x = stdNormal.expect fx - stdNormal.expect fy := by
      have h1 := one_sub_F0_eq_expect hx_pos
      have h2 := one_sub_F0_eq_expect hy_pos
      linarith
    rw [hdiff_eq]
    have habs_le : |stdNormal.expect fx - stdNormal.expect fy| ≤ |y - x| / (x / 2) := by
      rw [abs_le]; constructor
      · have h := stdNormal.expect_add_const_le (ε := |y - x| / (x / 2)) hfy_m hfx_m (by positivity)
          (fun z => by linarith [(abs_le.mp (hpw z)).2])
          (fun z => le_min zero_le_one (div_nonneg (rexp_pos _).le hy_pos.le))
          (fun z => le_min zero_le_one (div_nonneg (rexp_pos _).le hx_pos.le))
          (fun z => min_le_left _ _)
        rw [stdNormal_univ, mul_one] at h; linarith
      · have h := stdNormal.expect_add_const_le (ε := |y - x| / (x / 2)) hfx_m hfy_m (by positivity)
          (fun z => by linarith [(abs_le.mp (hpw z)).1])
          (fun z => le_min zero_le_one (div_nonneg (rexp_pos _).le hx_pos.le))
          (fun z => le_min zero_le_one (div_nonneg (rexp_pos _).le hy_pos.le))
          (fun z => min_le_left _ _)
        rw [stdNormal_univ, mul_one] at h; linarith
    have hlt_eps : |y - x| / (x / 2) < ε := (div_lt_iff₀ (by positivity)).mpr hlt2
    linarith

lemma F0_tail_tendsto : Tendsto (fun x : ℝ => x * (1 - F0 x)) atTop (𝓝 1) := by
  have h1 := pareto_prod_logNormal1_tail_tendsto (c := 1) one_pos
  simp only [mul_one, div_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hcompl : 1 - F0 x = rho0.prob (Set.Ioi x) := by
    have h := rho0.prob_compl (measurableSet_Iic_real x)
    have hset : (Set.Iic x)ᶜ = Set.Ioi x := by ext t; simp
    rw [hset, rho0_univ] at h; unfold F0; linarith
  rw [hcompl]
  rfl

lemma F0_tendsto_atTop : Tendsto F0 atTop (𝓝 1) := by
  have h0 : Tendsto (fun x : ℝ => 1 - F0 x) atTop (𝓝 0) := by
    have hinv : Tendsto (fun x : ℝ => x⁻¹ * (x * (1 - F0 x))) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.mul F0_tail_tendsto
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hx.ne']
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  simpa using h

/-- Exact Pareto marginal standardization transform `ψ(x) = 1 / (1 - F₀(x))`. -/
noncomputable def psi (x : ℝ) : ℝ := 1 / (1 - F0 x)

lemma psi_continuous : Continuous psi :=
  continuous_const.div (continuous_const.sub F0_continuous) fun x => (one_sub_F0_pos x).ne'

lemma psi_eq_one_of_nonpos {x : ℝ} (hx : x ≤ 0) : psi x = 1 := by
  simp [psi, F0_eq_zero_of_nonpos hx]

lemma psi_strictMonoOn : StrictMonoOn psi (Set.Ioi 0) := by
  intro x hx y hy hxy
  unfold psi
  exact one_div_lt_one_div_of_lt (one_sub_F0_pos y) (by linarith [F0_strictMonoOn hx hy hxy])

lemma psi_pos_of_pos {x : ℝ} (hx : 0 < x) : 1 < psi x := by
  have hF0_pos : 0 < F0 x := by
    have h1 := F0_strictMonoOn (Set.mem_Ioi.mpr (by linarith : 0 < x / 2)) (Set.mem_Ioi.mpr hx) (by linarith)
    have h0 : 0 ≤ F0 (x / 2) := rho0.prob_nonneg _
    linarith
  unfold psi
  rw [one_lt_div (one_sub_F0_pos x)]
  linarith

lemma psi_div_id_tendsto_one : Tendsto (fun x : ℝ => psi x / x) atTop (𝓝 1) := by
  have h := F0_tail_tendsto.inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [psi]
  field_simp [hx.ne', (one_sub_F0_pos x).ne']

/-- Pushing `rho0` forward by `psi` produces the EXACT standard `pareto1` measure! -/
lemma rho0_map_psi_eq_pareto1 :
    SubProbEq (rho0.map psi (measurable_of_continuous_real psi_continuous)) pareto1 := by
  refine SubProbMeasure.ext_of_Iic (rho0_univ.trans pareto1_univ.symm) fun t => ?_
  rw [pareto1_Iic]
  change rho0.prob {x : ℝ | psi x ≤ t} = paretoCDF t
  by_cases ht : t ≤ 1
  · rw [paretoCDF, if_pos ht]
    have hsub : {x : ℝ | psi x ≤ t} ⊆ Set.Iic 0 := by
      intro x hx
      simp only [Set.mem_setOf_eq] at hx
      simp only [Set.mem_Iic]
      by_contra hpos; push_neg at hpos
      linarith [psi_pos_of_pos hpos]
    exact le_antisymm (le_trans (rho0.prob_mono (measurable_of_continuous_real psi_continuous (measurableSet_Iic_real t))
      (measurableSet_Iic_real 0) hsub) (F0_eq_zero_of_nonpos le_rfl).le) (rho0.prob_nonneg _)
  · push_neg at ht
    rw [paretoCDF, if_neg (not_le.mpr ht)]
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    have hval_lt1 : 1 - 1 / t < 1 := by linarith [div_pos one_pos ht_pos]
    obtain ⟨B, hB⟩ := eventually_atTop.mp ((tendsto_order.mp F0_tendsto_atTop).1 (1 - 1 / t) hval_lt1)
    let M := max B 1
    have hM_nn : 0 ≤ M := le_trans zero_le_one (le_max_right _ _)
    have hFM : 1 - 1 / t ≤ F0 M := (hB M (le_max_left _ _)).le
    have hF0_0 : F0 0 = 0 := F0_eq_zero_of_nonpos le_rfl
    have htarget_mem : 1 - 1 / t ∈ Set.Icc (F0 0) (F0 M) :=
      ⟨by rw [hF0_0]; exact sub_nonneg.mpr ((div_le_one ht_pos).mpr ht.le), hFM⟩
    obtain ⟨x_t, hx_mem, hx_eq⟩ := intermediate_value_Icc hM_nn F0_continuous.continuousOn htarget_mem
    have hxt_pos : 0 < x_t := by
      by_contra hle; push_neg at hle
      rw [F0_eq_zero_of_nonpos hle] at hx_eq
      have h1t : 1 / t < 1 := (div_lt_one ht_pos).mpr ht
      linarith
    have hset : {x : ℝ | psi x ≤ t} = Set.Iic x_t := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_Iic]
      have hiff_F : psi x ≤ t ↔ F0 x ≤ 1 - 1 / t := by
        unfold psi
        rw [div_le_iff₀ (one_sub_F0_pos x)]
        constructor
        · intro h
          have := (div_le_iff₀ ht_pos).mpr (by linarith : 1 ≤ (1 - F0 x) * t)
          linarith
        · intro h
          have h1 : 1 / t ≤ 1 - F0 x := by linarith
          have := (div_le_iff₀ ht_pos).mp h1
          linarith
      rw [hiff_F, ← hx_eq]
      constructor
      · intro hF
        by_contra hgt; push_neg at hgt
        linarith [F0_strictMonoOn (Set.mem_Ioi.mpr hxt_pos) (Set.mem_Ioi.mpr (lt_trans hxt_pos hgt)) hgt]
      · intro hle; exact F0_mono hle
    rw [hset]
    exact hx_eq

/-- Coordinatewise standardization map `Ψ(v)_j = ψ(v_j)` on `ℝ^d`. -/
noncomputable def Psi {d : ℕ} (v : Fin d → ℝ) : Fin d → ℝ := fun j => psi (v j)

lemma measurable_Psi {d : ℕ} : Measurable (Psi (d := d)) :=
  measurable_pi_iff.mpr fun j => (measurable_of_continuous_real psi_continuous).comp (measurable_pi_apply j)

/-- Radial-spectral scaling map `(r, w) ↦ (r * w_j)_j`. -/
def scaleVec {d : ℕ} (p : ℝ × (Fin d → ℝ)) : Fin d → ℝ := fun j => p.1 * p.2 j

lemma measurable_scaleVec {d : ℕ} : Measurable (scaleVec (d := d)) :=
  measurable_pi_iff.mpr fun j => measurable_mul_real measurable_fst ((measurable_pi_apply j).comp measurable_snd)

/-! #### 5C.3 Unified Exact-Pareto Family `P_eta` & `Q_eta`, Exact Margins & Common-Minorant Bound -/

/-- Pre-standardized radial mixture `P_η`: with radial probability `1 - η(r)` draw `W ~ ν₀`,
with probability `η(r)` draw `W ~ ν₁`, and output `r • W`. -/
noncomputable def P_eta {d : ℕ} (hd : 2 ≤ d) (η : ℝ → ℝ) (hη_m : Measurable η)
    (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1) : SubProbMeasure (Fin d → ℝ) :=
  let μ0 := ((pareto1.withDensity (fun r => 1 - η r) (measurable_sub_real measurable_const hη_m)
    (fun r => sub_nonneg.mpr (hη1 r)) (fun r => by linarith [hη0 r])).prod (nu0 d)).map scaleVec measurable_scaleVec
  let μ1 := ((pareto1.withDensity η hη_m hη0 hη1).prod (nu1 hd)).map scaleVec measurable_scaleVec
  μ0.add μ1 (by
    change ((pareto1.withDensity (fun r => 1 - η r) _ _ _).prod (nu0 d)).prob Set.univ +
      ((pareto1.withDensity η hη_m hη0 hη1).prod (nu1 hd)).prob Set.univ ≤ 1
    rw [SubProbMeasure.prod_univ, SubProbMeasure.prod_univ, nu0_univ, nu1_univ, mul_one, mul_one]
    exact pareto1.withDensity_add_prob_univ_le _ _ _ _ _ _ fun r => by linarith)

/-- Standardized radial mixture `Q_η = Ψ_* P_η`, possessing EXACT standard `Pareto(1)` univariate margins! -/
noncomputable def Q_eta {d : ℕ} (hd : 2 ≤ d) (η : ℝ → ℝ) (hη_m : Measurable η)
    (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1) : SubProbMeasure (Fin d → ℝ) :=
  (P_eta hd η hη_m hη0 hη1).map Psi measurable_Psi

lemma P_eta_marginal_rho0 {d : ℕ} (hd : 2 ≤ d) (η : ℝ → ℝ) (hη_m : Measurable η)
    (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1) (j : Fin d) :
    SubProbEq ((P_eta hd η hη_m hη0 hη1).map (fun v => v j) (measurable_pi_apply j)) rho0 := by
  let w0 : ℝ → ℝ := fun r => 1 - η r
  have hw0_m : Measurable w0 := measurable_sub_real measurable_const hη_m
  have hw0_0 : ∀ r, 0 ≤ w0 r := fun r => sub_nonneg.mpr (hη1 r)
  have hw0_1 : ∀ r, w0 r ≤ 1 := fun r => by simp only [w0]; linarith [hη0 r]
  let ρw0 := pareto1.withDensity w0 hw0_m hw0_0 hw0_1
  let ρw1 := pareto1.withDensity η hη_m hη0 hη1
  have hsum_w : ρw0.prob Set.univ + ρw1.prob Set.univ ≤ 1 :=
    pareto1.withDensity_add_prob_univ_le hw0_m hη_m hw0_0 hw0_1 hη0 hη1 fun r => by simp [w0]
  have hρ_sum : SubProbEq (ρw0.add ρw1 hsum_w) pareto1 := by
    refine (pareto1.withDensity_add hw0_m hη_m hw0_0 hw0_1 hη0 hη1 (fun r => by simp [w0]) hsum_w).trans ?_
    exact (pareto1.withDensity_congr _ measurable_const _ _ (fun _ => zero_le_one) (fun _ => le_rfl)
      (fun r => by simp [w0])).trans pareto1.withDensity_one
  have hmul_m : Measurable (fun p : ℝ × ℝ => p.1 * p.2) := measurable_mul_real measurable_fst measurable_snd
  have hcomp0 : SubProbEq (((ρw0.prod (nu0 d)).map scaleVec measurable_scaleVec).map
        (fun v => v j) (measurable_pi_apply j))
      ((ρw0.prod logNormal1).map (fun p : ℝ × ℝ => p.1 * p.2) hmul_m) := by
    refine (SubProbMeasure.map_comp _ _ _).trans ?_
    have hfun : ∀ p : ℝ × (Fin d → ℝ), ((fun v : Fin d → ℝ => v j) ∘ scaleVec) p =
        ((fun q : ℝ × ℝ => q.1 * q.2) ∘ Prod.map id (fun w : Fin d → ℝ => w j)) p := fun p => rfl
    refine (SubProbMeasure.map_congr _ _ (hmul_m.comp (measurable_id.prodMap (measurable_pi_apply j))) hfun).trans ?_
    refine (SubProbMeasure.map_comp _ (measurable_id.prodMap (measurable_pi_apply j)) hmul_m).symm.trans ?_
    have hpm := (SubProbMeasure.prod_map ρw0 (nu0 d) measurable_id (measurable_pi_apply j)).symm
    have hc := SubProbMeasure.prod_congr (μ₁ := ρw0.map id measurable_id) (μ₂ := ρw0) (fun _ _ => rfl) (nu0_marginal d j)
    exact (hpm.trans hc).map hmul_m
  have hcomp1 : SubProbEq (((ρw1.prod (nu1 hd)).map scaleVec measurable_scaleVec).map
        (fun v => v j) (measurable_pi_apply j))
      ((ρw1.prod logNormal1).map (fun p : ℝ × ℝ => p.1 * p.2) hmul_m) := by
    refine (SubProbMeasure.map_comp _ _ _).trans ?_
    have hfun : ∀ p : ℝ × (Fin d → ℝ), ((fun v : Fin d → ℝ => v j) ∘ scaleVec) p =
        ((fun q : ℝ × ℝ => q.1 * q.2) ∘ Prod.map id (fun w : Fin d → ℝ => w j)) p := fun p => rfl
    refine (SubProbMeasure.map_congr _ _ (hmul_m.comp (measurable_id.prodMap (measurable_pi_apply j))) hfun).trans ?_
    refine (SubProbMeasure.map_comp _ (measurable_id.prodMap (measurable_pi_apply j)) hmul_m).symm.trans ?_
    have hpm := (SubProbMeasure.prod_map ρw1 (nu1 hd) measurable_id (measurable_pi_apply j)).symm
    have hc := SubProbMeasure.prod_congr (μ₁ := ρw1.map id measurable_id) (μ₂ := ρw1) (fun _ _ => rfl) (nu1_marginal hd j)
    exact (hpm.trans hc).map hmul_m
  have hsum_prod : (ρw0.prod logNormal1).prob Set.univ + (ρw1.prod logNormal1).prob Set.univ ≤ 1 := by
    rw [SubProbMeasure.prod_univ, SubProbMeasure.prod_univ, logNormal1_univ, mul_one, mul_one]; exact hsum_w
  have hsum_m : ((ρw0.prod (nu0 d)).map scaleVec measurable_scaleVec).prob Set.univ +
      ((ρw1.prod (nu1 hd)).map scaleVec measurable_scaleVec).prob Set.univ ≤ 1 := by
    change ((ρw0.prod (nu0 d)).prob Set.univ) + ((ρw1.prod (nu1 hd)).prob Set.univ) ≤ 1
    rw [SubProbMeasure.prod_univ, SubProbMeasure.prod_univ, nu0_univ, nu1_univ, mul_one, mul_one]
    exact hsum_w
  have hs1 : SubProbEq ((P_eta hd η hη_m hη0 hη1).map (fun v => v j) (measurable_pi_apply j))
      ((((ρw0.prod (nu0 d)).map scaleVec measurable_scaleVec).map (fun v => v j) (measurable_pi_apply j)).add
       (((ρw1.prod (nu1 hd)).map scaleVec measurable_scaleVec).map (fun v => v j) (measurable_pi_apply j))
       hsum_m) :=
    SubProbMeasure.map_add ((ρw0.prod (nu0 d)).map scaleVec measurable_scaleVec)
      ((ρw1.prod (nu1 hd)).map scaleVec measurable_scaleVec) hsum_m (measurable_pi_apply j)
  have hsum_m' : (((ρw0.prod (nu0 d)).map scaleVec measurable_scaleVec).map (fun v => v j) (measurable_pi_apply j)).prob Set.univ +
      (((ρw1.prod (nu1 hd)).map scaleVec measurable_scaleVec).map (fun v => v j) (measurable_pi_apply j)).prob Set.univ ≤ 1 :=
    hsum_m
  have hsum_prod' : ((ρw0.prod logNormal1).map (fun p : ℝ × ℝ => p.1 * p.2) hmul_m).prob Set.univ +
      ((ρw1.prod logNormal1).map (fun p : ℝ × ℝ => p.1 * p.2) hmul_m).prob Set.univ ≤ 1 :=
    hsum_prod
  have hs2 : SubProbEq
      ((((ρw0.prod (nu0 d)).map scaleVec measurable_scaleVec).map (fun v => v j) (measurable_pi_apply j)).add
       (((ρw1.prod (nu1 hd)).map scaleVec measurable_scaleVec).map (fun v => v j) (measurable_pi_apply j)) hsum_m)
      (((ρw0.prod logNormal1).map (fun p : ℝ × ℝ => p.1 * p.2) hmul_m).add
       ((ρw1.prod logNormal1).map (fun p : ℝ × ℝ => p.1 * p.2) hmul_m) hsum_prod) :=
    SubProbEq.add (h1 := hsum_m') (h2 := hsum_prod') hcomp0 hcomp1
  have hs3 : SubProbEq
      (((ρw0.prod logNormal1).map (fun p : ℝ × ℝ => p.1 * p.2) hmul_m).add
       ((ρw1.prod logNormal1).map (fun p : ℝ × ℝ => p.1 * p.2) hmul_m) hsum_prod)
      (((ρw0.prod logNormal1).add (ρw1.prod logNormal1) hsum_prod).map (fun p : ℝ × ℝ => p.1 * p.2) hmul_m) :=
    (SubProbMeasure.map_add (ρw0.prod logNormal1) (ρw1.prod logNormal1) hsum_prod hmul_m).symm
  have hs4 : SubProbEq
      (((ρw0.prod logNormal1).add (ρw1.prod logNormal1) hsum_prod).map (fun p : ℝ × ℝ => p.1 * p.2) hmul_m)
      rho0 :=
    ((SubProbMeasure.add_prod ρw0 ρw1 logNormal1 hsum_w hsum_prod).symm.trans
      (SubProbMeasure.prod_congr hρ_sum (fun _ _ => rfl))).map hmul_m
  exact hs1.trans (hs2.trans (hs3.trans hs4))

lemma Q_eta_marginal_pareto1 {d : ℕ} (hd : 2 ≤ d) (η : ℝ → ℝ) (hη_m : Measurable η)
    (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1) (j : Fin d) :
    SubProbEq ((Q_eta hd η hη_m hη0 hη1).map (fun v => v j) (measurable_pi_apply j)) pareto1 := by
  have hpsi_m : Measurable psi := measurable_of_continuous_real psi_continuous
  refine (SubProbMeasure.map_comp _ _ _).trans ?_
  have hfun : ∀ v : Fin d → ℝ, ((fun u : Fin d → ℝ => u j) ∘ Psi) v = (psi ∘ fun v => v j) v := fun _ => rfl
  refine (SubProbMeasure.map_congr _ _ (hpsi_m.comp (measurable_pi_apply j)) hfun).trans ?_
  refine (SubProbMeasure.map_comp _ (measurable_pi_apply j) hpsi_m).symm.trans ?_
  exact ((P_eta_marginal_rho0 hd η hη_m hη0 hη1 j).map hpsi_m).trans rho0_map_psi_eq_pareto1

lemma Q_eta_univ {d : ℕ} (hd : 2 ≤ d) (η : ℝ → ℝ) (hη_m : Measurable η)
    (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1) :
    (Q_eta hd η hη_m hη0 hη1).prob Set.univ = 1 := by
  have h := Q_eta_marginal_pareto1 hd η hη_m hη0 hη1 ⟨0, by omega⟩ Set.univ MeasurableSet.univ
  simpa [SubProbMeasure.map, pareto1_univ] using h

lemma Q_eta_hasContinuousMargins {d : ℕ} (hd : 2 ≤ d) (η : ℝ → ℝ) (hη_m : Measurable η)
    (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1) :
    HasContinuousMargins (Q_eta hd η hη_m hη0 hη1) := by
  refine ⟨Q_eta_univ hd η hη_m hη0 hη1, fun j => ?_⟩
  have heq : marginalCDF (Q_eta hd η hη_m hη0 hη1) j = paretoCDF := by
    ext t
    have h := Q_eta_marginal_pareto1 hd η hη_m hη0 hη1 j (Set.Iic t) (measurableSet_Iic_real t)
    rw [pareto1_Iic] at h
    exact h
  rw [heq]; exact paretoCDF_continuous

/-- Under `Q_eta`, the marginally standardized vector `U = standardizedVec (Q_eta ...) X`
equals `X` a.s., so `Q_eta.map (standardizedVec Q_eta)` equals `Q_eta` identically! -/
lemma Q_eta_standardized_eq {d : ℕ} (hd : 2 ≤ d) (η : ℝ → ℝ) (hη_m : Measurable η)
    (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1) :
    SubProbEq ((Q_eta hd η hη_m hη0 hη1).map (standardizedVec (Q_eta hd η hη_m hη0 hη1))
      (measurable_standardizedVec (Q_eta_hasContinuousMargins hd η hη_m hη0 hη1)))
      (Q_eta hd η hη_m hη0 hη1) := by
  let Q := Q_eta hd η hη_m hη0 hη1
  let G : Set (Fin d → ℝ) := {v | ∀ j : Fin d, 1 < v j}
  have hG_m : MeasurableSet G := by
    have : G = ⋂ j : Fin d, (fun v : Fin d → ℝ => v j) ⁻¹' Set.Ioi 1 := by ext v; simp [G]
    rw [this]; exact MeasurableSet.iInter fun j => (measurable_pi_apply j) (measurableSet_Ioi_real 1)
  have hGc0 : Q.prob Gᶜ = 0 := by
    have hcompl : Gᶜ = ⋃ j ∈ (Finset.univ : Finset (Fin d)), {v : Fin d → ℝ | v j ≤ 1} := by
      ext v; simp [G]
    rw [hcompl]
    have hle := Q.prob_finset_biUnion_le Finset.univ (f := fun j => {v : Fin d → ℝ | v j ≤ 1})
      (fun j _ => by
        change MeasurableSet ((fun v : Fin d → ℝ => v j) ⁻¹' Set.Iic 1)
        exact (measurable_pi_apply j) (measurableSet_Iic_real 1))
    have hsum0 : ∑ j : Fin d, Q.prob {v : Fin d → ℝ | v j ≤ 1} = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have h := Q_eta_marginal_pareto1 hd η hη_m hη0 hη1 j (Set.Iic 1) (measurableSet_Iic_real 1)
        rw [pareto1_Iic] at h; simpa [paretoCDF] using h
    exact le_antisymm (by linarith) (Q.prob_nonneg _)
  have hstd_id : ∀ v ∈ G, standardizedVec Q v = v := fun v hv => by
    ext j
    unfold standardizedVec
    have hmarg : marginalCDF Q j (v j) = paretoCDF (v j) := by
      have h := Q_eta_marginal_pareto1 hd η hη_m hη0 hη1 j (Set.Iic (v j)) (measurableSet_Iic_real _)
      rwa [pareto1_Iic] at h
    have hv1 : 1 < v j := hv j
    have hv0 : 0 < v j := lt_trans zero_lt_one hv1
    rw [hmarg, paretoCDF, if_neg (not_le.mpr hv1)]
    field_simp [hv0.ne']; ring
  intro A hA
  change Q.prob (standardizedVec Q ⁻¹' A) = Q.prob A
  have hA1 := (measurable_standardizedVec (Q_eta_hasContinuousMargins hd η hη_m hη0 hη1)) hA
  have hdrop : ∀ S : Set (Fin d → ℝ), MeasurableSet S → Q.prob S = Q.prob (S ∩ G) := fun S hS => by
    have hsplit : S = (S ∩ G) ∪ (S ∩ Gᶜ) := by
      ext v; by_cases hv : v ∈ G <;> simp
    have hdisj : Disjoint (S ∩ G) (S ∩ Gᶜ) := by
      rw [Set.disjoint_left]; rintro v ⟨_, h1⟩ ⟨_, h2⟩; exact h2 h1
    have h0 : Q.prob (S ∩ Gᶜ) = 0 :=
      le_antisymm (le_trans (Q.prob_mono (hS.inter hG_m.compl) hG_m.compl Set.inter_subset_right) hGc0.le)
        (Q.prob_nonneg _)
    calc Q.prob S = Q.prob ((S ∩ G) ∪ (S ∩ Gᶜ)) := congrArg Q.prob hsplit
      _ = Q.prob (S ∩ G) + Q.prob (S ∩ Gᶜ) := Q.prob_union (hS.inter hG_m) (hS.inter hG_m.compl) hdisj
      _ = Q.prob (S ∩ G) := by linarith
  rw [hdrop _ hA1, hdrop A hA]
  congr 1; ext v; simp only [Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨h1, h2⟩; rw [hstd_id v h2] at h1; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by rwa [hstd_id v h2], h2⟩

/-- **Common-Minorant Bound for `Q_eta`:** if `η₁` and `η₂` agree on `(-∞, R)` (`1 ≤ R`), then for
every `n` and every measurable `[0, 1]`-valued test `φ`,
`|E_{(Q_eta η₁)^n}[φ] - E_{(Q_eta η₂)^n}[φ]| ≤ n / R`! -/
theorem Q_eta_iid_minorant_bound {d : ℕ} (hd : 2 ≤ d)
    {η₁ η₂ : ℝ → ℝ} (hη₁_m : Measurable η₁) (hη₁_0 : ∀ r, 0 ≤ η₁ r) (hη₁_1 : ∀ r, η₁ r ≤ 1)
    (hη₂_m : Measurable η₂) (hη₂_0 : ∀ r, 0 ≤ η₂ r) (hη₂_1 : ∀ r, η₂ r ≤ 1)
    {R : ℝ} (hR : 1 ≤ R) (hagree : ∀ r < R, η₁ r = η₂ r)
    (n : ℕ) {φ : (Fin n → Fin d → ℝ) → ℝ} (hφ : Measurable φ) :
    |(SubProbMeasure.iidSubProb (Q_eta hd η₁ hη₁_m hη₁_0 hη₁_1) n).expect φ -
     (SubProbMeasure.iidSubProb (Q_eta hd η₂ hη₂_m hη₂_0 hη₂_1) n).expect φ| ≤ (n : ℝ) / R := by
  classical
  -- Decompose any Q_eta η into low-R piece (r < R) + high-R piece (R ≤ r)!
  let Ilow : Set ℝ := Set.Iio R
  let Ihi : Set ℝ := Set.Ici R
  have hIlow_m : MeasurableSet Ilow := measurableSet_Iio_real R
  have hIhi_m : MeasurableSet Ihi := measurableSet_Ici_real R
  let mkPart : (η : ℝ → ℝ) → Measurable η → (∀ r, 0 ≤ η r) → (∀ r, η r ≤ 1) →
      (S : Set ℝ) → MeasurableSet S → SubProbMeasure (Fin d → ℝ) :=
    fun η hη_m hη0 hη1 S hS =>
      let w0 : ℝ → ℝ := fun r => if r ∈ S then 1 - η r else 0
      let w1 : ℝ → ℝ := fun r => if r ∈ S then η r else 0
      have hw0_m : Measurable w0 := measurable_ite_real hS (measurable_sub_real measurable_const hη_m) measurable_const
      have hw1_m : Measurable w1 := measurable_ite_real hS hη_m measurable_const
      have hw0_0 : ∀ r, 0 ≤ w0 r := fun r => by simp only [w0]; split_ifs <;> [exact sub_nonneg.mpr (hη1 r); exact le_rfl]
      have hw0_1 : ∀ r, w0 r ≤ 1 := fun r => by simp only [w0]; split_ifs <;> [linarith [hη0 r]; exact zero_le_one]
      have hw1_0 : ∀ r, 0 ≤ w1 r := fun r => by simp only [w1]; split_ifs <;> [exact hη0 r; exact le_rfl]
      have hw1_1 : ∀ r, w1 r ≤ 1 := fun r => by simp only [w1]; split_ifs <;> [exact hη1 r; exact zero_le_one]
      let m0 := ((pareto1.withDensity w0 hw0_m hw0_0 hw0_1).prod (nu0 d)).map scaleVec measurable_scaleVec
      let m1 := ((pareto1.withDensity w1 hw1_m hw1_0 hw1_1).prod (nu1 hd)).map scaleVec measurable_scaleVec
      (m0.add m1 (by
        change ((pareto1.withDensity w0 hw0_m hw0_0 hw0_1).prod (nu0 d)).prob Set.univ +
          ((pareto1.withDensity w1 hw1_m hw1_0 hw1_1).prod (nu1 hd)).prob Set.univ ≤ 1
        rw [SubProbMeasure.prod_univ, SubProbMeasure.prod_univ, nu0_univ, nu1_univ, mul_one, mul_one]
        exact pareto1.withDensity_add_prob_univ_le hw0_m hw1_m hw0_0 hw0_1 hw1_0 hw1_1
          fun r => by simp only [w0, w1]; split_ifs <;> norm_num)).map Psi measurable_Psi
  have hmk_univ : ∀ (η : ℝ → ℝ) (hη_m : Measurable η) (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1)
      (S : Set ℝ) (hS : MeasurableSet S),
      (mkPart η hη_m hη0 hη1 S hS).prob Set.univ = pareto1.prob S := by
    intro η hη_m hη0 hη1 S hS
    change ((pareto1.withDensity _ _ _ _).prod (nu0 d)).prob Set.univ +
      ((pareto1.withDensity _ _ _ _).prod (nu1 hd)).prob Set.univ = pareto1.prob S
    rw [SubProbMeasure.prod_univ, SubProbMeasure.prod_univ, nu0_univ, nu1_univ, mul_one, mul_one,
      pareto1.withDensity_prob_univ, pareto1.withDensity_prob_univ]
    rw [← pareto1.expect_add_fun
      (measurable_ite_real hS (measurable_sub_real measurable_const hη_m) measurable_const)
      (measurable_ite_real hS hη_m measurable_const)
      (fun r => by split_ifs <;> [exact sub_nonneg.mpr (hη1 r); exact le_rfl])
      (fun r => by split_ifs <;> [exact hη0 r; exact le_rfl])
      (fun r => by split_ifs <;> norm_num)]
    have h1 : (fun r => (if r ∈ S then 1 - η r else 0) + (if r ∈ S then η r else 0)) =
        fun r => if r ∈ S then (1 : ℝ) else 0 := by ext r; split_ifs <;> ring
    rw [h1, pareto1.expect_indicator]
  have hdecomp : ∀ (η : ℝ → ℝ) (hη_m : Measurable η) (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1)
      (hs : (mkPart η hη_m hη0 hη1 Ilow hIlow_m).prob Set.univ +
            (mkPart η hη_m hη0 hη1 Ihi hIhi_m).prob Set.univ ≤ 1),
      SubProbEq (Q_eta hd η hη_m hη0 hη1)
        ((mkPart η hη_m hη0 hη1 Ilow hIlow_m).add (mkPart η hη_m hη0 hη1 Ihi hIhi_m) hs) := by
    intro η hη_m hη0 hη1 hs A hA
    -- Expand both sides on the preimage B = scaleVec⁻¹ (Psi⁻¹ A)!
    let B : Set (ℝ × (Fin d → ℝ)) := scaleVec ⁻¹' (Psi ⁻¹' A)
    have hB_m : MeasurableSet B := measurable_scaleVec (measurable_Psi hA)
    have hsplit_w : ∀ (w : ℝ → ℝ) (hw : Measurable w) (hw0 : ∀ r, 0 ≤ w r) (hw1 : ∀ r, w r ≤ 1)
        (ν : SubProbMeasure (Fin d → ℝ)) (hν : ν.prob Set.univ = 1),
        ((pareto1.withDensity w hw hw0 hw1).prod ν).prob B =
        ((pareto1.withDensity (fun r => if r ∈ Ilow then w r else 0)
            (measurable_ite_real hIlow_m hw measurable_const)
            (fun r => by dsimp only; split_ifs <;> [exact hw0 r; exact le_rfl])
            (fun r => by dsimp only; split_ifs <;> [exact hw1 r; exact zero_le_one])).prod ν).prob B +
        ((pareto1.withDensity (fun r => if r ∈ Ihi then w r else 0)
            (measurable_ite_real hIhi_m hw measurable_const)
            (fun r => by dsimp only; split_ifs <;> [exact hw0 r; exact le_rfl])
            (fun r => by dsimp only; split_ifs <;> [exact hw1 r; exact zero_le_one])).prod ν).prob B := by
      intro w hw hw0 hw1 ν hν
      let wl := fun r => if r ∈ Ilow then w r else 0
      let wh := fun r => if r ∈ Ihi then w r else 0
      have hwl_m : Measurable wl := measurable_ite_real hIlow_m hw measurable_const
      have hwh_m : Measurable wh := measurable_ite_real hIhi_m hw measurable_const
      have hwl_0 : ∀ r, 0 ≤ wl r := fun r => by simp only [wl]; split_ifs <;> [exact hw0 r; exact le_rfl]
      have hwl_1 : ∀ r, wl r ≤ 1 := fun r => by simp only [wl]; split_ifs <;> [exact hw1 r; exact zero_le_one]
      have hwh_0 : ∀ r, 0 ≤ wh r := fun r => by simp only [wh]; split_ifs <;> [exact hw0 r; exact le_rfl]
      have hwh_1 : ∀ r, wh r ≤ 1 := fun r => by simp only [wh]; split_ifs <;> [exact hw1 r; exact zero_le_one]
      have hsum_eq : ∀ r : ℝ, wl r + wh r = w r := fun r => by
        simp only [wl, wh, Ilow, Ihi, Set.mem_Iio, Set.mem_Ici]
        rcases lt_or_ge r R with h | h <;> simp [h, not_lt.mpr, not_le.mpr]
      have hprob_le : (pareto1.withDensity wl hwl_m hwl_0 hwl_1).prob Set.univ +
          (pareto1.withDensity wh hwh_m hwh_0 hwh_1).prob Set.univ ≤ 1 :=
        pareto1.withDensity_add_prob_univ_le hwl_m hwh_m hwl_0 hwl_1 hwh_0 hwh_1
          fun r => by rw [hsum_eq r]; exact hw1 r
      have hprob_prod : ((pareto1.withDensity wl hwl_m hwl_0 hwl_1).prod ν).prob Set.univ +
          ((pareto1.withDensity wh hwh_m hwh_0 hwh_1).prod ν).prob Set.univ ≤ 1 := by
        rw [SubProbMeasure.prod_univ, SubProbMeasure.prod_univ, hν, mul_one, mul_one]; exact hprob_le
      have hwd : SubProbEq ((pareto1.withDensity wl hwl_m hwl_0 hwl_1).add (pareto1.withDensity wh hwh_m hwh_0 hwh_1) hprob_le)
          (pareto1.withDensity w hw hw0 hw1) :=
        (pareto1.withDensity_add hwl_m hwh_m hwl_0 hwl_1 hwh_0 hwh_1 (fun r => by rw [hsum_eq r]; exact hw1 r) hprob_le).trans
          (pareto1.withDensity_congr _ hw _ _ hw0 hw1 hsum_eq)
      have hp := ((SubProbMeasure.prod_congr hwd.symm (fun _ _ => rfl)).trans
        (SubProbMeasure.add_prod _ _ ν hprob_le hprob_prod)) B hB_m
      exact hp
    have h0 := hsplit_w (fun r => 1 - η r) (measurable_sub_real measurable_const hη_m)
      (fun r => sub_nonneg.mpr (hη1 r)) (fun r => by linarith [hη0 r]) (nu0 d) (nu0_univ d)
    have h1 := hsplit_w η hη_m hη0 hη1 (nu1 hd) (nu1_univ hd)
    change ((pareto1.withDensity (fun r => 1 - η r) _ _ _).prod (nu0 d)).prob B +
      ((pareto1.withDensity η _ _ _).prod (nu1 hd)).prob B =
      (((pareto1.withDensity _ _ _ _).prod (nu0 d)).prob B + ((pareto1.withDensity _ _ _ _).prod (nu1 hd)).prob B) +
      (((pareto1.withDensity _ _ _ _).prod (nu0 d)).prob B + ((pareto1.withDensity _ _ _ _).prod (nu1 hd)).prob B)
    linarith
  -- Common minorant τ = mkPart η₁ Ilow equals mkPart η₂ Ilow!
  let τ := mkPart η₁ hη₁_m hη₁_0 hη₁_1 Ilow hIlow_m
  let σ₁ := mkPart η₁ hη₁_m hη₁_0 hη₁_1 Ihi hIhi_m
  let σ₂ := mkPart η₂ hη₂_m hη₂_0 hη₂_1 Ihi hIhi_m
  have hτ_eq : SubProbEq τ (mkPart η₂ hη₂_m hη₂_0 hη₂_1 Ilow hIlow_m) := by
    intro A hA
    let B : Set (ℝ × (Fin d → ℝ)) := scaleVec ⁻¹' (Psi ⁻¹' A)
    have hB_m : MeasurableSet B := measurable_scaleVec (measurable_Psi hA)
    have hc0 : SubProbEq
        (pareto1.withDensity (fun r => if r ∈ Ilow then 1 - η₁ r else 0)
          (measurable_ite_real hIlow_m (measurable_sub_real measurable_const hη₁_m) measurable_const)
          (fun r => by dsimp only; split_ifs <;> [exact sub_nonneg.mpr (hη₁_1 r); exact le_rfl])
          (fun r => by dsimp only; split_ifs <;> [linarith [hη₁_0 r]; exact zero_le_one]))
        (pareto1.withDensity (fun r => if r ∈ Ilow then 1 - η₂ r else 0)
          (measurable_ite_real hIlow_m (measurable_sub_real measurable_const hη₂_m) measurable_const)
          (fun r => by dsimp only; split_ifs <;> [exact sub_nonneg.mpr (hη₂_1 r); exact le_rfl])
          (fun r => by dsimp only; split_ifs <;> [linarith [hη₂_0 r]; exact zero_le_one])) :=
      pareto1.withDensity_congr _ _ _ _ _ _ fun r => by
        by_cases hr : r ∈ Ilow
        · simp only [hr, ↓reduceIte, hagree r hr]
        · simp [hr]
    have hc1 : SubProbEq
        (pareto1.withDensity (fun r => if r ∈ Ilow then η₁ r else 0)
          (measurable_ite_real hIlow_m hη₁_m measurable_const)
          (fun r => by dsimp only; split_ifs <;> [exact hη₁_0 r; exact le_rfl])
          (fun r => by dsimp only; split_ifs <;> [exact hη₁_1 r; exact zero_le_one]))
        (pareto1.withDensity (fun r => if r ∈ Ilow then η₂ r else 0)
          (measurable_ite_real hIlow_m hη₂_m measurable_const)
          (fun r => by dsimp only; split_ifs <;> [exact hη₂_0 r; exact le_rfl])
          (fun r => by dsimp only; split_ifs <;> [exact hη₂_1 r; exact zero_le_one])) :=
      pareto1.withDensity_congr _ _ _ _ _ _ fun r => by
        by_cases hr : r ∈ Ilow
        · simp only [hr, ↓reduceIte, hagree r hr]
        · simp [hr]
    have hp0 := SubProbMeasure.prod_congr hc0 (fun _ _ => rfl : SubProbEq (nu0 d) (nu0 d)) B hB_m
    have hp1 := SubProbMeasure.prod_congr hc1 (fun _ _ => rfl : SubProbEq (nu1 hd) (nu1 hd)) B hB_m
    change ((pareto1.withDensity _ _ _ _).prod (nu0 d)).prob B + ((pareto1.withDensity _ _ _ _).prod (nu1 hd)).prob B =
      ((pareto1.withDensity _ _ _ _).prod (nu0 d)).prob B + ((pareto1.withDensity _ _ _ _).prod (nu1 hd)).prob B
    linarith
  have hs_part : pareto1.prob Ilow + pareto1.prob Ihi = 1 := by
    have hu : Ilow ∪ Ihi = Set.univ := by ext r; simp only [Ilow, Ihi, Set.mem_union, Set.mem_Iio, Set.mem_Ici, Set.mem_univ, iff_true]; exact lt_or_ge r R
    have hd' : Disjoint Ilow Ihi := by rw [Set.disjoint_left]; intro r h1 h2; exact not_le.mpr (Set.mem_Iio.mp h1) (Set.mem_Ici.mp h2)
    rw [← pareto1.prob_union hIlow_m hIhi_m hd', hu, pareto1_univ]
  have hs1 : τ.prob Set.univ + σ₁.prob Set.univ ≤ 1 := by
    rw [hmk_univ η₁ hη₁_m hη₁_0 hη₁_1 Ilow hIlow_m, hmk_univ η₁ hη₁_m hη₁_0 hη₁_1 Ihi hIhi_m, hs_part]
  have hs2 : τ.prob Set.univ + σ₂.prob Set.univ ≤ 1 := by
    rw [hmk_univ η₁ hη₁_m hη₁_0 hη₁_1 Ilow hIlow_m, hmk_univ η₂ hη₂_m hη₂_0 hη₂_1 Ihi hIhi_m, hs_part]
  have hs2' : (mkPart η₂ hη₂_m hη₂_0 hη₂_1 Ilow hIlow_m).prob Set.univ + σ₂.prob Set.univ ≤ 1 := by
    rw [hmk_univ η₂ hη₂_m hη₂_0 hη₂_1 Ilow hIlow_m, hmk_univ η₂ hη₂_m hη₂_0 hη₂_1 Ihi hIhi_m, hs_part]
  have hQ1 : SubProbEq (Q_eta hd η₁ hη₁_m hη₁_0 hη₁_1) (τ.add σ₁ hs1) := hdecomp η₁ hη₁_m hη₁_0 hη₁_1 hs1
  have hQ2 : SubProbEq (Q_eta hd η₂ hη₂_m hη₂_0 hη₂_1) (τ.add σ₂ hs2) :=
    (hdecomp η₂ hη₂_m hη₂_0 hη₂_1 hs2').trans (SubProbEq.add hτ_eq.symm (fun _ _ => rfl))
  have hm1 : σ₁.prob Set.univ ≤ 1 / R := by
    rw [hmk_univ η₁ hη₁_m hη₁_0 hη₁_1 Ihi hIhi_m, pareto1_Ici_of_ge_one hR]
  have hm2 : σ₂.prob Set.univ ≤ 1 / R := by
    rw [hmk_univ η₂ hη₂_m hη₂_0 hη₂_1 Ihi hIhi_m, pareto1_Ici_of_ge_one hR]
  have hbd := SubProbMeasure.expect_iidSubProb_minorant_bound
    (Q_eta_univ hd η₁ hη₁_m hη₁_0 hη₁_1) (Q_eta_univ hd η₂ hη₂_m hη₂_0 hη₂_1)
    hs1 hs2 hQ1 hQ2 hm1 hm2 n hφ
  simpa [mul_one_div] using hbd

/-! #### 5C.4 Radial Truncation Bounds, `P_eta → Q_eta` Tail Transfer & Convergent/Oscillating Tail Theorems -/

/-- Low-`r` radial truncation bound: mass from `r < A` in `{∃ j, t * z j < r * w j}` vanishes
uniformly as `t / A → ∞`! -/
lemma low_r_tail_le {d : ℕ} {ν : SubProbMeasure (Fin d → ℝ)}
    (hmarg : ∀ j : Fin d, SubProbEq (ν.map (fun w => w j) (measurable_pi_apply j)) logNormal1)
    {A t R : ℝ} (hA : 0 < A) (ht : 0 < t) (hR : 2 ≤ R)
    {z : Fin d → ℝ} (hz : ∀ j, 0 < z j)
    (hRA : ∀ j : Fin d, R + 1 ≤ rlog ((t / A) * z j) + 1 / 2) :
    t * ((pareto1.withDensity (fun r => by classical exact if r ∈ Set.Iio A then (1 : ℝ) else 0)
      (measurable_ite_real (measurableSet_Iio_real A) measurable_const measurable_const)
      (fun _ => by classical dsimp only; split_ifs <;> norm_num)
      (fun _ => by classical dsimp only; split_ifs <;> norm_num)).prod ν).prob
      {p : ℝ × (Fin d → ℝ) | ∃ j : Fin d, t * z j < p.1 * p.2 j} ≤
    (∑ j : Fin d, 1 / z j) * (normalCDF (-(R - 1)) + (1 - normalCDF (R - 1))) := by
  classical
  let ρA := pareto1.withDensity (fun r => if r ∈ Set.Iio A then (1 : ℝ) else 0)
    (measurable_ite_real (measurableSet_Iio_real A) measurable_const measurable_const)
    (fun _ => by dsimp only; split_ifs <;> norm_num) (fun _ => by dsimp only; split_ifs <;> norm_num)
  have hunion : {p : ℝ × (Fin d → ℝ) | ∃ j : Fin d, t * z j < p.1 * p.2 j} =
      ⋃ j ∈ (Finset.univ : Finset (Fin d)), {p | t * z j < p.1 * p.2 j} := by ext p; simp
  have hle_u := (ρA.prod ν).prob_finset_biUnion_le Finset.univ
    (f := fun j => {p : ℝ × (Fin d → ℝ) | t * z j < p.1 * p.2 j})
    (fun j _ => measurable_real_iff.mp (measurable_mul_real measurable_fst ((measurable_pi_apply j).comp measurable_snd)) _)
  rw [← hunion] at hle_u
  calc t * (ρA.prod ν).prob {p | ∃ j : Fin d, t * z j < p.1 * p.2 j}
      ≤ t * ∑ j : Fin d, (ρA.prod ν).prob {p | t * z j < p.1 * p.2 j} := mul_le_mul_of_nonneg_left hle_u ht.le
    _ = ∑ j : Fin d, t * (ρA.prod ν).prob {p | t * z j < p.1 * p.2 j} := Finset.mul_sum _ _ _
    _ ≤ ∑ j : Fin d, (1 / z j) * (normalCDF (-(R - 1)) + (1 - normalCDF (R - 1))) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hproj : (ρA.prod ν).prob {p | t * z j < p.1 * p.2 j} =
            (ρA.prod logNormal1).prob {q : ℝ × ℝ | t * z j < q.1 * q.2} := by
          have hpm := (SubProbMeasure.prod_map ρA ν measurable_id (measurable_pi_apply j)).symm
          have hc := SubProbMeasure.prod_congr (μ₁ := ρA.map id measurable_id) (μ₂ := ρA) (fun _ _ => rfl) (hmarg j)
          exact (hpm.trans hc) {q : ℝ × ℝ | t * z j < q.1 * q.2}
            (measurable_real_iff.mp (measurable_mul_real measurable_fst measurable_snd) _)
        rw [hproj]
        have hcomm := SubProbMeasure.prod_comm ρA logNormal1 {q : ℝ × ℝ | t * z j < q.2 * q.1}
          (measurable_real_iff.mp (measurable_mul_real measurable_snd measurable_fst) _)
        change t * (ρA.prod logNormal1).prob {q : ℝ × ℝ | t * z j < q.1 * q.2} ≤ _
        rw [show (ρA.prod logNormal1).prob {q : ℝ × ℝ | t * z j < q.1 * q.2} =
            (logNormal1.prod ρA).prob {q : ℝ × ℝ | t * z j < q.2 * q.1} from hcomm]
        change t * logNormal1.expect (fun w => ρA.prob {r : ℝ | t * z j < r * w}) ≤ _
        rw [logNormal1, SubProbMeasure.expect_map]
        have hslice_le : ∀ x : ℝ, ((fun w => ρA.prob {r : ℝ | t * z j < r * w}) ∘ fun x => rexp (x - 1 / 2)) x ≤
            (1 - cutoff1D R x) * min 1 (rexp (x - 1 / 2) / (t * z j)) := by
          intro x
          dsimp only [Function.comp_apply]
          have hw_pos : 0 < rexp (x - 1 / 2) := rexp_pos _
          by_cases hx : |x| ≤ R + 1
          · -- For |x| ≤ R + 1, x ≤ R + 1 ≤ rlog ((t / A) * z j) + 1/2, so r < A ⇒ r * w ≤ t * z j!
            have hx_le : x ≤ rlog ((t / A) * z j) + 1 / 2 := le_trans (le_abs_self x) (le_trans hx (hRA j))
            have hw_le : rexp (x - 1 / 2) ≤ (t / A) * z j := by
              rw [← rexp_rlog (mul_pos (div_pos ht hA) (hz j))]
              exact rexp_strictMono.monotone (by linarith)
            have h0 : ρA.prob {r : ℝ | t * z j < r * rexp (x - 1 / 2)} = 0 := by
              change pareto1.expect (fun r => if r ∈ {r : ℝ | t * z j < r * rexp (x - 1 / 2)} then
                (if r ∈ Set.Iio A then (1 : ℝ) else 0) else 0) = 0
              have hz_fn : (fun r : ℝ => if r ∈ {r : ℝ | t * z j < r * rexp (x - 1 / 2)} then
                  (if r ∈ Set.Iio A then (1 : ℝ) else 0) else 0) = fun _ => 0 := by
                ext r; split_ifs with h1 h2
                · exfalso
                  have hlt : t * z j < r * rexp (x - 1 / 2) := h1
                  have hrA : r < A := h2
                  have hmul : r * rexp (x - 1 / 2) ≤ A * ((t / A) * z j) := by
                    by_cases hr0 : 0 ≤ r
                    · exact mul_le_mul hrA.le hw_le hw_pos.le hA.le
                    · push_neg at hr0
                      exact le_trans (mul_nonpos_of_nonpos_of_nonneg hr0.le hw_pos.le)
                        (mul_nonneg hA.le (mul_nonneg (div_nonneg ht.le hA.le) (hz j).le))
                  have hAeq : A * ((t / A) * z j) = t * z j := by field_simp [hA.ne']
                  linarith
                · rfl
                · rfl
              rw [hz_fn]; simpa using pareto1.expect_const (c := 0) le_rfl zero_le_one
            rw [h0]
            exact mul_nonneg (sub_nonneg.mpr (cutoff1D_le_one R x))
              (le_min zero_le_one (div_nonneg hw_pos.le (mul_pos ht (hz j)).le))
          · push_neg at hx
            rw [cutoff1D_eq_zero hx.le, sub_zero, one_mul]
            -- ρA.prob s ≤ pareto1.prob s = min 1 (rexp (x - 1/2) / (t * z j))!
            have hle_p : ρA.prob {r : ℝ | t * z j < r * rexp (x - 1 / 2)} ≤
                pareto1.prob {r : ℝ | t * z j < r * rexp (x - 1 / 2)} := by
              have hs_m : MeasurableSet {r : ℝ | t * z j < r * rexp (x - 1 / 2)} :=
                measurable_real_iff.mp (measurable_mul_real measurable_id measurable_const) (t * z j)
              have h1 := pareto1.withDensity_le
                (w₁ := fun r => if r ∈ Set.Iio A then (1 : ℝ) else 0) (w₂ := fun _ => (1 : ℝ))
                (measurable_ite_real (measurableSet_Iio_real A) measurable_const measurable_const)
                measurable_const
                (fun _ => by dsimp only; split_ifs <;> norm_num)
                (fun _ => by dsimp only; split_ifs <;> norm_num)
                (fun _ => zero_le_one) (fun _ => le_rfl)
                (fun _ => by dsimp only; split_ifs <;> norm_num) hs_m
              rw [pareto1.withDensity_one _ hs_m] at h1
              exact h1
            refine le_trans hle_p ?_
            have hset : {r : ℝ | t * z j < r * rexp (x - 1 / 2)} = Set.Ioi (t * z j / rexp (x - 1 / 2)) := by
              ext r; simp only [Set.mem_setOf_eq, Set.mem_Ioi, div_lt_iff₀ hw_pos]
            rw [hset, pareto1_Ioi]
            rcases le_total 1 (t * z j / rexp (x - 1 / 2)) with hle | hge
            · rw [max_eq_right hle]
              have hinv : rexp (x - 1 / 2) / (t * z j) ≤ 1 := by
                rw [div_le_one (mul_pos ht (hz j))]; exact (one_le_div hw_pos).mp hle
              rw [min_eq_right hinv]; field_simp [ht.ne', (hz j).ne', hw_pos.ne']; exact le_rfl
            · rw [max_eq_left hge, div_one]
              have hinv : 1 ≤ rexp (x - 1 / 2) / (t * z j) := by
                rw [one_le_div (mul_pos ht (hz j))]; exact (div_le_one hw_pos).mp hge
              rw [min_eq_left hinv]
        have hmeas_lhs : Measurable ((fun w => ρA.prob {r : ℝ | t * z j < r * w}) ∘ fun x => rexp (x - 1 / 2)) :=
          (SubProbMeasure.measurable_prod_slice ρA
            (measurable_real_iff.mp (measurable_mul_real measurable_snd measurable_fst) (t * z j))).comp
            (measurable_of_continuous_real (rexp_continuous.comp (continuous_id.sub continuous_const)))
        have hmeas_rhs : Measurable (fun x => (1 - cutoff1D R x) * min 1 (rexp (x - 1 / 2) / (t * z j))) :=
          measurable_of_continuous_real ((continuous_const.sub (cutoff1D_continuous R)).mul
            (continuous_const.min ((rexp_continuous.comp (continuous_id.sub continuous_const)).div_const (t * z j))))
        exact le_trans (mul_le_mul_of_nonneg_left (stdNormal.expect_mono hmeas_lhs hmeas_rhs hslice_le) ht.le)
          (stdNormal_tilted_tail_le hR (hz j) ht)
    _ = (∑ j : Fin d, 1 / z j) * (normalCDF (-(R - 1)) + (1 - normalCDF (R - 1))) := (Finset.sum_mul _ _ _).symm

/-- High-`r` radial truncation bound: mass from `r ≥ B` (`1 ≤ B`) is at most `t / B`! -/
lemma high_r_tail_le {d : ℕ} (ν : SubProbMeasure (Fin d → ℝ))
    {B t : ℝ} (hB : 1 ≤ B) (ht : 0 < t) {A : Set (ℝ × (Fin d → ℝ))} (hA : MeasurableSet A) :
    t * ((pareto1.withDensity (fun r => by classical exact if r ∈ Set.Ici B then (1 : ℝ) else 0)
      (measurable_ite_real (measurableSet_Ici_real B) measurable_const measurable_const)
      (fun _ => by classical dsimp only; split_ifs <;> norm_num)
      (fun _ => by classical dsimp only; split_ifs <;> norm_num)).prod ν).prob A ≤ t / B := by
  classical
  let ρB := pareto1.withDensity (fun r => if r ∈ Set.Ici B then (1 : ℝ) else 0)
    (measurable_ite_real (measurableSet_Ici_real B) measurable_const measurable_const)
    (fun _ => by dsimp only; split_ifs <;> norm_num) (fun _ => by dsimp only; split_ifs <;> norm_num)
  have h1 : (ρB.prod ν).prob A ≤ (ρB.prod ν).prob Set.univ :=
    (ρB.prod ν).prob_mono hA MeasurableSet.univ (Set.subset_univ A)
  rw [SubProbMeasure.prod_univ] at h1
  have h2 : ρB.prob Set.univ = 1 / B := by
    rw [pareto1.withDensity_prob_univ, pareto1.expect_indicator, pareto1_Ici_of_ge_one hB]
  have h3 : (ρB.prod ν).prob A ≤ 1 / B := by
    calc (ρB.prod ν).prob A ≤ ρB.prob Set.univ * ν.prob Set.univ := h1
      _ = (1 / B) * ν.prob Set.univ := by rw [h2]
      _ ≤ (1 / B) * 1 := mul_le_mul_of_nonneg_left ν.prob_univ_le_one (by positivity)
      _ = 1 / B := mul_one _
  calc t * (ρB.prod ν).prob A ≤ t * (1 / B) := mul_le_mul_of_nonneg_left h3 ht.le
    _ = t / B := by ring

/-- Tail transfer from `P_eta` to `Q_eta = Ψ_* P_eta` via `psi x / x → 1`: any `-1`-homogeneous
tail limit along a real-valued diverging sequence `s k → ∞` transfers identically from `P_eta` to `Q_eta`! -/
lemma Q_eta_tail_of_P_eta_tail {d : ℕ} (hd : 2 ≤ d)
    {P : SubProbMeasure (Fin d → ℝ)}
    {ι : Type*} {l : Filter ι} {s : ι → ℝ} (hs : Tendsto s l atTop)
    {L : (Fin d → ℝ) → ℝ}
    (hP_lim : ∀ z : Fin d → ℝ, (∀ j, 0 < z j) →
      Tendsto (fun k => s k * P.prob {v | ∃ j : Fin d, s k * z j < v j}) l (𝓝 (L z)))
    (hL_hom : ∀ c : ℝ, 0 < c → ∀ z : Fin d → ℝ, (∀ j, 0 < z j) → L (fun j => c * z j) = L z / c) :
    ∀ z : Fin d → ℝ, (∀ j, 0 < z j) →
      Tendsto (fun k => s k * (P.map Psi measurable_Psi).prob {v | ∃ j : Fin d, s k * z j < v j}) l (𝓝 (L z)) := by
  intro z hz
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Pick δ ∈ (0, 1/2) small enough so |L z / (1 + δ) - L z| < ε / 2 and |L z / (1 - δ) - L z| < ε / 2!
  have h1p_lim : Tendsto (fun δ : ℝ => 1 + δ) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_id (x := 𝓝 (0 : ℝ)))
  have h1m_lim : Tendsto (fun δ : ℝ => 1 - δ) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
  have hdiv_p : Tendsto (fun δ : ℝ => L z / (1 + δ)) (𝓝 0) (𝓝 (L z)) := by
    simpa using tendsto_const_nhds.div h1p_lim one_ne_zero
  have hdiv_m : Tendsto (fun δ : ℝ => L z / (1 - δ)) (𝓝 0) (𝓝 (L z)) := by
    simpa using tendsto_const_nhds.div h1m_lim one_ne_zero
  obtain ⟨r₁, hr₁, hδ₁⟩ := Metric.tendsto_nhds_nhds.mp hdiv_p (ε / 2) (by linarith)
  obtain ⟨r₂, hr₂, hδ₂⟩ := Metric.tendsto_nhds_nhds.mp hdiv_m (ε / 2) (by linarith)
  let δ : ℝ := min (1 / 4) (min (r₁ / 2) (r₂ / 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hδ_lt_half : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1m : 0 < 1 - δ := by linarith
  have h1p : 0 < 1 + δ := by linarith
  have hclose_p : |L z / (1 + δ) - L z| < ε / 2 := by
    have hd1 : dist δ 0 < r₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      have : δ ≤ r₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    simpa [Real.dist_eq] using hδ₁ hd1
  have hclose_m : |L z / (1 - δ) - L z| < ε / 2 := by
    have hd2 : dist δ 0 < r₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      have : δ ≤ r₂ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith
    simpa [Real.dist_eq] using hδ₂ hd2
  -- Use psi x / x → 1 to find M > 0 so ∀ x ≥ M, (1 - δ) < psi x / x < (1 + δ) and 1 / (1 + δ) < psi x / x < 1 / (1 - δ)!
  have hlo_ratio : 1 / (1 + δ) < 1 := (div_lt_one h1p).mpr (by linarith)
  have hhi_ratio : 1 < 1 / (1 - δ) := (one_lt_div h1m).mpr (by linarith)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp ((tendsto_order.mp psi_div_id_tendsto_one).1 (1 / (1 + δ)) hlo_ratio)
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp ((tendsto_order.mp psi_div_id_tendsto_one).2 (1 / (1 - δ)) hhi_ratio)
  let M : ℝ := max (max M₁ M₂) 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  let zmin : ℝ := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ z
  have hzmin_pos : 0 < zmin := (Finset.lt_inf'_iff _).mpr fun j _ => hz j
  let S₀ : ℝ := max (2 / zmin) (M / ((1 - δ) * zmin))
  have hev_s : ∀ᶠ k in l, S₀ < s k := (tendsto_atTop.mp hs) (S₀ + 1) |>.mono fun k hk => by linarith
  have hlim_lo := hP_lim (fun j => (1 + δ) * z j) (fun j => mul_pos h1p (hz j))
  have hlim_hi := hP_lim (fun j => (1 - δ) * z j) (fun j => mul_pos h1m (hz j))
  rw [hL_hom (1 + δ) h1p z hz] at hlim_lo
  rw [hL_hom (1 - δ) h1m z hz] at hlim_hi
  filter_upwards [hev_s, (tendsto_order.mp hlim_lo).1 (L z / (1 + δ) - ε / 2) (by linarith),
    (tendsto_order.mp hlim_hi).2 (L z / (1 - δ) + ε / 2) (by linarith)] with k hsk hlo_k hhi_k
  have hsk_pos : 0 < s k := lt_trans (lt_of_lt_of_le (by positivity) (le_max_left _ _)) hsk
  -- Show set inclusions: {∃ j, s k * ((1 + δ) * z j) < v j} ⊆ Psi⁻¹ {∃ j, s k * z j < v j} ⊆ {∃ j, s k * ((1 - δ) * z j) < v j}!
  have hsub1 : {v : Fin d → ℝ | ∃ j : Fin d, s k * ((1 + δ) * z j) < v j} ⊆
      Psi ⁻¹' {v : Fin d → ℝ | ∃ j : Fin d, s k * z j < v j} := by
    rintro v ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have hzj : zmin ≤ z j := Finset.inf'_le z (Finset.mem_univ j)
    have hM_le : M ≤ s k * ((1 + δ) * z j) := by
      have h1 : M / ((1 - δ) * zmin) < s k := lt_of_le_of_lt (le_max_right _ _) hsk
      have h2 : M < s k * ((1 - δ) * zmin) := (div_lt_iff₀ (mul_pos h1m hzmin_pos)).mp h1
      have h3 : (1 - δ) * zmin ≤ (1 + δ) * z j :=
        mul_le_mul (by linarith) hzj hzmin_pos.le h1p.le
      have h4 : s k * ((1 - δ) * zmin) ≤ s k * ((1 + δ) * z j) := mul_le_mul_of_nonneg_left h3 hsk_pos.le
      linarith
    have hv_gt : M < v j := lt_of_le_of_lt hM_le hj
    have hv_pos : 0 < v j := lt_trans hM_pos hv_gt
    have hrat : 1 / (1 + δ) < psi (v j) / v j := hM₁ (v j) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hv_gt.le)
    have hpsi_gt : v j / (1 + δ) < psi (v j) := by
      have h1 := (lt_div_iff₀ hv_pos).mp hrat
      have h2 : 1 / (1 + δ) * v j = v j / (1 + δ) := by ring
      linarith
    have hsz_lt : s k * z j < v j / (1 + δ) := by
      rw [lt_div_iff₀ h1p]; linarith
    exact lt_trans hsz_lt hpsi_gt
  have hsub2 : Psi ⁻¹' {v : Fin d → ℝ | ∃ j : Fin d, s k * z j < v j} ⊆
      {v : Fin d → ℝ | ∃ j : Fin d, s k * ((1 - δ) * z j) < v j} := by
    rintro v ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have hzj : zmin ≤ z j := Finset.inf'_le z (Finset.mem_univ j)
    have hsz_gt1 : 1 < s k * z j := by
      have h1 : 2 / zmin < s k := lt_of_le_of_lt (le_max_left _ _) hsk
      have h2 : 2 < s k * zmin := (div_lt_iff₀ hzmin_pos).mp h1
      have h3 : s k * zmin ≤ s k * z j := mul_le_mul_of_nonneg_left hzj hsk_pos.le
      linarith
    have hv_pos : 0 < v j := by
      by_contra hle; push_neg at hle
      change s k * z j < psi (v j) at hj
      rw [psi_eq_one_of_nonpos hle] at hj; linarith
    -- Compare v j against x₀ := s k * ((1 - δ) * z j) ≥ M!
    let x₀ : ℝ := s k * ((1 - δ) * z j)
    have hx₀_ge : M ≤ x₀ := by
      have h1 : M / ((1 - δ) * zmin) < s k := lt_of_le_of_lt (le_max_right _ _) hsk
      have h2 : M < s k * ((1 - δ) * zmin) := (div_lt_iff₀ (mul_pos h1m hzmin_pos)).mp h1
      have h3 : (1 - δ) * zmin ≤ (1 - δ) * z j := mul_le_mul_of_nonneg_left hzj h1m.le
      have h4 : s k * ((1 - δ) * zmin) ≤ x₀ := mul_le_mul_of_nonneg_left h3 hsk_pos.le
      linarith
    have hx₀_pos : 0 < x₀ := lt_of_lt_of_le hM_pos hx₀_ge
    have hrat : psi x₀ / x₀ < 1 / (1 - δ) :=
      hM₂ x₀ (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx₀_ge)
    have hpsi_x₀ : psi x₀ < s k * z j := by
      have h1 : psi x₀ < (1 / (1 - δ)) * x₀ := (div_lt_iff₀ hx₀_pos).mp hrat
      have h2 : (1 / (1 - δ)) * x₀ = s k * z j := by simp only [x₀]; field_simp [h1m.ne']
      linarith
    by_contra hle; push_neg at hle
    have hpsi_le : psi (v j) ≤ psi x₀ := psi_strictMonoOn.monotoneOn hv_pos hx₀_pos hle
    change s k * z j < psi (v j) at hj
    linarith
  have hm1 : MeasurableSet {v : Fin d → ℝ | ∃ j : Fin d, s k * ((1 + δ) * z j) < v j} := by
    have : {v : Fin d → ℝ | ∃ j : Fin d, s k * ((1 + δ) * z j) < v j} =
        ⋃ j : Fin d, (fun v : Fin d → ℝ => v j) ⁻¹' Set.Ioi (s k * ((1 + δ) * z j)) := by ext v; simp
    rw [this]; exact MeasurableSet.iUnion fun j => (measurable_pi_apply j) (measurableSet_Ioi_real _)
  have hm_mid : MeasurableSet {v : Fin d → ℝ | ∃ j : Fin d, s k * z j < v j} := by
    have : {v : Fin d → ℝ | ∃ j : Fin d, s k * z j < v j} =
        ⋃ j : Fin d, (fun v : Fin d → ℝ => v j) ⁻¹' Set.Ioi (s k * z j) := by ext v; simp
    rw [this]; exact MeasurableSet.iUnion fun j => (measurable_pi_apply j) (measurableSet_Ioi_real _)
  have hm2 : MeasurableSet {v : Fin d → ℝ | ∃ j : Fin d, s k * ((1 - δ) * z j) < v j} := by
    have : {v : Fin d → ℝ | ∃ j : Fin d, s k * ((1 - δ) * z j) < v j} =
        ⋃ j : Fin d, (fun v : Fin d → ℝ => v j) ⁻¹' Set.Ioi (s k * ((1 - δ) * z j)) := by ext v; simp
    rw [this]; exact MeasurableSet.iUnion fun j => (measurable_pi_apply j) (measurableSet_Ioi_real _)
  have hprob1 : P.prob {v | ∃ j, s k * ((1 + δ) * z j) < v j} ≤
      (P.map Psi measurable_Psi).prob {v | ∃ j, s k * z j < v j} :=
    P.prob_mono hm1 (measurable_Psi hm_mid) hsub1
  have hprob2 : (P.map Psi measurable_Psi).prob {v | ∃ j, s k * z j < v j} ≤
      P.prob {v | ∃ j, s k * ((1 - δ) * z j) < v j} :=
    P.prob_mono (measurable_Psi hm_mid) hm2 hsub2
  have hs1 := mul_le_mul_of_nonneg_left hprob1 hsk_pos.le
  have hs2 := mul_le_mul_of_nonneg_left hprob2 hsk_pos.le
  rw [Real.dist_eq, abs_lt]
  have hp1 := (abs_lt.mp hclose_p).1
  have hm2' := (abs_lt.mp hclose_m).2
  exact ⟨by linarith, by linarith⟩

/-- Reusable non-membership criterion: any Pareto-margin law with standardized invariance whose
subsequence tail exponent `L` is `-1`-homogeneous and strictly asymmetric on `bivVec 2 1 M` vs
`bivVec 1 2 M` lies OUTSIDE both `InHuslerReissDomain` and `InHuslerReissDomainStd`! -/
lemma pareto_not_HR_of_biv_asym {d : ℕ} (hd : 2 ≤ d)
    {P : SubProbMeasure (Fin d → ℝ)}
    (hP_marg : ∀ j : Fin d, SubProbEq (P.map (fun v => v j) (measurable_pi_apply j)) pareto1)
    (hP_cont : HasContinuousMargins P)
    (hP_std : SubProbEq (P.map (standardizedVec P) (measurable_standardizedVec hP_cont)) P)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {L : (Fin d → ℝ) → ℝ}
    (hL_lim : ∀ z : Fin d → ℝ, (∀ j, 0 < z j) →
      Tendsto (fun k : ℕ => (m k : ℝ) * P.prob {v | ∃ j : Fin d, (m k : ℝ) * z j < v j}) atTop (𝓝 (L z)))
    (hL_hom : ∀ c : ℝ, 0 < c → ∀ z : Fin d → ℝ, (∀ j, 0 < z j) → L (fun j => c * z j) = L z / c)
    (hasym : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ M : ℝ in atTop, c₀ ≤ L (bivVec hd 2 1 M) - L (bivVec hd 1 2 M)) :
    ¬ InHuslerReissDomain P ∧ ¬ InHuslerReissDomainStd P := by
  have hnot_aff : ¬ InHuslerReissDomain P := by
    rintro ⟨Γ, hΓ, hMDA⟩
    have hL_eq := pareto_margins_affine_to_tail hP_marg hΓ hMDA hm hL_lim hL_hom
    obtain ⟨c₀, hc₀, hev⟩ := hasym
    have ht1 := huslerReissExponent_biv_tendsto hd hΓ two_pos one_pos
    have ht2 := huslerReissExponent_biv_tendsto hd hΓ one_pos two_pos
    have hdiff0 : Tendsto (fun M : ℝ => huslerReissExponent Γ hΓ (bivVec hd 2 1 M) -
        huslerReissExponent Γ hΓ (bivVec hd 1 2 M)) atTop (𝓝 0) := by
      have h := ht1.sub ht2
      have h0 : ((1 / 2 * (stdNormal.map (fun z => √(Γ ⟨0, by omega⟩ ⟨1, by omega⟩) * z)
            (measurable_const_mul_real _ measurable_id)).prob (Set.Iic (rlog (1 / 2) + Γ ⟨0, by omega⟩ ⟨1, by omega⟩ / 2)) +
          1 / 1 * (stdNormal.map (fun z => √(Γ ⟨0, by omega⟩ ⟨1, by omega⟩) * z)
            (measurable_const_mul_real _ measurable_id)).prob (Set.Iic (rlog (2 / 1) + Γ ⟨0, by omega⟩ ⟨1, by omega⟩ / 2))) -
          (1 / 1 * (stdNormal.map (fun z => √(Γ ⟨0, by omega⟩ ⟨1, by omega⟩) * z)
            (measurable_const_mul_real _ measurable_id)).prob (Set.Iic (rlog (2 / 1) + Γ ⟨0, by omega⟩ ⟨1, by omega⟩ / 2)) +
          1 / 2 * (stdNormal.map (fun z => √(Γ ⟨0, by omega⟩ ⟨1, by omega⟩) * z)
            (measurable_const_mul_real _ measurable_id)).prob (Set.Iic (rlog (1 / 2) + Γ ⟨0, by omega⟩ ⟨1, by omega⟩ / 2)))) = 0 := by ring
      rwa [h0] at h
    have hc₀_le : c₀ ≤ 0 := by
      refine ge_of_tendsto hdiff0 ?_
      filter_upwards [hev, eventually_gt_atTop (2 : ℝ)] with M hM hM2
      obtain ⟨hp1, hi1⟩ := bivVec_pos_inj hd two_pos one_pos (by norm_num) (by rw [max_eq_left (by norm_num)]; exact hM2)
      obtain ⟨hp2, hi2⟩ := bivVec_pos_inj hd one_pos two_pos (by norm_num) (by rw [max_eq_right (by norm_num)]; exact hM2)
      rw [← hL_eq _ hp1 hi1, ← hL_eq _ hp2 hi2]
      exact hM
    linarith
  refine ⟨hnot_aff, ?_⟩
  rintro ⟨Γ, hΓ, hP', hMDA_std⟩
  apply hnot_aff
  refine ⟨Γ, hΓ, ?_⟩
  obtain ⟨a, b, ha, hconv⟩ := hMDA_std
  refine ⟨a, b, ha, fun x hx => ?_⟩
  refine (hconv x hx).congr fun n => ?_
  have hE_m : MeasurableSet {X : Fin n → Fin d → ℝ | ∀ i j, (X i j - b n j) / a n j ≤ x j} := by
    have : {X : Fin n → Fin d → ℝ | ∀ i j, (X i j - b n j) / a n j ≤ x j} =
        ⋂ i : Fin n, ⋂ j : Fin d, (fun X : Fin n → Fin d → ℝ => (X i j - b n j) / a n j) ⁻¹' Set.Iic (x j) := by
      ext X; simp
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    exact (measurable_div_const_real (measurable_sub_real ((measurable_pi_apply j).comp (measurable_pi_apply i)) measurable_const) _)
      (measurableSet_Iic_real _)
  exact (hP_std.iidSubProb n) _ hE_m

/-- **Convergent Tail Limit for `Q_eta`:** if `η r → ε` as `r → ∞` (`0 ≤ ε ≤ 1`), then for every
`z ∈ (0, ∞)^d`, `t * (Q_eta η) {∃ j, t * z j < v j} → (1 - ε) * V₀(z) + ε * V₁(z)`. -/
theorem Q_eta_convergent_tail {d : ℕ} (hd : 2 ≤ d)
    {η : ℝ → ℝ} (hη_m : Measurable η) (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hlim : Tendsto η atTop (𝓝 ε)) :
    ∀ z : Fin d → ℝ, (∀ j, 0 < z j) →
      Tendsto (fun t : ℝ => t * (Q_eta hd η hη_m hη0 hη1).prob {v | ∃ j : Fin d, t * z j < v j})
        atTop (𝓝 ((1 - ε) * tailExp (nu0 d) z + ε * tailExp (nu1 hd) z)) := by
  let L : (Fin d → ℝ) → ℝ := fun z => (1 - ε) * tailExp (nu0 d) z + ε * tailExp (nu1 hd) z
  have hL_hom : ∀ c : ℝ, 0 < c → ∀ z : Fin d → ℝ, (∀ j, 0 < z j) → L (fun j => c * z j) = L z / c :=
    fun c hc z hz => by
      simp only [L, tailExp_hom (by omega) (nu0_marginal d) hc hz, tailExp_hom (by omega) (nu1_marginal hd) hc hz]
      ring
  refine Q_eta_tail_of_P_eta_tail hd tendsto_id ?_ hL_hom
  intro z hz
  -- Show t * (P_eta η) {∃ j, t * z j < v j} → (1 - ε) * V₀(z) + ε * V₁(z)!
  rw [Metric.tendsto_nhds]
  intro γ hγ
  let S_z : ℝ := ∑ j : Fin d, 1 / z j
  have hSz_pos : 0 < S_z := by
    have h0 : 0 < 1 / z ⟨0, by omega⟩ := div_pos one_pos (hz ⟨0, by omega⟩)
    exact lt_of_lt_of_le h0 (Finset.single_le_sum (f := fun j : Fin d => 1 / z j)
      (fun j _ => div_nonneg zero_le_one (hz j).le) (Finset.mem_univ (⟨0, by omega⟩ : Fin d)))
  let δ : ℝ := min (1 / 4) (γ / (8 * S_z))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδSz : 2 * δ * S_z ≤ γ / 4 := by
    have h1 : δ ≤ γ / (8 * S_z) := min_le_right _ _
    have h2 : 8 * S_z * δ ≤ γ := by have := (le_div_iff₀ (by positivity : 0 < 8 * S_z)).mp h1; linarith
    linarith
  -- Pick A ≥ 1 so ∀ r ≥ A, |η r - ε| ≤ δ!
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim δ hδ_pos)
  let A : ℝ := max A₀ 1
  have hA_pos : 0 < A := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hA_bd : ∀ r : ℝ, A ≤ r → |η r - ε| ≤ δ := fun r hr =>
    le_of_lt (by simpa [Real.dist_eq] using hA₀ r (le_trans (le_max_left _ _) hr))
  -- Pick R ≥ 2 so S_z * (normalCDF (-(R - 1)) + (1 - normalCDF (R - 1))) < γ / 8!
  have htail_lim : Tendsto (fun R : ℝ => S_z * (normalCDF (-(R - 1)) + (1 - normalCDF (R - 1)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => normalCDF (-(R - 1))) atTop (𝓝 0) :=
      normalCDF_tendsto_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_add tendsto_const_nhds))
    have h2 : Tendsto (fun R : ℝ => 1 - normalCDF (R - 1)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (normalCDF_tendsto_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds))
    simpa using (h1.add h2).const_mul S_z
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp ((tendsto_order.mp htail_lim).2 (γ / 8) (by linarith))
  let R : ℝ := max R₀ 2
  have hR2 : 2 ≤ R := le_max_right _ _
  have hR_err : S_z * (normalCDF (-(R - 1)) + (1 - normalCDF (R - 1))) < γ / 8 := hR₀ R (le_max_left _ _)
  let zmin : ℝ := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ z
  have hzmin_pos : 0 < zmin := (Finset.lt_inf'_iff _).mpr fun j _ => hz j
  let T₁ : ℝ := max 1 (A * rexp (R + 1 / 2) / zmin)
  have ht0 := tailProb_tendsto_tailExp (by omega) (nu0_marginal d) hz
  have ht1 := tailProb_tendsto_tailExp (by omega) (nu1_marginal hd) hz
  filter_upwards [eventually_ge_atTop T₁,
    Metric.tendsto_nhds.mp ht0 (γ / 8) (by linarith),
    Metric.tendsto_nhds.mp ht1 (γ / 8) (by linarith)] with t ht hV0_close hV1_close
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) ht)
  have hRA : ∀ j : Fin d, R + 1 ≤ rlog ((t / A) * z j) + 1 / 2 := fun j => by
    have h1 : A * rexp (R + 1 / 2) / zmin ≤ t := le_trans (le_max_right _ _) ht
    have h2 : A * rexp (R + 1 / 2) ≤ t * zmin := (div_le_iff₀ hzmin_pos).mp h1
    have h3 : rexp (R + 1 / 2) ≤ (t / A) * zmin := by
      have := (le_div_iff₀ hA_pos).mpr (by linarith : rexp (R + 1 / 2) * A ≤ t * zmin)
      have heq : t * zmin / A = (t / A) * zmin := by ring
      linarith
    have h4 : (t / A) * zmin ≤ (t / A) * z j := mul_le_mul_of_nonneg_left (Finset.inf'_le z (Finset.mem_univ j)) (by positivity)
    have h5 : R + 1 / 2 ≤ rlog ((t / A) * z j) := by
      rw [← rlog_rexp (R + 1 / 2)]
      exact rlog_strictMonoOn.monotoneOn (rexp_pos _) (mul_pos (div_pos ht_pos hA_pos) (hz j)) (le_trans h3 h4)
    linarith
  -- Split P_eta tail probability on E = {p | ∃ j, t * z j < p.1 * p.2 j} into r < A and r ≥ A!
  classical
  let E : Set (ℝ × (Fin d → ℝ)) := {p | ∃ j : Fin d, t * z j < p.1 * p.2 j}
  have hE_m : MeasurableSet E := measurableSet_tailEvent t z
  let wA : ℝ → ℝ := fun r => if r ∈ Set.Iio A then (1 : ℝ) else 0
  let wAc : ℝ → ℝ := fun r => if r ∈ Set.Ici A then (1 : ℝ) else 0
  have hwA_m : Measurable wA := measurable_ite_real (measurableSet_Iio_real A) measurable_const measurable_const
  have hwAc_m : Measurable wAc := measurable_ite_real (measurableSet_Ici_real A) measurable_const measurable_const
  have hlow0 : t * ((pareto1.withDensity wA hwA_m (fun _ => by simp only [wA]; split_ifs <;> norm_num)
      (fun _ => by simp only [wA]; split_ifs <;> norm_num)).prod (nu0 d)).prob E ≤ γ / 8 :=
    le_trans (low_r_tail_le (nu0_marginal d) hA_pos ht_pos hR2 hz hRA) hR_err.le
  have hlow1 : t * ((pareto1.withDensity wA hwA_m (fun _ => by simp only [wA]; split_ifs <;> norm_num)
      (fun _ => by simp only [wA]; split_ifs <;> norm_num)).prod (nu1 hd)).prob E ≤ γ / 8 :=
    le_trans (low_r_tail_le (nu1_marginal hd) hA_pos ht_pos hR2 hz hRA) hR_err.le
  -- Helper: for any w ∈ [0, 1] and any ν, compare ((pareto1.withDensity w).prod ν).prob E against c * tailProb ν t z!
  have hcomp_w : ∀ (w : ℝ → ℝ) (hw : Measurable w) (hw0 : ∀ r, 0 ≤ w r) (hw1 : ∀ r, w r ≤ 1)
      (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hclose : ∀ r, A ≤ r → |w r - c| ≤ δ)
      (ν : SubProbMeasure (Fin d → ℝ))
      (hlow_ν : t * ((pareto1.withDensity wA hwA_m (fun _ => by simp only [wA]; split_ifs <;> norm_num)
        (fun _ => by simp only [wA]; split_ifs <;> norm_num)).prod ν).prob E ≤ γ / 8)
      (hsum_ν : t * tailProb ν t z ≤ S_z),
      |t * ((pareto1.withDensity w hw hw0 hw1).prod ν).prob E - c * (t * tailProb ν t z)| ≤ γ / 8 + δ * S_z := by
    intro w hw hw0 hw1 c hc0 hc1 hclose ν hlow_ν hsum_ν
    let c_lo : ℝ := max 0 (c - δ)
    let c_hi : ℝ := min 1 (c + δ)
    have hclo0 : 0 ≤ c_lo := le_max_left _ _
    have hclo1 : c_lo ≤ 1 := max_le zero_le_one (by linarith)
    have hchi0 : 0 ≤ c_hi := le_min zero_le_one (by linarith)
    have hchi1 : c_hi ≤ 1 := min_le_left _ _
    have hwA_0 : ∀ r, 0 ≤ wA r := fun _ => by simp only [wA]; split_ifs <;> norm_num
    have hwA_1 : ∀ r, wA r ≤ 1 := fun _ => by simp only [wA]; split_ifs <;> norm_num
    have hwAc_0 : ∀ r, 0 ≤ wAc r := fun _ => by simp only [wAc]; split_ifs <;> norm_num
    have hwAc_1 : ∀ r, wAc r ≤ 1 := fun _ => by simp only [wAc]; split_ifs <;> norm_num
    have hsum_wAc : (pareto1.withDensity wA hwA_m hwA_0 hwA_1).prob Set.univ +
        (pareto1.withDensity wAc hwAc_m hwAc_0 hwAc_1).prob Set.univ ≤ 1 :=
      pareto1.withDensity_add_prob_univ_le hwA_m hwAc_m hwA_0 hwA_1 hwAc_0 hwAc_1 fun r => by
        simp only [wA, wAc, Set.mem_Iio, Set.mem_Ici]
        rcases lt_or_ge r A with h | h <;> simp [h, not_lt.mpr, not_le.mpr]
    have hsum_prod : ((pareto1.withDensity wA hwA_m hwA_0 hwA_1).prod ν).prob Set.univ +
        ((pareto1.withDensity wAc hwAc_m hwAc_0 hwAc_1).prod ν).prob Set.univ ≤ 1 := by
      rw [SubProbMeasure.prod_univ, SubProbMeasure.prod_univ]
      have h1 : (pareto1.withDensity wA hwA_m hwA_0 hwA_1).prob Set.univ * ν.prob Set.univ ≤
          (pareto1.withDensity wA hwA_m hwA_0 hwA_1).prob Set.univ * 1 :=
        mul_le_mul_of_nonneg_left ν.prob_univ_le_one (SubProbMeasure.prob_nonneg _ _)
      have h2 : (pareto1.withDensity wAc hwAc_m hwAc_0 hwAc_1).prob Set.univ * ν.prob Set.univ ≤
          (pareto1.withDensity wAc hwAc_m hwAc_0 hwAc_1).prob Set.univ * 1 :=
        mul_le_mul_of_nonneg_left ν.prob_univ_le_one (SubProbMeasure.prob_nonneg _ _)
      linarith
    have hpart_1 : tailProb ν t z =
        ((pareto1.withDensity wA hwA_m hwA_0 hwA_1).prod ν).prob E +
        ((pareto1.withDensity wAc hwAc_m hwAc_0 hwAc_1).prod ν).prob E := by
      have hadd := (pareto1.withDensity_add hwA_m hwAc_m hwA_0 hwA_1 hwAc_0 hwAc_1 (fun r => by
        simp only [wA, wAc, Set.mem_Iio, Set.mem_Ici]
        rcases lt_or_ge r A with h | h <;> simp [h, not_lt.mpr, not_le.mpr]) hsum_wAc).trans
        ((pareto1.withDensity_congr _ measurable_const _ _ (fun _ => zero_le_one) (fun _ => le_rfl)
          (fun r => by simp only [wA, wAc, Set.mem_Iio, Set.mem_Ici]
                       rcases lt_or_ge r A with h | h <;> simp [h, not_lt.mpr, not_le.mpr])).trans
          pareto1.withDensity_one)
      have hp := ((SubProbMeasure.prod_congr hadd.symm (fun _ _ => rfl : SubProbEq ν ν)).trans
        (SubProbMeasure.add_prod _ _ ν hsum_wAc hsum_prod)) E hE_m
      exact hp
    -- Upper bound: w ≤ wA + c_hi * wAc!
    have hup : t * ((pareto1.withDensity w hw hw0 hw1).prod ν).prob E ≤
        γ / 8 + c_hi * (t * tailProb ν t z) := by
      have hw_le : ∀ r : ℝ, w r ≤ wA r + c_hi * wAc r := fun r => by
        by_cases hr : r < A
        · simp only [wA, wAc, Set.mem_Iio, Set.mem_Ici, hr, not_le.mpr hr, ↓reduceIte, mul_zero, add_zero]
          exact hw1 r
        · push_neg at hr
          simp only [wA, wAc, Set.mem_Iio, Set.mem_Ici, not_lt.mpr hr, hr, ↓reduceIte, zero_add, mul_one]
          exact le_min (hw1 r) (by linarith [(abs_le.mp (hclose r hr)).2])
      -- Split w into (wA * w) + (wAc * w) ≤ wA + c_hi * wAc!
      let wl := fun r => if r ∈ Set.Iio A then w r else 0
      let wh := fun r => if r ∈ Set.Ici A then w r else 0
      have hwl_m : Measurable wl := measurable_ite_real (measurableSet_Iio_real A) hw measurable_const
      have hwh_m : Measurable wh := measurable_ite_real (measurableSet_Ici_real A) hw measurable_const
      have hwl_0 : ∀ r, 0 ≤ wl r := fun r => by simp only [wl]; split_ifs <;> [exact hw0 r; exact le_rfl]
      have hwl_1 : ∀ r, wl r ≤ 1 := fun r => by simp only [wl]; split_ifs <;> [exact hw1 r; exact zero_le_one]
      have hwh_0 : ∀ r, 0 ≤ wh r := fun r => by simp only [wh]; split_ifs <;> [exact hw0 r; exact le_rfl]
      have hwh_1 : ∀ r, wh r ≤ 1 := fun r => by simp only [wh]; split_ifs <;> [exact hw1 r; exact zero_le_one]
      have hsw : (pareto1.withDensity wl hwl_m hwl_0 hwl_1).prob Set.univ +
          (pareto1.withDensity wh hwh_m hwh_0 hwh_1).prob Set.univ ≤ 1 := by
        have h1 := pareto1.withDensity_le hwl_m hwA_m hwl_0 hwl_1 hwA_0 hwA_1 (fun r => by
          simp only [wl, wA]; split_ifs <;> [exact hw1 r; exact le_rfl]) MeasurableSet.univ
        have h2 := pareto1.withDensity_le hwh_m hwAc_m hwh_0 hwh_1 hwAc_0 hwAc_1 (fun r => by
          simp only [wh, wAc]; split_ifs <;> [exact hw1 r; exact le_rfl]) MeasurableSet.univ
        linarith
      have hsw_p : ((pareto1.withDensity wl hwl_m hwl_0 hwl_1).prod ν).prob Set.univ +
          ((pareto1.withDensity wh hwh_m hwh_0 hwh_1).prod ν).prob Set.univ ≤ 1 := by
        rw [SubProbMeasure.prod_univ, SubProbMeasure.prod_univ]
        have h1 := mul_le_mul_of_nonneg_left ν.prob_univ_le_one ((pareto1.withDensity wl hwl_m hwl_0 hwl_1).prob_nonneg Set.univ)
        have h2 := mul_le_mul_of_nonneg_left ν.prob_univ_le_one ((pareto1.withDensity wh hwh_m hwh_0 hwh_1).prob_nonneg Set.univ)
        linarith
      have hw_split : ((pareto1.withDensity w hw hw0 hw1).prod ν).prob E =
          ((pareto1.withDensity wl hwl_m hwl_0 hwl_1).prod ν).prob E +
          ((pareto1.withDensity wh hwh_m hwh_0 hwh_1).prod ν).prob E := by
        have hwd := (pareto1.withDensity_add hwl_m hwh_m hwl_0 hwl_1 hwh_0 hwh_1 (fun r => by
          simp only [wl, wh, Set.mem_Iio, Set.mem_Ici]
          rcases lt_or_ge r A with h | h <;> simp [h, not_lt.mpr, not_le.mpr, hw1 r]) hsw).trans
          (pareto1.withDensity_congr _ hw _ _ hw0 hw1 fun r => by
            simp only [wl, wh, Set.mem_Iio, Set.mem_Ici]
            rcases lt_or_ge r A with h | h <;> simp [h, not_lt.mpr, not_le.mpr])
        exact ((SubProbMeasure.prod_congr hwd.symm (fun _ _ => rfl : SubProbEq ν ν)).trans
          (SubProbMeasure.add_prod _ _ ν hsw hsw_p)) E hE_m
      have hle_l := pareto1.withDensity_prod_le ν hwl_m hwA_m hwl_0 hwl_1 hwA_0 hwA_1 (fun r => by
        simp only [wl, wA]; split_ifs <;> [exact hw1 r; exact le_rfl]) hE_m
      have hle_h := pareto1.withDensity_prod_le ν hwh_m (measurable_const_mul_real c_hi hwAc_m) hwh_0 hwh_1
        (fun r => mul_nonneg hchi0 (hwAc_0 r))
        (fun r => mul_le_one₀ hchi1 (hwAc_0 r) (hwAc_1 r))
        (fun r => by
          simp only [wh, wAc]
          split_ifs with hr
          · rw [mul_one]; exact le_min (hw1 r) (by linarith [(abs_le.mp (hclose r hr)).2])
          · rw [mul_zero]) hE_m
      rw [pareto1.withDensity_const_prod ν hchi0 hchi1 hwAc_m hwAc_0 hwAc_1 hE_m] at hle_h
      have hAc_le : ((pareto1.withDensity wAc hwAc_m hwAc_0 hwAc_1).prod ν).prob E ≤ tailProb ν t z := by
        rw [hpart_1]; linarith [((pareto1.withDensity wA hwA_m hwA_0 hwA_1).prod ν).prob_nonneg E]
      rw [hw_split, mul_add]
      have h1 : t * ((pareto1.withDensity wl hwl_m hwl_0 hwl_1).prod ν).prob E ≤ γ / 8 :=
        le_trans (mul_le_mul_of_nonneg_left hle_l ht_pos.le) hlow_ν
      have h2 : t * ((pareto1.withDensity wh hwh_m hwh_0 hwh_1).prod ν).prob E ≤ c_hi * (t * tailProb ν t z) := by
        calc t * ((pareto1.withDensity wh hwh_m hwh_0 hwh_1).prod ν).prob E
            ≤ t * (c_hi * ((pareto1.withDensity wAc hwAc_m hwAc_0 hwAc_1).prod ν).prob E) := mul_le_mul_of_nonneg_left hle_h ht_pos.le
          _ = c_hi * (t * ((pareto1.withDensity wAc hwAc_m hwAc_0 hwAc_1).prod ν).prob E) := by ring
          _ ≤ c_hi * (t * tailProb ν t z) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAc_le ht_pos.le) hchi0
      linarith
    -- Lower bound: c_lo * wAc ≤ w!
    have hlo : c_lo * (t * tailProb ν t z) - γ / 8 ≤
        t * ((pareto1.withDensity w hw hw0 hw1).prod ν).prob E := by
      have hle_lo := pareto1.withDensity_prod_le ν (measurable_const_mul_real c_lo hwAc_m) hw
        (fun r => mul_nonneg hclo0 (hwAc_0 r))
        (fun r => mul_le_one₀ hclo1 (hwAc_0 r) (hwAc_1 r))
        hw0 hw1 (fun r => by
          simp only [wAc]
          split_ifs with hr
          · rw [mul_one]; exact max_le (hw0 r) (by linarith [(abs_le.mp (hclose r hr)).1])
          · rw [mul_zero]; exact hw0 r) hE_m
      rw [pareto1.withDensity_const_prod ν hclo0 hclo1 hwAc_m hwAc_0 hwAc_1 hE_m] at hle_lo
      have hmul := mul_le_mul_of_nonneg_left hle_lo ht_pos.le
      have hpart_t : t * ((pareto1.withDensity wAc hwAc_m hwAc_0 hwAc_1).prod ν).prob E =
          t * tailProb ν t z - t * ((pareto1.withDensity wA hwA_m hwA_0 hwA_1).prod ν).prob E := by
        rw [hpart_1]; ring
      have hc_err : c_lo * (t * ((pareto1.withDensity wA hwA_m hwA_0 hwA_1).prod ν).prob E) ≤ γ / 8 := by
        calc c_lo * (t * ((pareto1.withDensity wA hwA_m hwA_0 hwA_1).prod ν).prob E)
            ≤ 1 * (γ / 8) := mul_le_mul hclo1 hlow_ν (mul_nonneg ht_pos.le ((pareto1.withDensity wA hwA_m hwA_0 hwA_1).prod ν |>.prob_nonneg E)) zero_le_one
          _ = γ / 8 := one_mul _
      have heq : t * (c_lo * ((pareto1.withDensity wAc hwAc_m hwAc_0 hwAc_1).prod ν).prob E) =
          c_lo * (t * tailProb ν t z) - c_lo * (t * ((pareto1.withDensity wA hwA_m hwA_0 hwA_1).prod ν).prob E) := by
        rw [← mul_sub, ← hpart_t]; ring
      linarith
    have ht_nn : 0 ≤ t * tailProb ν t z := mul_nonneg ht_pos.le ((pareto1.prod ν).prob_nonneg E)
    have hhi_gap : (c_hi - c) * (t * tailProb ν t z) ≤ δ * S_z :=
      mul_le_mul (by simp only [c_hi]; linarith [min_le_right (1 : ℝ) (c + δ)]) hsum_ν ht_nn hδ_pos.le
    have hlo_gap : (c - c_lo) * (t * tailProb ν t z) ≤ δ * S_z :=
      mul_le_mul (by simp only [c_lo]; linarith [le_max_right (0 : ℝ) (c - δ)]) hsum_ν ht_nn hδ_pos.le
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  -- Apply hcomp_w to both components of P_eta!
  have hb0 := hcomp_w (fun r => 1 - η r) (measurable_sub_real measurable_const hη_m)
    (fun r => sub_nonneg.mpr (hη1 r)) (fun r => by linarith [hη0 r])
    (1 - ε) (sub_nonneg.mpr hε1) (by linarith)
    (fun r hr => by dsimp only; have hsub : (1 - η r) - (1 - ε) = -(η r - ε) := (by ring); rw [hsub, abs_neg]; exact hA_bd r hr)
    (nu0 d) hlow0 (tailProb_le_sum (nu0_marginal d) ht_pos hz)
  have hb1 := hcomp_w η hη_m hη0 hη1 ε hε0 hε1 hA_bd (nu1 hd) hlow1 (tailProb_le_sum (nu1_marginal hd) ht_pos hz)
  have hP_eq : t * (P_eta hd η hη_m hη0 hη1).prob {v | ∃ j : Fin d, t * z j < v j} =
      t * ((pareto1.withDensity (fun r => 1 - η r) (measurable_sub_real measurable_const hη_m)
        (fun r => sub_nonneg.mpr (hη1 r)) (fun r => by linarith [hη0 r])).prod (nu0 d)).prob E +
      t * ((pareto1.withDensity η hη_m hη0 hη1).prod (nu1 hd)).prob E := by
    change t * (((pareto1.withDensity (fun r => 1 - η r) _ _ _).prod (nu0 d)).prob E +
      ((pareto1.withDensity η _ _ _).prod (nu1 hd)).prob E) = _
    rw [mul_add]
  dsimp only [id]
  rw [Real.dist_eq, hP_eq]
  have hV0_err : |(1 - ε) * (t * tailProb (nu0 d) t z) - (1 - ε) * tailExp (nu0 d) z| < γ / 8 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hε1)]
    have h1 : |t * tailProb (nu0 d) t z - tailExp (nu0 d) z| < γ / 8 := by rwa [Real.dist_eq] at hV0_close
    calc (1 - ε) * |t * tailProb (nu0 d) t z - tailExp (nu0 d) z|
        ≤ 1 * |t * tailProb (nu0 d) t z - tailExp (nu0 d) z| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < γ / 8 := by rw [one_mul]; exact h1
  have hV1_err : |ε * (t * tailProb (nu1 hd) t z) - ε * tailExp (nu1 hd) z| < γ / 8 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hε0]
    have h1 : |t * tailProb (nu1 hd) t z - tailExp (nu1 hd) z| < γ / 8 := by rwa [Real.dist_eq] at hV1_close
    calc ε * |t * tailProb (nu1 hd) t z - tailExp (nu1 hd) z|
        ≤ 1 * |t * tailProb (nu1 hd) t z - tailExp (nu1 hd) z| := mul_le_mul_of_nonneg_right hε1 (abs_nonneg _)
      _ < γ / 8 := by rw [one_mul]; exact h1
  rw [abs_lt]
  have h0a := abs_le.mp hb0
  have h1a := abs_le.mp hb1
  have h2a := abs_lt.mp hV0_err
  have h3a := abs_lt.mp hV1_err
  exact ⟨by linarith, by linarith⟩

/-- Helper: any Pareto-margin probability law `P` whose tail satisfies `t * P {∃ j, t * z j < v j} → L z`
for all `z ∈ (0, ∞)^d` lies in BOTH `InAffineMDA P G` and `InStandardizedMDA P G` (with canonical
`a n j = n + 1, b n j = 0`), where `G z = if ∀ j, 0 < z j then rexp (-L z) else 0`! -/
lemma pareto_in_MDA_of_tail_tendsto {d : ℕ}
    {P : SubProbMeasure (Fin d → ℝ)}
    (hP_marg : ∀ j : Fin d, SubProbEq (P.map (fun v => v j) (measurable_pi_apply j)) pareto1)
    (hP_cont : HasContinuousMargins P)
    (hP_std : SubProbEq (P.map (standardizedVec P) (measurable_standardizedVec hP_cont)) P)
    {L : (Fin d → ℝ) → ℝ}
    (hL : ∀ z : Fin d → ℝ, (∀ j, 0 < z j) →
      Tendsto (fun t : ℝ => t * P.prob {v | ∃ j : Fin d, t * z j < v j}) atTop (𝓝 (L z))) :
    let G : (Fin d → ℝ) → ℝ := fun z => by classical exact if ∀ j, 0 < z j then rexp (-(L z)) else 0
    InAffineMDA P G ∧ InStandardizedMDA P G := by
  classical
  intro G
  have hAff : InAffineMDA P G := by
    refine ⟨fun n _ => (n : ℝ) + 1, fun _ _ => 0, fun n _ => by positivity, fun x _ => ?_⟩
    have hpow : ∀ n : ℕ, (SubProbMeasure.iidSubProb P n).prob
        {X : Fin n → Fin d → ℝ | ∀ i j, (X i j - 0) / ((n : ℝ) + 1) ≤ x j} =
        (P.prob {v : Fin d → ℝ | ∀ j, v j ≤ ((n : ℝ) + 1) * x j}) ^ n := fun n => by
      simpa using iidSubProb_max_prob_eq_pow P n (fun _ => (n : ℝ) + 1) (fun _ => 0) x (fun _ => by positivity)
    simp_rw [hpow]
    by_cases hx : ∀ j : Fin d, 0 < x j
    · simp only [G, if_pos hx]
      have hcompl : ∀ n : ℕ, P.prob {v : Fin d → ℝ | ∀ j, v j ≤ ((n : ℝ) + 1) * x j} =
          1 - P.prob {v : Fin d → ℝ | ∃ j, ((n : ℝ) + 1) * x j < v j} := fun n => by
        have hA_m : MeasurableSet {v : Fin d → ℝ | ∀ j, v j ≤ ((n : ℝ) + 1) * x j} := by
          have : {v : Fin d → ℝ | ∀ j, v j ≤ ((n : ℝ) + 1) * x j} =
              ⋂ j, (fun v : Fin d → ℝ => v j) ⁻¹' Set.Iic (((n : ℝ) + 1) * x j) := by ext v; simp
          rw [this]; exact MeasurableSet.iInter fun j => (measurable_pi_apply j) (measurableSet_Iic_real _)
        have hc : {v : Fin d → ℝ | ∃ j, ((n : ℝ) + 1) * x j < v j} =
            ({v : Fin d → ℝ | ∀ j, v j ≤ ((n : ℝ) + 1) * x j})ᶜ := by ext v; simp [not_le]
        rw [hc, P.prob_compl hA_m, hP_cont.1]; ring
      simp_rw [hcompl]
      refine tendsto_one_sub_pow ?_
      have ht_nat : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * P.prob {v | ∃ j, ((n : ℝ) + 1) * x j < v j}) atTop (𝓝 (L x)) :=
        (hL x hx).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hrat : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
        refine h1.congr fun n => ?_
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        field_simp [hpos.ne']; ring
      have hmul := hrat.mul ht_nat
      rw [one_mul] at hmul
      refine hmul.congr fun n => ?_
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp [hpos.ne']
    · simp only [G, if_neg hx]
      push_neg at hx
      obtain ⟨j₀, hj₀⟩ := hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hprob0 : P.prob {v : Fin d → ℝ | ∀ j, v j ≤ ((n : ℝ) + 1) * x j} = 0 := by
        have hA_m : MeasurableSet {v : Fin d → ℝ | ∀ j, v j ≤ ((n : ℝ) + 1) * x j} := by
          have : {v : Fin d → ℝ | ∀ j, v j ≤ ((n : ℝ) + 1) * x j} =
              ⋂ j, (fun v : Fin d → ℝ => v j) ⁻¹' Set.Iic (((n : ℝ) + 1) * x j) := by ext v; simp
          rw [this]; exact MeasurableSet.iInter fun j => (measurable_pi_apply j) (measurableSet_Iic_real _)
        have hB_m : MeasurableSet {v : Fin d → ℝ | v j₀ ≤ 0} := by
          change MeasurableSet ((fun v : Fin d → ℝ => v j₀) ⁻¹' Set.Iic 0)
          exact (measurable_pi_apply j₀) (measurableSet_Iic_real 0)
        have hsub : {v : Fin d → ℝ | ∀ j, v j ≤ ((n : ℝ) + 1) * x j} ⊆ {v : Fin d → ℝ | v j₀ ≤ 0} := fun v hv => by
          have hmul : ((n : ℝ) + 1) * x j₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hj₀
          exact le_trans (hv j₀) hmul
        have hB0 : P.prob {v : Fin d → ℝ | v j₀ ≤ 0} = 0 := by
          have h := hP_marg j₀ (Set.Iic 0) (measurableSet_Iic_real 0)
          rw [pareto1_Iic] at h; simpa [paretoCDF] using h
        exact le_antisymm (le_trans (P.prob_mono hA_m hB_m hsub) hB0.le) (P.prob_nonneg _)
      rw [hprob0, zero_pow (by omega : n ≠ 0)]
  refine ⟨hAff, ⟨hP_cont, ?_⟩⟩
  obtain ⟨a, b, ha, hconv⟩ := hAff
  refine ⟨a, b, ha, fun x hx => (hconv x hx).congr fun n => ?_⟩
  have hE_m : MeasurableSet {X : Fin n → Fin d → ℝ | ∀ i j, (X i j - b n j) / a n j ≤ x j} := by
    have : {X : Fin n → Fin d → ℝ | ∀ i j, (X i j - b n j) / a n j ≤ x j} =
        ⋂ i : Fin n, ⋂ j : Fin d, (fun X : Fin n → Fin d → ℝ => (X i j - b n j) / a n j) ⁻¹' Set.Iic (x j) := by
      ext X; simp
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    exact (measurable_div_const_real (measurable_sub_real ((measurable_pi_apply j).comp (measurable_pi_apply i)) measurable_const) _)
      (measurableSet_Iic_real _)
  exact (hP_std.iidSubProb n _ hE_m).symm

/-- **Convergent Null Theorem (`ε = 0`):** whenever `η r → 0`, `Q_eta η` lies in `InStrictHuslerReissDomain`
(with `Γ = isoVariogram d`)! -/
theorem Q_eta_convergent_in_strictHR {d : ℕ} (hd : 2 ≤ d)
    {η : ℝ → ℝ} (hη_m : Measurable η) (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1)
    (hlim : Tendsto η atTop (𝓝 0)) :
    InStrictHuslerReissDomain (Q_eta hd η hη_m hη0 hη1) := by
  have htail := Q_eta_convergent_tail hd hη_m hη0 hη1 le_rfl zero_le_one hlim
  have hL : ∀ z : Fin d → ℝ, (∀ j, 0 < z j) →
      Tendsto (fun t : ℝ => t * (Q_eta hd η hη_m hη0 hη1).prob {v | ∃ j : Fin d, t * z j < v j})
        atTop (𝓝 (huslerReissExponent (isoVariogram d) (isoVariogram_strict d).toVariogram z)) := fun z hz => by
    have h := htail z hz
    simp only [sub_zero, one_mul, zero_mul, add_zero, tailExp_nu0_eq_huslerReissExponent (by omega) hz] at h
    exact h
  have hMDA := pareto_in_MDA_of_tail_tendsto
    (Q_eta_marginal_pareto1 hd η hη_m hη0 hη1)
    (Q_eta_hasContinuousMargins hd η hη_m hη0 hη1)
    (Q_eta_standardized_eq hd η hη_m hη0 hη1) hL
  exact ⟨Q_eta_hasContinuousMargins hd η hη_m hη0 hη1, isoVariogram d, isoVariogram_strict d, hMDA.1, hMDA.2⟩

/-- **Convergent Alternative Theorem (`0 < ε ≤ 1`):** whenever `η r → ε ∈ (0, 1]`, `Q_eta η` lies in
BOTH `InAffineMDA` and `InStandardizedMDA` of the genuine non-degenerate max-stable distribution `G_ε`
(with unit Fréchet marginals), YET lies OUTSIDE both `InHuslerReissDomain` and `InHuslerReissDomainStd`! -/
theorem Q_eta_convergent_in_MDA_not_HR {d : ℕ} (hd : 2 ≤ d)
    {η : ℝ → ℝ} (hη_m : Measurable η) (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hlim : Tendsto η atTop (𝓝 ε)) :
    let G : (Fin d → ℝ) → ℝ := fun z => by
      classical exact if ∀ j, 0 < z j then rexp (-((1 - ε) * tailExp (nu0 d) z + ε * tailExp (nu1 hd) z)) else 0
    Continuous G ∧
    InAffineMDA (Q_eta hd η hη_m hη0 hη1) G ∧
    InStandardizedMDA (Q_eta hd η hη_m hη0 hη1) G ∧
    (∀ k : ℕ, 1 ≤ k → ∀ z : Fin d → ℝ, (G (fun j => (k : ℝ) * z j)) ^ k = G z) ∧
    (∀ (j : Fin d) (y : ℝ), 0 < y → Tendsto (fun M : ℝ => G (margVec j y M)) atTop (𝓝 (rexp (-1 / y)))) ∧
    ¬ InHuslerReissDomain (Q_eta hd η hη_m hη0 hη1) ∧
    ¬ InHuslerReissDomainStd (Q_eta hd η hη_m hη0 hη1) := by
  classical
  intro G
  let L : (Fin d → ℝ) → ℝ := fun z => (1 - ε) * tailExp (nu0 d) z + ε * tailExp (nu1 hd) z
  have htail := Q_eta_convergent_tail hd hη_m hη0 hη1 hε0.le hε1 hlim
  have hMDA := pareto_in_MDA_of_tail_tendsto
    (Q_eta_marginal_pareto1 hd η hη_m hη0 hη1)
    (Q_eta_hasContinuousMargins hd η hη_m hη0 hη1)
    (Q_eta_standardized_eq hd η hη_m hη0 hη1) htail
  have hL_hom : ∀ c : ℝ, 0 < c → ∀ z : Fin d → ℝ, (∀ j, 0 < z j) → L (fun j => c * z j) = L z / c :=
    fun c hc z hz => by
      simp only [L, tailExp_hom (by omega) (nu0_marginal d) hc hz, tailExp_hom (by omega) (nu1_marginal hd) hc hz]
      ring
  have hmax_stable : ∀ k : ℕ, 1 ≤ k → ∀ z : Fin d → ℝ, (G (fun j => (k : ℝ) * z j)) ^ k = G z := by
    intro k hk z
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    by_cases hz : ∀ j : Fin d, 0 < z j
    · have hkz : ∀ j : Fin d, 0 < (k : ℝ) * z j := fun j => mul_pos hk_pos (hz j)
      simp only [G, if_pos hz, if_pos hkz, rexp_pow_nat]
      congr 1
      have := hL_hom (k : ℝ) hk_pos z hz
      simp only [L] at this
      rw [this]; field_simp [hk_pos.ne']
    · have hnkz : ¬ ∀ j : Fin d, 0 < (k : ℝ) * z j := fun h => hz fun j => (pos_iff_pos_of_mul_pos (h j)).mp hk_pos
      simp only [G, if_neg hz, if_neg hnkz, zero_pow (by omega : k ≠ 0)]
  have hmarg_frechet : ∀ (j : Fin d) (y : ℝ), 0 < y →
      Tendsto (fun M : ℝ => G (margVec j y M)) atTop (𝓝 (rexp (-1 / y))) := by
    intro j y hy
    have hV0_m : Tendsto (fun M : ℝ => tailExp (nu0 d) (margVec j y M)) atTop (𝓝 (1 / y)) := by
      refine (huslerReissExponent_marginal_tendsto (isoVariogram_strict d).toVariogram j hy).congr' ?_
      filter_upwards [eventually_gt_atTop y] with M hM
      exact (tailExp_nu0_eq_huslerReissExponent (by omega) (margVec_pos_inj j hy hM).1).symm
    have hV1_m : Tendsto (fun M : ℝ => tailExp (nu1 hd) (margVec j y M)) atTop (𝓝 (1 / y)) := by
      -- Squeeze 1 / y ≤ tailExp (nu1 hd) (margVec j y M) ≤ 1 / y + d / M!
      have hhi : Tendsto (fun M : ℝ => 1 / y + (d : ℝ) / M) atTop (𝓝 (1 / y)) := by
        have h0 : Tendsto (fun M : ℝ => (d : ℝ) / M) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (d : ℝ)
        simpa using (tendsto_const_nhds (x := 1 / y)).add h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
      · filter_upwards [eventually_gt_atTop y] with M hM
        have hz_pos := (margVec_pos_inj j hy hM).1
        have hlo_t : ∀ t : ℝ, 0 < t →
            t * (pareto1.prod logNormal1).prob {q : ℝ × ℝ | t * y < q.1 * q.2} ≤
            t * tailProb (nu1 hd) t (margVec j y M) := fun t ht => by
          refine mul_le_mul_of_nonneg_left ?_ ht.le
          have hpm := (SubProbMeasure.prod_map pareto1 (nu1 hd) measurable_id (measurable_pi_apply j)).symm
          have hc := SubProbMeasure.prod_congr (μ₁ := pareto1.map id measurable_id) (μ₂ := pareto1)
            (fun _ _ => rfl) (nu1_marginal hd j)
          have hproj := (hpm.trans hc) {q : ℝ × ℝ | t * y < q.1 * q.2}
            (measurable_real_iff.mp (measurable_mul_real measurable_fst measurable_snd) _)
          change (pareto1.prod logNormal1).prob {q : ℝ × ℝ | t * y < q.1 * q.2} ≤ tailProb (nu1 hd) t (margVec j y M)
          rw [← hproj]
          exact (pareto1.prod (nu1 hd)).prob_mono
            (measurable_real_iff.mp (measurable_mul_real measurable_fst ((measurable_pi_apply j).comp measurable_snd)) _)
            (measurableSet_tailEvent t _)
            (fun p hp => ⟨j, by simpa [margVec] using hp⟩)
        exact le_of_tendsto_of_tendsto (pareto_prod_logNormal1_tail_tendsto hy)
          (tailProb_tendsto_tailExp (by omega) (nu1_marginal hd) hz_pos)
          (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht => hlo_t t ht)
      · filter_upwards [eventually_gt_atTop (max y 0)] with M hM
        have hMy : y < M := lt_of_le_of_lt (le_max_left _ _) hM
        have hM0 : 0 < M := lt_of_le_of_lt (le_max_right _ _) hM
        have hz_pos := (margVec_pos_inj j hy hMy).1
        refine le_trans (tailExp_le_sum (by omega) (nu1_marginal hd) hz_pos) ?_
        rw [← Finset.add_sum_erase Finset.univ (fun k : Fin d => 1 / margVec j y M k) (Finset.mem_univ j)]
        simp only [margVec, ↓reduceIte]
        have hsum_rest : ∑ k ∈ Finset.univ.erase j, 1 / (if k = j then y else M + (k.val : ℝ)) ≤ (d : ℝ) / M := by
          calc ∑ k ∈ Finset.univ.erase j, 1 / (if k = j then y else M + (k.val : ℝ))
              ≤ ∑ _k ∈ Finset.univ.erase j, (1 / M) := Finset.sum_le_sum fun k hk => by
                rw [if_neg (Finset.mem_erase.mp hk).1]
                exact one_div_le_one_div_of_le hM0 (by linarith [Nat.cast_nonneg (α := ℝ) k.val])
            _ = ((Finset.univ.erase j).card : ℝ) * (1 / M) := by simp
            _ ≤ (d : ℝ) * (1 / M) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast le_trans Finset.card_erase_le (by simp)
            _ = (d : ℝ) / M := by ring
        linarith
    have hL_m : Tendsto (fun M : ℝ => L (margVec j y M)) atTop (𝓝 (1 / y)) := by
      have h := (hV0_m.const_mul (1 - ε)).add (hV1_m.const_mul ε)
      have heq : (1 - ε) * (1 / y) + ε * (1 / y) = 1 / y := by ring
      rwa [heq] at h
    have hG_lim : Tendsto (fun M : ℝ => rexp (-(L (margVec j y M)))) atTop (𝓝 (rexp (-1 / y))) := by
      have h := rexp_continuous.continuousAt.tendsto.comp hL_m.neg
      simpa [neg_div] using h
    refine hG_lim.congr' ?_
    filter_upwards [eventually_gt_atTop y] with M hM
    simp only [G, if_pos (margVec_pos_inj j hy hM).1, L]
  -- Non-membership in D_HR ∪ D_HR^std via strict asymmetry of L = (1 - ε) V₀ + ε V₁!
  obtain ⟨c₁, hc₁, hc₁_bd⟩ := tailExp_nu1_biv_asym hd
  have hV0_sym : Tendsto (fun M : ℝ => tailExp (nu0 d) (bivVec hd 2 1 M) - tailExp (nu0 d) (bivVec hd 1 2 M))
      atTop (𝓝 0) := by
    have ht1 := huslerReissExponent_biv_tendsto hd (isoVariogram_strict d).toVariogram two_pos one_pos
    have ht2 := huslerReissExponent_biv_tendsto hd (isoVariogram_strict d).toVariogram one_pos two_pos
    have h0 : Tendsto (fun M : ℝ => huslerReissExponent (isoVariogram d) (isoVariogram_strict d).toVariogram (bivVec hd 2 1 M) -
        huslerReissExponent (isoVariogram d) (isoVariogram_strict d).toVariogram (bivVec hd 1 2 M)) atTop (𝓝 0) := by
      have h := ht1.sub ht2
      have hzero : ∀ x y : ℝ, (1 / 2 * x + 1 / 1 * y) - (1 / 1 * y + 1 / 2 * x) = 0 := fun _ _ => by ring
      rwa [hzero] at h
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with M hM
    rw [tailExp_nu0_eq_huslerReissExponent (by omega)
        (bivVec_pos_inj hd two_pos one_pos (by norm_num) (by rw [max_eq_left (by norm_num)]; exact hM)).1,
      tailExp_nu0_eq_huslerReissExponent (by omega)
        (bivVec_pos_inj hd one_pos two_pos (by norm_num) (by rw [max_eq_right (by norm_num)]; exact hM)).1]
  have hasym : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ M : ℝ in atTop, c₀ ≤ L (bivVec hd 2 1 M) - L (bivVec hd 1 2 M) := by
    refine ⟨ε * c₁ / 4, by positivity, ?_⟩
    filter_upwards [eventually_gt_atTop (max 1 (2 * (d : ℝ) / c₁)),
      (tendsto_order.mp hV0_sym).1 (-(ε * c₁ / 4)) (by linarith [mul_pos hε0 hc₁])] with M hM hV0_M
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hM.le)
    have hM_gt : 2 * (d : ℝ) / c₁ < M := lt_of_le_of_lt (le_max_right _ _) hM
    have hdM : (d : ℝ) / M < c₁ / 2 := by
      rw [div_lt_iff₀ hM_pos]
      have := (div_lt_iff₀ hc₁).mp hM_gt
      linarith
    have hV1_ge : c₁ / 2 ≤ tailExp (nu1 hd) (bivVec hd 2 1 M) - tailExp (nu1 hd) (bivVec hd 1 2 M) := by
      linarith [hc₁_bd M hM_pos]
    have hL_diff : L (bivVec hd 2 1 M) - L (bivVec hd 1 2 M) =
        (1 - ε) * (tailExp (nu0 d) (bivVec hd 2 1 M) - tailExp (nu0 d) (bivVec hd 1 2 M)) +
        ε * (tailExp (nu1 hd) (bivVec hd 2 1 M) - tailExp (nu1 hd) (bivVec hd 1 2 M)) := by simp only [L]; ring
    rw [hL_diff]
    have h1 : -(ε * c₁ / 4) ≤ (1 - ε) * (tailExp (nu0 d) (bivVec hd 2 1 M) - tailExp (nu0 d) (bivVec hd 1 2 M)) := by
      by_cases hsign : 0 ≤ tailExp (nu0 d) (bivVec hd 2 1 M) - tailExp (nu0 d) (bivVec hd 1 2 M)
      · exact le_trans (by linarith [mul_pos hε0 hc₁]) (mul_nonneg (sub_nonneg.mpr hε1) hsign)
      · push_neg at hsign
        have hle := mul_le_mul_of_nonpos_right (by linarith : 1 - ε ≤ 1) hsign.le
        linarith
    have h2 : ε * (c₁ / 2) ≤ ε * (tailExp (nu1 hd) (bivVec hd 2 1 M) - tailExp (nu1 hd) (bivVec hd 1 2 M)) :=
      mul_le_mul_of_nonneg_left hV1_ge hε0.le
    linarith
  have hL_anti : ∀ z w : Fin d → ℝ, (∀ j, 0 < z j) → (∀ j, z j ≤ w j) → L w ≤ L z :=
    fun z w hz hzw => add_le_add
      (mul_le_mul_of_nonneg_left (tailExp_antitone (by omega) (nu0_marginal d) hz hzw) (by linarith))
      (mul_le_mul_of_nonneg_left (tailExp_antitone (by omega) (nu1_marginal hd) hz hzw) hε0.le)
  have hL_ge_coord : ∀ z : Fin d → ℝ, (∀ j, 0 < z j) → ∀ j : Fin d, 1 / z j ≤ L z :=
    fun z hz j => by
      have h0 := tailExp_ge_inv_coord (by omega) (nu0_marginal d) hz j
      have h1 := tailExp_ge_inv_coord (by omega) (nu1_marginal hd) hz j
      dsimp only [L]
      nlinarith
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : ∀ j : Fin d, 0 < z j
    · -- Interior `(0, ∞)^d`: `L` is continuous at `z` by antitonicity + homogeneity, and `G = rexp ∘ (-L)` near `z`.
      have hLz_nn : 0 ≤ L z := add_nonneg
        (mul_nonneg (by linarith) (tailExp_nonneg (by omega) (nu0_marginal d) hz))
        (mul_nonneg hε0.le (tailExp_nonneg (by omega) (nu1_marginal hd) hz))
      have hL_contAt : ContinuousAt L z := by
        rw [ContinuousAt, Metric.tendsto_nhds]
        intro γ hγ
        let δ : ℝ := min (1 / 2) (γ / (2 * (L z + 1)))
        have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hγ (by linarith))
        have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
        have hδ_bd : δ ≤ γ / (2 * (L z + 1)) := min_le_right _ _
        have hev : ∀ᶠ w in 𝓝 z, ∀ j : Fin d, (1 - δ) * z j < w j ∧ w j < (1 + δ) * z j := by
          rw [Filter.eventually_all]
          intro j
          have hlo : (1 - δ) * z j < z j := by nlinarith [hz j]
          have hhi : z j < (1 + δ) * z j := by nlinarith [hz j]
          exact ((continuous_apply j).continuousAt.tendsto)
            (isOpen_Ioo.mem_nhds ⟨hlo, hhi⟩)
        filter_upwards [hev] with w hw
        have h1m : 0 < 1 - δ := by linarith
        have h1p : 0 < 1 + δ := by linarith
        have hw_pos : ∀ j, 0 < w j := fun j => lt_trans (mul_pos h1m (hz j)) (hw j).1
        have hlo_L : L z / (1 + δ) ≤ L w := by
          rw [← hL_hom (1 + δ) h1p z hz]
          exact hL_anti w (fun j => (1 + δ) * z j) hw_pos (fun j => (hw j).2.le)
        have hhi_L : L w ≤ L z / (1 - δ) := by
          rw [← hL_hom (1 - δ) h1m z hz]
          exact hL_anti (fun j => (1 - δ) * z j) w (fun j => mul_pos h1m (hz j)) (fun j => (hw j).1.le)
        have hdiff1 : L z / (1 - δ) - L z ≤ 2 * δ * L z := by
          rw [sub_le_iff_le_add, div_le_iff₀ h1m]
          have h1 : 0 ≤ δ * (1 - 2 * δ) * L z :=
            mul_nonneg (mul_nonneg hδ_pos.le (by linarith : 0 ≤ 1 - 2 * δ)) hLz_nn
          nlinarith
        have hdiff2 : L z - L z / (1 + δ) ≤ 2 * δ * L z := by
          have : L z / (1 + δ) ≥ L z - 2 * δ * L z := by
            rw [ge_iff_le, le_div_iff₀ h1p]
            have h1 : 0 ≤ δ * L z := mul_nonneg hδ_pos.le hLz_nn
            have h2 : 0 ≤ δ * δ * L z := mul_nonneg (mul_nonneg hδ_pos.le hδ_pos.le) hLz_nn
            nlinarith
          linarith
        have h2δL : 2 * δ * L z < γ := by
          have h1 : δ * (2 * (L z + 1)) ≤ γ := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (L z + 1))).mp hδ_bd
          nlinarith
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      have hpos_ev : ∀ᶠ w in 𝓝 z, ∀ j : Fin d, 0 < w j := by
        rw [Filter.eventually_all]
        intro j
        exact ((continuous_apply j).continuousAt.tendsto) (isOpen_Ioi.mem_nhds (hz j))
      have hrexp_cont : ContinuousAt (fun w => rexp (-(L w))) z :=
        rexp_continuous.continuousAt.comp hL_contAt.neg
      refine hrexp_cont.congr ?_
      filter_upwards [hpos_ev] with w hw
      simp only [G, if_pos hw, L]
    · -- Boundary / exterior `¬ ∀ j, 0 < z j`: `G z = 0` and `0 ≤ G w ≤ rexp (-1 / w j₀) < w j₀ < γ`.
      push_neg at hz
      obtain ⟨j₀, hj₀⟩ := hz
      have hGz : G z = 0 := by
        have hnot : ¬ ∀ j : Fin d, 0 < z j := fun h => not_lt.mpr hj₀ (h j₀)
        simp only [G, if_neg hnot]
      rw [ContinuousAt, hGz, Metric.tendsto_nhds]
      intro γ hγ
      have hev : ∀ᶠ w in 𝓝 z, w j₀ < γ :=
        ((continuous_apply j₀).continuousAt.tendsto)
          (isOpen_Iio.mem_nhds (show z j₀ < γ by linarith))
      filter_upwards [hev] with w hw
      rw [Real.dist_eq, sub_zero]
      by_cases hw_pos : ∀ j : Fin d, 0 < w j
      · have hwj₀_pos : 0 < w j₀ := hw_pos j₀
        have hLw_ge : 1 / w j₀ ≤ L w := hL_ge_coord w hw_pos j₀
        have hGw_eq : G w = rexp (-(L w)) := by simp only [G, if_pos hw_pos, L]
        have hGw_pos : 0 < G w := by rw [hGw_eq]; exact rexp_pos _
        have hGw_le : G w ≤ rexp (-(1 / w j₀)) := by
          rw [hGw_eq]
          exact rexp_strictMono.monotone (neg_le_neg hLw_ge)
        have hexp_lt : rexp (-(1 / w j₀)) < w j₀ := by
          rw [rexp_neg]
          have h1 : 1 / w j₀ < rexp (1 / w j₀) := by linarith [one_add_le_rexp (1 / w j₀)]
          have hinv := inv_strictAnti₀ (div_pos one_pos hwj₀_pos) h1
          simpa [one_div] using hinv
        rw [abs_of_pos hGw_pos]
        linarith
      · have hGw0 : G w = 0 := by simp only [G, if_neg hw_pos]
        rw [hGw0, abs_zero]
        exact hγ
  have hnot := pareto_not_HR_of_biv_asym hd
    (Q_eta_marginal_pareto1 hd η hη_m hη0 hη1)
    (Q_eta_hasContinuousMargins hd η hη_m hη0 hη1)
    (Q_eta_standardized_eq hd η hη_m hη0 hη1)
    tendsto_id (fun z hz => (htail z hz).comp tendsto_natCast_atTop_atTop) hL_hom hasym
  exact ⟨hG_cont, hMDA.1, hMDA.2, hmax_stable, hmarg_frechet, hnot.1, hnot.2⟩

/-- **Oscillating Alternative Theorem:** if `η = 1` on radial windows `[S k, R k)` with `1 ≤ S k`,
`1 ≤ R k`, and along diverging `m k → ∞` we have `S k / m k → 0` and `m k / R k → 0`, then
`Q_eta η` lies OUTSIDE both `InHuslerReissDomain` and `InHuslerReissDomainStd`! -/
theorem Q_eta_oscillating_not_HR {d : ℕ} (hd : 2 ≤ d)
    {η : ℝ → ℝ} (hη_m : Measurable η) (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1)
    {S R : ℕ → ℝ} {m : ℕ → ℕ}
    (hS1 : ∀ k, 1 ≤ S k) (hR1 : ∀ k, 1 ≤ R k)
    (hm : Tendsto m atTop atTop)
    (hSm : Tendsto (fun k : ℕ => S k / (m k : ℝ)) atTop (𝓝 0))
    (hmR : Tendsto (fun k : ℕ => (m k : ℝ) / R k) atTop (𝓝 0))
    (hwin : ∀ k : ℕ, ∀ r : ℝ, S k ≤ r → r < R k → η r = 1) :
    ¬ InHuslerReissDomain (Q_eta hd η hη_m hη0 hη1) ∧
    ¬ InHuslerReissDomainStd (Q_eta hd η hη_m hη0 hη1) := by
  -- Show (m k : ℝ) * (Q_eta η) {∃ j, (m k : ℝ) * z j < v j} → tailExp (nu1 hd) z!
  have hQ_lim : ∀ z : Fin d → ℝ, (∀ j, 0 < z j) →
      Tendsto (fun k : ℕ => (m k : ℝ) * (Q_eta hd η hη_m hη0 hη1).prob {v | ∃ j : Fin d, (m k : ℝ) * z j < v j})
        atTop (𝓝 (tailExp (nu1 hd) z)) := by
    refine Q_eta_tail_of_P_eta_tail hd (tendsto_natCast_atTop_atTop.comp hm) ?_
      (fun c hc z hz => tailExp_hom (by omega) (nu1_marginal hd) hc hz)
    intro z hz
    rw [Metric.tendsto_nhds]
    intro γ hγ
    let S_z : ℝ := ∑ j : Fin d, 1 / z j
    have hSz_pos : 0 < S_z := by
      have h0 : 0 < 1 / z ⟨0, by omega⟩ := div_pos one_pos (hz ⟨0, by omega⟩)
      exact lt_of_lt_of_le h0 (Finset.single_le_sum (f := fun j : Fin d => 1 / z j)
        (fun j _ => div_nonneg zero_le_one (hz j).le) (Finset.mem_univ (⟨0, by omega⟩ : Fin d)))
    have htail_lim : Tendsto (fun R_c : ℝ => S_z * (normalCDF (-(R_c - 1)) + (1 - normalCDF (R_c - 1)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R_c : ℝ => normalCDF (-(R_c - 1))) atTop (𝓝 0) :=
        normalCDF_tendsto_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_add tendsto_const_nhds))
      have h2 : Tendsto (fun R_c : ℝ => 1 - normalCDF (R_c - 1)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (normalCDF_tendsto_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds))
      simpa using (h1.add h2).const_mul S_z
    obtain ⟨Rc₀, hRc₀⟩ := eventually_atTop.mp ((tendsto_order.mp htail_lim).2 (γ / 5) (by linarith))
    let Rc : ℝ := max Rc₀ 2
    have hRc2 : 2 ≤ Rc := le_max_right _ _
    have hRc_err : S_z * (normalCDF (-(Rc - 1)) + (1 - normalCDF (Rc - 1))) < γ / 5 := hRc₀ Rc (le_max_left _ _)
    let zmin : ℝ := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ z
    have hzmin_pos : 0 < zmin := (Finset.lt_inf'_iff _).mpr fun j _ => hz j
    have hV1_lim := (tailProb_tendsto_tailExp (by omega) (nu1_marginal hd) hz).comp (tendsto_natCast_atTop_atTop.comp hm)
    filter_upwards [(tendsto_atTop.mp hm) 1,
      (tendsto_order.mp hSm).2 (zmin / rexp (Rc + 1 / 2)) (div_pos hzmin_pos (rexp_pos _)),
      (tendsto_order.mp hmR).2 (γ / 5) (by linarith),
      Metric.tendsto_nhds.mp hV1_lim (γ / 5) (by linarith)] with k hmk hSm_k hmR_k hV1_k
    have hmk_pos : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hSk_pos : 0 < S k := lt_of_lt_of_le one_pos (hS1 k)
    have hRA : ∀ j : Fin d, Rc + 1 ≤ rlog (((m k : ℝ) / S k) * z j) + 1 / 2 := fun j => by
      have h1 : S k / (m k : ℝ) < zmin / rexp (Rc + 1 / 2) := hSm_k
      have h2 : rexp (Rc + 1 / 2) < ((m k : ℝ) / S k) * zmin := by
        have hcross := (div_lt_div_iff₀ hmk_pos (rexp_pos (Rc + 1 / 2))).mp h1
        have h3 := (lt_div_iff₀ hSk_pos).mpr (by linarith : rexp (Rc + 1 / 2) * S k < (m k : ℝ) * zmin)
        have heq : (m k : ℝ) * zmin / S k = ((m k : ℝ) / S k) * zmin := by ring
        linarith
      have h3 : ((m k : ℝ) / S k) * zmin ≤ ((m k : ℝ) / S k) * z j :=
        mul_le_mul_of_nonneg_left (Finset.inf'_le z (Finset.mem_univ j)) (by positivity)
      have h4 : Rc + 1 / 2 ≤ rlog (((m k : ℝ) / S k) * z j) := by
        rw [← rlog_rexp (Rc + 1 / 2)]
        exact rlog_strictMonoOn.monotoneOn (rexp_pos _) (mul_pos (div_pos hmk_pos hSk_pos) (hz j)) (le_trans h2.le h3)
      linarith
    classical
    let E : Set (ℝ × (Fin d → ℝ)) := {p | ∃ j : Fin d, (m k : ℝ) * z j < p.1 * p.2 j}
    have hE_m : MeasurableSet E := measurableSet_tailEvent (m k : ℝ) z
    let wL : ℝ → ℝ := fun r => if r ∈ Set.Iio (S k) then (1 : ℝ) else 0
    let wH : ℝ → ℝ := fun r => if r ∈ Set.Ici (R k) then (1 : ℝ) else 0
    have hwL_m : Measurable wL := measurable_ite_real (measurableSet_Iio_real (S k)) measurable_const measurable_const
    have hwH_m : Measurable wH := measurable_ite_real (measurableSet_Ici_real (R k)) measurable_const measurable_const
    have hwL_0 : ∀ r, 0 ≤ wL r := fun _ => by simp only [wL]; split_ifs <;> norm_num
    have hwL_1 : ∀ r, wL r ≤ 1 := fun _ => by simp only [wL]; split_ifs <;> norm_num
    have hwH_0 : ∀ r, 0 ≤ wH r := fun _ => by simp only [wH]; split_ifs <;> norm_num
    have hwH_1 : ∀ r, wH r ≤ 1 := fun _ => by simp only [wH]; split_ifs <;> norm_num
    have hlow0 : (m k : ℝ) * ((pareto1.withDensity wL hwL_m hwL_0 hwL_1).prod (nu0 d)).prob E ≤ γ / 5 :=
      le_trans (low_r_tail_le (nu0_marginal d) hSk_pos hmk_pos hRc2 hz hRA) hRc_err.le
    have hlow1 : (m k : ℝ) * ((pareto1.withDensity wL hwL_m hwL_0 hwL_1).prod (nu1 hd)).prob E ≤ γ / 5 :=
      le_trans (low_r_tail_le (nu1_marginal hd) hSk_pos hmk_pos hRc2 hz hRA) hRc_err.le
    have hhi0 : (m k : ℝ) * ((pareto1.withDensity wH hwH_m hwH_0 hwH_1).prod (nu0 d)).prob E ≤ γ / 5 :=
      le_trans (high_r_tail_le (nu0 d) (hR1 k) hmk_pos hE_m) hmR_k.le
    have hhi1 : (m k : ℝ) * ((pareto1.withDensity wH hwH_m hwH_0 hwH_1).prod (nu1 hd)).prob E ≤ γ / 5 :=
      le_trans (high_r_tail_le (nu1 hd) (hR1 k) hmk_pos hE_m) hmR_k.le
    have hw1m_m : Measurable (fun r => 1 - η r) := measurable_sub_real measurable_const hη_m
    have hw1m_0 : ∀ r, 0 ≤ (fun r => 1 - η r) r := fun r => sub_nonneg.mpr (hη1 r)
    have hw1m_1 : ∀ r, (fun r => 1 - η r) r ≤ 1 := fun r => by dsimp only; linarith [hη0 r]
    -- Bound (m k) * ((pareto1.withDensity (1 - η)).prod ν).prob E ≤ 2 * γ / 5 for any ν with low/high bounds!
    have hrem_any : ∀ (ν : SubProbMeasure (Fin d → ℝ)), ν.prob Set.univ = 1 →
        (m k : ℝ) * ((pareto1.withDensity wL hwL_m hwL_0 hwL_1).prod ν).prob E ≤ γ / 5 →
        (m k : ℝ) * ((pareto1.withDensity wH hwH_m hwH_0 hwH_1).prod ν).prob E ≤ γ / 5 →
        (m k : ℝ) * ((pareto1.withDensity (fun r => 1 - η r) hw1m_m hw1m_0 hw1m_1).prod ν).prob E ≤ 2 * γ / 5 := by
      intro ν hν_u hlow_ν hhi_ν
      let wl := fun r => if r ∈ Set.Iio (S k) then 1 - η r else 0
      let wh := fun r => if r ∈ Set.Ici (S k) then 1 - η r else 0
      have hwl_m : Measurable wl := measurable_ite_real (measurableSet_Iio_real (S k)) hw1m_m measurable_const
      have hwh_m : Measurable wh := measurable_ite_real (measurableSet_Ici_real (S k)) hw1m_m measurable_const
      have hwl_0 : ∀ r, 0 ≤ wl r := fun r => by simp only [wl]; split_ifs <;> [exact sub_nonneg.mpr (hη1 r); exact le_rfl]
      have hwl_1 : ∀ r, wl r ≤ 1 := fun r => by simp only [wl]; split_ifs <;> [linarith [hη0 r]; exact zero_le_one]
      have hwh_0 : ∀ r, 0 ≤ wh r := fun r => by simp only [wh]; split_ifs <;> [exact sub_nonneg.mpr (hη1 r); exact le_rfl]
      have hwh_1 : ∀ r, wh r ≤ 1 := fun r => by simp only [wh]; split_ifs <;> [linarith [hη0 r]; exact zero_le_one]
      have hsw : (pareto1.withDensity wl hwl_m hwl_0 hwl_1).prob Set.univ +
          (pareto1.withDensity wh hwh_m hwh_0 hwh_1).prob Set.univ ≤ 1 :=
        pareto1.withDensity_add_prob_univ_le hwl_m hwh_m hwl_0 hwl_1 hwh_0 hwh_1 fun r => by
          simp only [wl, wh, Set.mem_Iio, Set.mem_Ici]
          rcases lt_or_ge r (S k) with h | h <;> simp [h, not_lt.mpr, not_le.mpr] <;> linarith [hη0 r]
      have hsw_p : ((pareto1.withDensity wl hwl_m hwl_0 hwl_1).prod ν).prob Set.univ +
          ((pareto1.withDensity wh hwh_m hwh_0 hwh_1).prod ν).prob Set.univ ≤ 1 := by
        rw [SubProbMeasure.prod_univ, SubProbMeasure.prod_univ, hν_u, mul_one, mul_one]; exact hsw
      have hsp : ((pareto1.withDensity (fun r => 1 - η r) hw1m_m hw1m_0 hw1m_1).prod ν).prob E =
          ((pareto1.withDensity wl hwl_m hwl_0 hwl_1).prod ν).prob E +
          ((pareto1.withDensity wh hwh_m hwh_0 hwh_1).prod ν).prob E := by
        have hwd := (pareto1.withDensity_add hwl_m hwh_m hwl_0 hwl_1 hwh_0 hwh_1 (fun r => by
          simp only [wl, wh, Set.mem_Iio, Set.mem_Ici]
          rcases lt_or_ge r (S k) with h | h <;> simp [h, not_lt.mpr, not_le.mpr] <;> linarith [hη0 r]) hsw).trans
          (pareto1.withDensity_congr _ hw1m_m _ _ hw1m_0 hw1m_1 fun r => by
            simp only [wl, wh, Set.mem_Iio, Set.mem_Ici]
            rcases lt_or_ge r (S k) with h | h <;> simp [h, not_lt.mpr, not_le.mpr])
        exact ((SubProbMeasure.prod_congr hwd.symm (fun _ _ => rfl : SubProbEq ν ν)).trans
          (SubProbMeasure.add_prod _ _ ν hsw hsw_p)) E hE_m
      have hle_l := pareto1.withDensity_prod_le ν hwl_m hwL_m hwl_0 hwl_1 hwL_0 hwL_1 (fun r => by
        simp only [wl, wL]; split_ifs <;> [linarith [hη0 r]; exact le_rfl]) hE_m
      have hle_h := pareto1.withDensity_prod_le ν hwh_m hwH_m hwh_0 hwh_1 hwH_0 hwH_1 (fun r => by
        simp only [wh, wH, Set.mem_Ici]
        split_ifs with h1 h2
        · linarith [hη0 r]
        · push_neg at h2; rw [hwin k r h1 h2, sub_self]
        · exact zero_le_one
        · exact le_rfl) hE_m
      rw [hsp, mul_add]
      have h1 := le_trans (mul_le_mul_of_nonneg_left hle_l hmk_pos.le) hlow_ν
      have h2 := le_trans (mul_le_mul_of_nonneg_left hle_h hmk_pos.le) hhi_ν
      linarith
    have h0_le : (m k : ℝ) * ((pareto1.withDensity (fun r => 1 - η r) hw1m_m hw1m_0 hw1m_1).prod (nu0 d)).prob E ≤ 2 * γ / 5 :=
      hrem_any (nu0 d) (nu0_univ d) hlow0 hhi0
    -- Bound |m_k * ((pareto1.withDensity η).prod (nu1 hd)).prob E - m_k * tailProb (nu1 hd) m_k z| ≤ 2 * γ / 5!
    have h1_close : (m k : ℝ) * tailProb (nu1 hd) (m k : ℝ) z - 2 * γ / 5 ≤
        (m k : ℝ) * ((pareto1.withDensity η hη_m hη0 hη1).prod (nu1 hd)).prob E ∧
        (m k : ℝ) * ((pareto1.withDensity η hη_m hη0 hη1).prod (nu1 hd)).prob E ≤
        (m k : ℝ) * tailProb (nu1 hd) (m k : ℝ) z := by
      have hle_top : ((pareto1.withDensity η hη_m hη0 hη1).prod (nu1 hd)).prob E ≤ tailProb (nu1 hd) (m k : ℝ) z := by
        have h1 := pareto1.withDensity_prod_le (nu1 hd) hη_m measurable_const hη0 hη1 (fun _ => zero_le_one)
          (fun _ => le_rfl) hη1 hE_m
        have h2 := SubProbMeasure.prod_congr pareto1.withDensity_one (fun _ _ => rfl : SubProbEq (nu1 hd) (nu1 hd)) E hE_m
        rwa [h2] at h1
      refine ⟨?_, mul_le_mul_of_nonneg_left hle_top hmk_pos.le⟩
      have hcompl_1 : tailProb (nu1 hd) (m k : ℝ) z =
          ((pareto1.withDensity (fun r => 1 - η r) hw1m_m hw1m_0 hw1m_1).prod (nu1 hd)).prob E +
          ((pareto1.withDensity η hη_m hη0 hη1).prod (nu1 hd)).prob E := by
        have hsw : (pareto1.withDensity (fun r => 1 - η r) hw1m_m hw1m_0 hw1m_1).prob Set.univ +
            (pareto1.withDensity η hη_m hη0 hη1).prob Set.univ ≤ 1 :=
          pareto1.withDensity_add_prob_univ_le hw1m_m hη_m hw1m_0 hw1m_1 hη0 hη1 fun r => by linarith
        have hsw_p : ((pareto1.withDensity (fun r => 1 - η r) hw1m_m hw1m_0 hw1m_1).prod (nu1 hd)).prob Set.univ +
            ((pareto1.withDensity η hη_m hη0 hη1).prod (nu1 hd)).prob Set.univ ≤ 1 := by
          rw [SubProbMeasure.prod_univ, SubProbMeasure.prod_univ, nu1_univ, mul_one, mul_one]; exact hsw
        have hwd := (pareto1.withDensity_add hw1m_m hη_m hw1m_0 hw1m_1 hη0 hη1
          (fun r => by linarith) hsw).trans
          ((pareto1.withDensity_congr _ measurable_const _ _ (fun _ => zero_le_one) (fun _ => le_rfl)
            (fun r => by ring)).trans pareto1.withDensity_one)
        exact ((SubProbMeasure.prod_congr hwd.symm (fun _ _ => rfl : SubProbEq (nu1 hd) (nu1 hd))).trans
          (SubProbMeasure.add_prod _ _ (nu1 hd) hsw hsw_p)) E hE_m
      have hrem_le := hrem_any (nu1 hd) (nu1_univ hd) hlow1 hhi1
      have hmul_c := congrArg ((m k : ℝ) * ·) hcompl_1
      dsimp only at hmul_c
      rw [mul_add] at hmul_c
      linarith
    have hP_eq : (m k : ℝ) * (P_eta hd η hη_m hη0 hη1).prob {v | ∃ j : Fin d, (m k : ℝ) * z j < v j} =
        (m k : ℝ) * ((pareto1.withDensity (fun r => 1 - η r) hw1m_m hw1m_0 hw1m_1).prod (nu0 d)).prob E +
        (m k : ℝ) * ((pareto1.withDensity η hη_m hη0 hη1).prod (nu1 hd)).prob E := by
      change (m k : ℝ) * (((pareto1.withDensity (fun r => 1 - η r) hw1m_m hw1m_0 hw1m_1).prod (nu0 d)).prob E +
        ((pareto1.withDensity η hη_m hη0 hη1).prod (nu1 hd)).prob E) = _
      rw [mul_add]
    have h0_nn : 0 ≤ (m k : ℝ) * ((pareto1.withDensity (fun r => 1 - η r) hw1m_m hw1m_0 hw1m_1).prod (nu0 d)).prob E :=
      mul_nonneg hmk_pos.le (((pareto1.withDensity (fun r => 1 - η r) hw1m_m hw1m_0 hw1m_1).prod (nu0 d)).prob_nonneg E)
    have hV1_abs := abs_lt.mp (by simpa [Real.dist_eq] using hV1_k)
    dsimp only [Function.comp_apply]
    rw [Real.dist_eq, hP_eq, abs_lt]
    exact ⟨by linarith [h1_close.1], by linarith [h1_close.2]⟩
  -- Deduce non-membership via strict asymmetry of tailExp (nu1 hd)!
  obtain ⟨c₁, hc₁, hc₁_bd⟩ := tailExp_nu1_biv_asym hd
  have hasym : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ M : ℝ in atTop,
      c₀ ≤ tailExp (nu1 hd) (bivVec hd 2 1 M) - tailExp (nu1 hd) (bivVec hd 1 2 M) := by
    refine ⟨c₁ / 2, by linarith, ?_⟩
    filter_upwards [eventually_gt_atTop (max 1 (2 * (d : ℝ) / c₁))] with M hM
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hM.le)
    have hM_gt : 2 * (d : ℝ) / c₁ < M := lt_of_le_of_lt (le_max_right _ _) hM
    have hdM : (d : ℝ) / M < c₁ / 2 := by
      rw [div_lt_iff₀ hM_pos]; have := (div_lt_iff₀ hc₁).mp hM_gt; linarith
    linarith [hc₁_bd M hM_pos]
  exact pareto_not_HR_of_biv_asym hd
    (Q_eta_marginal_pareto1 hd η hη_m hη0 hη1)
    (Q_eta_hasContinuousMargins hd η hη_m hη0 hη1)
    (Q_eta_standardized_eq hd η hη_m hη0 hη1)
    hm hQ_lim (fun c hc z hz => tailExp_hom (by omega) (nu1_marginal hd) hc hz) hasym

end QEtaEngine

/-! ### Section 6: Dual Diagonalization Constructions and Main Impossibility Theorem -/

section DiagonalImpossibility

/-! #### 6.1 Bounded `limsup` / `liminf` Helpers -/

private lemma bounded_isBoundedUnder_le {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1) :
    atTop.IsBoundedUnder (· ≤ ·) u :=
  ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n => (hu n).2)⟩

private lemma bounded_isBoundedUnder_ge {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1) :
    atTop.IsBoundedUnder (· ≥ ·) u :=
  ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n => (hu n).1)⟩

private lemma bounded_isCoboundedUnder_le {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1) :
    atTop.IsCoboundedUnder (· ≤ ·) u :=
  ⟨0, fun _ ha => by
    obtain ⟨N, hN⟩ := eventually_atTop.mp ha
    exact le_trans (hu N).1 (hN N le_rfl)⟩

private lemma exists_ge_le_of_limsup_le {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1)
    {α ε : ℝ} (hlim : limsup u atTop ≤ α) (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ u n ≤ α + ε := by
  have hev := eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim (by linarith : α < α + ε))
    (bounded_isBoundedUnder_le hu)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  exact ⟨max N M, le_max_left _ _, (hM _ (le_max_right _ _)).le⟩

private lemma exists_ge_gt_of_le_limsup {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1)
    {β ε : ℝ} (hlim : β ≤ limsup u atTop) (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ β - ε < u n := by
  have hfreq := frequently_lt_of_lt_limsup (bounded_isCoboundedUnder_le hu)
    (by linarith : β - ε < limsup u atTop)
  obtain ⟨n, hn, hlt⟩ := frequently_atTop.mp hfreq N
  exact ⟨n, hn, hlt⟩

private lemma le_limsup_of_subseq {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1)
    {nseq : ℕ → ℕ} (hge : ∀ k, k ≤ nseq k) {β : ℝ}
    (hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, β - ε ≤ u (nseq k)) :
    β ≤ limsup u atTop := by
  by_contra hlt
  push_neg at hlt
  set ε : ℝ := (β - limsup u atTop) / 2 with hε_def
  have hε : 0 < ε := by linarith [hε_def]
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hev ε hε)
  have hfreq : ∃ᶠ n : ℕ in atTop, β - ε ≤ u n :=
    frequently_atTop.mpr fun N =>
      ⟨nseq (max N K), le_trans (le_max_left N K) (hge _), hK _ (le_max_right N K)⟩
  have hle := le_limsup_of_frequently_le hfreq (bounded_isBoundedUnder_le hu)
  linarith [hε_def]

private lemma liminf_le_of_subseq {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1)
    {nseq : ℕ → ℕ} (hge : ∀ k, k ≤ nseq k) {α : ℝ}
    (hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, u (nseq k) ≤ α + ε) :
    liminf u atTop ≤ α := by
  by_contra hlt
  push_neg at hlt
  set ε : ℝ := (liminf u atTop - α) / 2 with hε_def
  have hε : 0 < ε := by linarith [hε_def]
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hev ε hε)
  have hfreq : ∃ᶠ n : ℕ in atTop, u n ≤ α + ε :=
    frequently_atTop.mpr fun N =>
      ⟨nseq (max N K), le_trans (le_max_left N K) (hge _), hK _ (le_max_right N K)⟩
  have hle := liminf_le_of_frequently_le hfreq (bounded_isBoundedUnder_ge hu)
  linarith [hε_def]

private lemma iidExpect_mem_Icc {d : ℕ} (P : SubProbMeasure (Fin d → ℝ))
    (φ : ∀ n : ℕ, (Fin n → Fin d → ℝ) → ℝ) (hφ_m : ∀ n, Measurable (φ n)) (n : ℕ) :
    0 ≤ (SubProbMeasure.iidSubProb P n).expect (φ n) ∧
    (SubProbMeasure.iidSubProb P n).expect (φ n) ≤ 1 :=
  ⟨(SubProbMeasure.iidSubProb P n).expect_nonneg (hφ_m n),
   le_trans ((SubProbMeasure.iidSubProb P n).expect_le_univ (hφ_m n))
     (SubProbMeasure.iidSubProb P n).prob_univ_le_one⟩

/-! #### 6.2 Route B: No Consistency / No Uniformly Nontrivial `limsup` Power Even on `H₁^MDA` -/

private structure StateB (k : ℕ) where
  R : ℝ
  hR1 : (k : ℝ) + 1 ≤ R
  η : ℝ → ℝ
  hη_m : Measurable η
  hη0 : ∀ r, 0 ≤ η r
  hη1 : ∀ r, η r ≤ 1
  hconst : ∀ r, R ≤ r → η r = 1 / ((k : ℝ) + 1)

private structure StepBOut {d : ℕ} (hd : 2 ≤ d)
    (φ : ∀ n : ℕ, (Fin n → Fin d → ℝ) → ℝ) (β : ℝ) {k : ℕ} (s : StateB k) where
  n : ℕ
  next : StateB (k + 1)
  hn : k + 1 ≤ n
  hR_step : s.R + 1 ≤ next.R
  hR_n : ((k : ℝ) + 2) * (n : ℝ) ≤ next.R
  hagree : ∀ r < next.R, next.η r = s.η r
  hanti : ∀ r, next.η r ≤ s.η r
  hpow : β - 1 / ((k : ℝ) + 2) <
    (SubProbMeasure.iidSubProb (Q_eta hd s.η s.hη_m s.hη0 s.hη1) n).expect (φ n)

theorem no_uniform_limsup_power_on_MDA {d : ℕ} (hd : 2 ≤ d)
    {α β : ℝ} (hαβ : α < β)
    (φ : ∀ n : ℕ, (Fin n → Fin d → ℝ) → ℝ) (hφ_m : ∀ n, Measurable (φ n))
    (hsize : ∀ (P : SubProbMeasure (Fin d → ℝ)) (hP : HasContinuousMargins P),
      InStrictHuslerReissDomain P →
      SubProbEq (P.map (standardizedVec P) (measurable_standardizedVec hP)) P →
      limsup (fun n : ℕ => (SubProbMeasure.iidSubProb P n).expect (φ n)) atTop ≤ α) :
    ∃ (P : SubProbMeasure (Fin d → ℝ)) (G : (Fin d → ℝ) → ℝ) (hP : HasContinuousMargins P),
      SubProbEq (P.map (standardizedVec P) (measurable_standardizedVec hP)) P ∧
      Continuous G ∧
      InAffineMDA P G ∧
      InStandardizedMDA P G ∧
      (∀ k : ℕ, 1 ≤ k → ∀ z : Fin d → ℝ, (G (fun j => (k : ℝ) * z j)) ^ k = G z) ∧
      (∀ (j : Fin d) (y : ℝ), 0 < y → Tendsto (fun M : ℝ => G (margVec j y M)) atTop (𝓝 (rexp (-1 / y)))) ∧
      ¬ InHuslerReissDomain P ∧
      ¬ InHuslerReissDomainStd P ∧
      limsup (fun n : ℕ => (SubProbMeasure.iidSubProb P n).expect (φ n)) atTop < β := by
  classical
  by_contra hno
  push_neg at hno
  -- Under `hno`, every exact-Pareto MDA non-HR alternative has `β ≤ limsup E_{P^n}[φ n]`.
  let s0 : StateB 0 :=
    { R := 1
      hR1 := by norm_num
      η := fun _ => 1
      hη_m := measurable_const
      hη0 := fun _ => zero_le_one
      hη1 := fun _ => le_rfl
      hconst := fun _ _ => by norm_num }
  have hstep : ∀ {k : ℕ} (s : StateB k), Nonempty (StepBOut hd φ β s) := fun {k} s => by
    have hε_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hε_le1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hlim_s : Tendsto s.η atTop (𝓝 (1 / ((k : ℝ) + 1))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop s.R] with r hr
      exact (s.hconst r hr).symm
    have hMDA := Q_eta_convergent_in_MDA_not_HR hd s.hη_m s.hη0 s.hη1 hε_pos hε_le1 hlim_s
    have hlim_ge : β ≤ limsup (fun n : ℕ =>
        (SubProbMeasure.iidSubProb (Q_eta hd s.η s.hη_m s.hη0 s.hη1) n).expect (φ n)) atTop :=
      hno (Q_eta hd s.η s.hη_m s.hη0 s.hη1) _
        (Q_eta_hasContinuousMargins hd s.η s.hη_m s.hη0 s.hη1)
        (Q_eta_standardized_eq hd s.η s.hη_m s.hη0 s.hη1)
        hMDA.1 hMDA.2.1 hMDA.2.2.1 hMDA.2.2.2.1 hMDA.2.2.2.2.1 hMDA.2.2.2.2.2.1 hMDA.2.2.2.2.2.2
    obtain ⟨n, hn_ge, hn_pow⟩ := exists_ge_gt_of_le_limsup
      (iidExpect_mem_Icc (Q_eta hd s.η s.hη_m s.hη0 s.hη1) φ hφ_m)
      hlim_ge (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2)) (k + 1)
    let R' : ℝ := max (s.R + 1) (((k : ℝ) + 2) * (n : ℝ))
    have hR'_step : s.R + 1 ≤ R' := le_max_left _ _
    have hR'_n : ((k : ℝ) + 2) * (n : ℝ) ≤ R' := le_max_right _ _
    have hR'_1 : ((k + 1 : ℕ) : ℝ) + 1 ≤ R' := by
      push_cast; linarith [s.hR1, hR'_step]
    let η' : ℝ → ℝ := fun r => if r ∈ Set.Iio R' then s.η r else 1 / (((k + 1 : ℕ) : ℝ) + 1)
    have hη'_m : Measurable η' :=
      measurable_ite_real (measurableSet_Iio_real R') s.hη_m measurable_const
    have hη'_0 : ∀ r, 0 ≤ η' r := fun r => by
      simp only [η']; split_ifs
      · exact s.hη0 r
      · positivity
    have hη'_1 : ∀ r, η' r ≤ 1 := fun r => by
      simp only [η']; split_ifs
      · exact s.hη1 r
      · rw [div_le_one (by positivity)]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hη'_const : ∀ r, R' ≤ r → η' r = 1 / (((k + 1 : ℕ) : ℝ) + 1) := fun r hr => by
      simp only [η', Set.mem_Iio, not_lt.mpr hr, ↓reduceIte]
    have hη'_agree : ∀ r < R', η' r = s.η r := fun r hr => by
      simp only [η', Set.mem_Iio, hr, ↓reduceIte]
    have hη'_anti : ∀ r, η' r ≤ s.η r := fun r => by
      by_cases hr : r < R'
      · rw [hη'_agree r hr]
      · push_neg at hr
        rw [hη'_const r hr, s.hconst r (by linarith [hR'_step])]
        refine one_div_le_one_div_of_le (by positivity) ?_
        push_cast; linarith
    exact ⟨{ n := n
             next := ⟨R', hR'_1, η', hη'_m, hη'_0, hη'_1, hη'_const⟩
             hn := hn_ge
             hR_step := hR'_step
             hR_n := hR'_n
             hagree := hη'_agree
             hanti := hη'_anti
             hpow := hn_pow }⟩
  let stepB : ∀ {k : ℕ} (s : StateB k), StepBOut hd φ β s := fun s => Classical.choice (hstep s)
  let seqB : ∀ k : ℕ, StateB k := Nat.rec s0 (fun _ s => (stepB s).next)
  let nseq : ℕ → ℕ := fun k => (stepB (seqB k)).n
  -- Properties of the monotone sequence `seqB`.
  have hR_mono : ∀ k m : ℕ, k ≤ m → (seqB k).R ≤ (seqB m).R := by
    intro k m hkm
    induction hkm with
    | refl => exact le_rfl
    | @step m _ ih => exact le_trans ih (by linarith [(stepB (seqB m)).hR_step])
  have hη_anti : ∀ k m : ℕ, k ≤ m → ∀ r : ℝ, (seqB m).η r ≤ (seqB k).η r := by
    intro k m hkm r
    induction hkm with
    | refl => exact le_rfl
    | @step m _ ih => exact le_trans ((stepB (seqB m)).hanti r) ih
  have hη_stab : ∀ k m : ℕ, k ≤ m → ∀ r < (seqB (k + 1)).R, (seqB m).η r = (seqB k).η r := by
    intro k m hkm r hr
    induction hkm with
    | refl => rfl
    | @step m hkm' ih =>
      have hr' : r < (seqB (m + 1)).R := lt_of_lt_of_le hr (hR_mono (k + 1) (m + 1) (Nat.succ_le_succ hkm'))
      exact ((stepB (seqB m)).hagree r hr').trans ih
  -- Diagonal limit `η* r = 1 - ⨆ k, (1 - (seqB k).η r)`.
  let g : ℕ → ℝ → ℝ := fun k r => 1 - (seqB k).η r
  have hg_m : ∀ k, Measurable (g k) := fun k => measurable_sub_real measurable_const (seqB k).hη_m
  have hg_0 : ∀ k r, 0 ≤ g k r := fun k r => sub_nonneg.mpr ((seqB k).hη1 r)
  have hg_1 : ∀ k r, g k r ≤ 1 := fun k r => by simp only [g]; linarith [(seqB k).hη0 r]
  have hg_bdd : ∀ r, BddAbove (Set.range fun k => g k r) := fun r =>
    ⟨1, by rintro _ ⟨k, rfl⟩; exact hg_1 k r⟩
  let ηstar : ℝ → ℝ := fun r => 1 - ⨆ k : ℕ, g k r
  have hηstar_m : Measurable ηstar :=
    measurable_sub_real measurable_const (measurable_iSup_monotone_real hg_m hg_bdd)
  have hηstar_0 : ∀ r, 0 ≤ ηstar r := fun r => by
    simp only [ηstar]; linarith [ciSup_le fun k => hg_1 k r]
  have hηstar_1 : ∀ r, ηstar r ≤ 1 := fun r => by
    simp only [ηstar]; linarith [le_trans (hg_0 0 r) (le_ciSup (hg_bdd r) 0)]
  -- `ηstar` agrees with `(seqB k).η` on `(-∞, (seqB (k + 1)).R)`.
  have hηstar_agree : ∀ k : ℕ, ∀ r < (seqB (k + 1)).R, ηstar r = (seqB k).η r := fun k r hr => by
    have hsup : (⨆ m : ℕ, g m r) = g k r := by
      apply le_antisymm
      · refine ciSup_le fun m => ?_
        rcases le_total m k with hmk | hkm
        · simp only [g]; linarith [hη_anti m k hmk r]
        · simp only [g, hη_stab k m hkm r hr]; exact le_rfl
      · exact le_ciSup (hg_bdd r) k
    simp only [ηstar, hsup, g]; ring
  -- `ηstar r → 0` as `r → ∞`.
  have hηstar_lim : Tendsto ηstar atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hk_inv : 1 / ((k : ℝ) + 1) < ε := by
      have hk1 : 1 / ε < (k : ℝ) + 1 := by linarith
      have := (div_lt_iff₀ hε).mp hk1
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      linarith
    filter_upwards [eventually_ge_atTop (seqB k).R] with r hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hηstar_0 r)]
    have hle : ηstar r ≤ (seqB k).η r := by
      simp only [ηstar]; have := le_ciSup (hg_bdd r) k; simp only [g] at this; linarith
    rw [(seqB k).hconst r hr] at hle
    exact lt_of_le_of_lt hle hk_inv
  -- Therefore `Q_eta ηstar ∈ InStrictHuslerReissDomain`, so `limsup ≤ α` by `hsize`.
  have hQstar_null : InStrictHuslerReissDomain (Q_eta hd ηstar hηstar_m hηstar_0 hηstar_1) :=
    Q_eta_convergent_in_strictHR hd hηstar_m hηstar_0 hηstar_1 hηstar_lim
  have hQstar_limsup_le : limsup (fun n : ℕ =>
      (SubProbMeasure.iidSubProb (Q_eta hd ηstar hηstar_m hηstar_0 hηstar_1) n).expect (φ n)) atTop ≤ α :=
    hsize _ (Q_eta_hasContinuousMargins hd ηstar hηstar_m hηstar_0 hηstar_1)
      hQstar_null (Q_eta_standardized_eq hd ηstar hηstar_m hηstar_0 hηstar_1)
  -- Yet along `nseq k`, the common-minorant bound forces `E_{(Q_eta ηstar)^{n_k}}[φ_{n_k}] > β - 2 / (k + 2)`.
  have hQstar_limsup_ge : β ≤ limsup (fun n : ℕ =>
      (SubProbMeasure.iidSubProb (Q_eta hd ηstar hηstar_m hηstar_0 hηstar_1) n).expect (φ n)) atTop := by
    refine le_limsup_of_subseq
      (iidExpect_mem_Icc (Q_eta hd ηstar hηstar_m hηstar_0 hηstar_1) φ hφ_m)
      (fun k => le_trans (Nat.le_succ k) (stepB (seqB k)).hn) fun ε hε => ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
    filter_upwards [eventually_ge_atTop K] with k hk
    have hR_ge1 : (1 : ℝ) ≤ (seqB (k + 1)).R := by
      have := (seqB (k + 1)).hR1; push_cast at this; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hbd := Q_eta_iid_minorant_bound hd hηstar_m hηstar_0 hηstar_1
      (seqB k).hη_m (seqB k).hη0 (seqB k).hη1 hR_ge1 (hηstar_agree k) (nseq k) (hφ_m (nseq k))
    have hdiv : (nseq k : ℝ) / (seqB (k + 1)).R ≤ 1 / ((k : ℝ) + 2) := by
      have hR_pos : 0 < (seqB (k + 1)).R := lt_of_lt_of_le one_pos hR_ge1
      rw [div_le_div_iff₀ hR_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2), one_mul]
      have := (stepB (seqB k)).hR_n
      linarith
    have hpow_k := (stepB (seqB k)).hpow
    have h2_lt : 2 / ((k : ℝ) + 2) < ε := by
      have hk' : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have h1 : 2 / ε < (k : ℝ) + 2 := by linarith
      have h2 := (div_lt_iff₀ hε).mp h1
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
      linarith
    have habs := (abs_le.mp hbd).1
    dsimp only [nseq] at habs hdiv
    have h2_eq : 2 / ((k : ℝ) + 2) = 1 / ((k : ℝ) + 2) + 1 / ((k : ℝ) + 2) := by ring
    linarith
  linarith

/-! #### 6.3 Route A: No Everywhere-Nontrivial `liminf` Power on `H₁` -/

private structure StateA where
  R : ℝ
  hR1 : 1 ≤ R
  η : ℝ → ℝ
  hη_m : Measurable η
  hη0 : ∀ r, 0 ≤ η r
  hη1 : ∀ r, η r ≤ 1
  hzero : ∀ r, R ≤ r → η r = 0

private structure StepAOut {d : ℕ} (hd : 2 ≤ d)
    (φ : ∀ n : ℕ, (Fin n → Fin d → ℝ) → ℝ) (α : ℝ) (k : ℕ) (s : StateA) where
  n : ℕ
  S : ℝ
  next : StateA
  hn : k + 1 ≤ n
  hS_prev : s.R + 1 ≤ S
  hS_n : ((k : ℝ) + 1) * (n : ℝ) ≤ S
  hR_eq : next.R = ((k : ℝ) + 2) ^ 2 * S
  hagree : ∀ r < S, next.η r = s.η r
  hmono : ∀ r, s.η r ≤ next.η r
  hwin : ∀ r, S ≤ r → r < next.R → next.η r = 1
  hsize_k : (SubProbMeasure.iidSubProb (Q_eta hd s.η s.hη_m s.hη0 s.hη1) n).expect (φ n) ≤
    α + 1 / ((k : ℝ) + 1)

theorem no_everywhere_nontrivial_liminf_power {d : ℕ} (hd : 2 ≤ d)
    {α : ℝ}
    (φ : ∀ n : ℕ, (Fin n → Fin d → ℝ) → ℝ) (hφ_m : ∀ n, Measurable (φ n))
    (hsize : ∀ (P : SubProbMeasure (Fin d → ℝ)) (hP : HasContinuousMargins P),
      InStrictHuslerReissDomain P →
      SubProbEq (P.map (standardizedVec P) (measurable_standardizedVec hP)) P →
      limsup (fun n : ℕ => (SubProbMeasure.iidSubProb P n).expect (φ n)) atTop ≤ α) :
    ∃ (P : SubProbMeasure (Fin d → ℝ)) (hP : HasContinuousMargins P),
      SubProbEq (P.map (standardizedVec P) (measurable_standardizedVec hP)) P ∧
      ¬ InHuslerReissDomain P ∧
      ¬ InHuslerReissDomainStd P ∧
      liminf (fun n : ℕ => (SubProbMeasure.iidSubProb P n).expect (φ n)) atTop ≤ α := by
  classical
  let s0 : StateA :=
    { R := 1
      hR1 := le_rfl
      η := fun _ => 0
      hη_m := measurable_const
      hη0 := fun _ => le_rfl
      hη1 := fun _ => zero_le_one
      hzero := fun _ _ => rfl }
  have hstep : ∀ (k : ℕ) (s : StateA), Nonempty (StepAOut hd φ α k s) := fun k s => by
    have hlim0 : Tendsto s.η atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop s.R] with r hr
      exact (s.hzero r hr).symm
    have hnull : InStrictHuslerReissDomain (Q_eta hd s.η s.hη_m s.hη0 s.hη1) :=
      Q_eta_convergent_in_strictHR hd s.hη_m s.hη0 s.hη1 hlim0
    obtain ⟨n, hn_ge, hn_le⟩ := exists_ge_le_of_limsup_le
      (iidExpect_mem_Icc (Q_eta hd s.η s.hη_m s.hη0 s.hη1) φ hφ_m)
      (hsize _ (Q_eta_hasContinuousMargins hd s.η s.hη_m s.hη0 s.hη1)
        hnull (Q_eta_standardized_eq hd s.η s.hη_m s.hη0 s.hη1))
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) (k + 1)
    let S : ℝ := max (s.R + 1) (((k : ℝ) + 1) * (n : ℝ))
    have hS_prev : s.R + 1 ≤ S := le_max_left _ _
    have hS_n : ((k : ℝ) + 1) * (n : ℝ) ≤ S := le_max_right _ _
    have hS1 : 1 ≤ S := by linarith [s.hR1, hS_prev]
    let R' : ℝ := ((k : ℝ) + 2) ^ 2 * S
    have h4le : (4 : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hSR' : S < R' := by dsimp only [R']; nlinarith
    have hR'1 : 1 ≤ R' := le_trans hS1 hSR'.le
    let η' : ℝ → ℝ := fun r => if r ∈ Set.Ico S R' then 1 else s.η r
    have hη'_m : Measurable η' :=
      measurable_ite_real
        (show MeasurableSet (Set.Ico S R') from (measurableSet_Ici_real S).inter (measurableSet_Iio_real R'))
        measurable_const s.hη_m
    have hη'_0 : ∀ r, 0 ≤ η' r := fun r => by
      simp only [η']; split_ifs
      · exact zero_le_one
      · exact s.hη0 r
    have hη'_1 : ∀ r, η' r ≤ 1 := fun r => by
      simp only [η']; split_ifs
      · exact le_rfl
      · exact s.hη1 r
    have hη'_zero : ∀ r, R' ≤ r → η' r = 0 := fun r hr => by
      have hnot : r ∉ Set.Ico S R' := fun h => not_lt.mpr hr h.2
      simp only [η', hnot, ↓reduceIte]
      exact s.hzero r (by linarith [hS_prev, hSR'])
    have hη'_agree : ∀ r < S, η' r = s.η r := fun r hr => by
      have hnot : r ∉ Set.Ico S R' := fun h => not_le.mpr hr h.1
      simp only [η', hnot, ↓reduceIte]
    have hη'_mono : ∀ r, s.η r ≤ η' r := fun r => by
      simp only [η']; split_ifs
      · exact s.hη1 r
      · exact le_rfl
    have hη'_win : ∀ r, S ≤ r → r < R' → η' r = 1 := fun r h1 h2 => by
      have hmem : r ∈ Set.Ico S R' := ⟨h1, h2⟩
      simp only [η', hmem, ↓reduceIte]
    exact ⟨{ n := n
             S := S
             next := ⟨R', hR'1, η', hη'_m, hη'_0, hη'_1, hη'_zero⟩
             hn := hn_ge
             hS_prev := hS_prev
             hS_n := hS_n
             hR_eq := rfl
             hagree := hη'_agree
             hmono := hη'_mono
             hwin := hη'_win
             hsize_k := hn_le }⟩
  let stepA : ∀ (k : ℕ) (s : StateA), StepAOut hd φ α k s := fun k s => Classical.choice (hstep k s)
  let seqA : ℕ → StateA := Nat.rec s0 (fun k s => (stepA k s).next)
  let nseq : ℕ → ℕ := fun k => (stepA k (seqA k)).n
  let Sseq : ℕ → ℝ := fun k => (stepA k (seqA k)).S
  let Rseq : ℕ → ℝ := fun k => (seqA (k + 1)).R
  -- Ordering relations: `(seqA k).R < Sseq k < Rseq k = (seqA (k + 1)).R`.
  have hS1 : ∀ k, 1 ≤ Sseq k := fun k => by
    linarith [(seqA k).hR1, (stepA k (seqA k)).hS_prev]
  have hSR : ∀ k, Sseq k < Rseq k := fun k => by
    have hReq : Rseq k = ((k : ℝ) + 2) ^ 2 * Sseq k := (stepA k (seqA k)).hR_eq
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h4 : (4 : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith
    have hSpos : 0 < Sseq k := lt_of_lt_of_le one_pos (hS1 k)
    rw [hReq]; nlinarith
  have hR_mono : ∀ k m : ℕ, k ≤ m → (seqA k).R ≤ (seqA m).R := by
    intro k m hkm
    induction hkm with
    | refl => exact le_rfl
    | @step m _ ih =>
      have h1 : (seqA m).R < Sseq m := by linarith [(stepA m (seqA m)).hS_prev]
      have h2 : Sseq m < (seqA (m + 1)).R := hSR m
      linarith
  have hS_mono : ∀ k m : ℕ, k ≤ m → Sseq k ≤ Sseq m := fun k m hkm => by
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact le_rfl
    · have h1 : Sseq k < (seqA (k + 1)).R := hSR k
      have h2 : (seqA (k + 1)).R ≤ (seqA m).R := hR_mono (k + 1) m hlt
      have h3 : (seqA m).R < Sseq m := by linarith [(stepA m (seqA m)).hS_prev]
      linarith
  have hη_mono : ∀ k m : ℕ, k ≤ m → ∀ r : ℝ, (seqA k).η r ≤ (seqA m).η r := by
    intro k m hkm r
    induction hkm with
    | refl => exact le_rfl
    | @step m _ ih => exact le_trans ih ((stepA m (seqA m)).hmono r)
  have hη_stab : ∀ k m : ℕ, k ≤ m → ∀ r < Sseq k, (seqA m).η r = (seqA k).η r := by
    intro k m hkm r hr
    induction hkm with
    | refl => rfl
    | @step m hkm' ih =>
      have hr' : r < Sseq m := lt_of_lt_of_le hr (hS_mono k m hkm')
      exact ((stepA m (seqA m)).hagree r hr').trans ih
  -- Diagonal limit `η* r = ⨆ k, (seqA k).η r`.
  have hbdd : ∀ r : ℝ, BddAbove (Set.range fun k => (seqA k).η r) := fun r =>
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (seqA k).hη1 r⟩
  let ηstar : ℝ → ℝ := fun r => ⨆ k : ℕ, (seqA k).η r
  have hηstar_m : Measurable ηstar := measurable_iSup_monotone_real (fun k => (seqA k).hη_m) hbdd
  have hηstar_0 : ∀ r, 0 ≤ ηstar r := fun r =>
    le_trans ((seqA 0).hη0 r) (le_ciSup (hbdd r) 0)
  have hηstar_1 : ∀ r, ηstar r ≤ 1 := fun r =>
    ciSup_le fun k => (seqA k).hη1 r
  have hηstar_agree : ∀ k : ℕ, ∀ r < Sseq k, ηstar r = (seqA k).η r := fun k r hr => by
    apply le_antisymm
    · refine ciSup_le fun m => ?_
      rcases le_total m k with hmk | hkm
      · exact hη_mono m k hmk r
      · rw [hη_stab k m hkm r hr]
    · exact le_ciSup (hbdd r) k
  have hηstar_win : ∀ k : ℕ, ∀ r : ℝ, Sseq k ≤ r → r < Rseq k → ηstar r = 1 := fun k r h1 h2 =>
    le_antisymm (hηstar_1 r)
      (le_trans ((stepA k (seqA k)).hwin r h1 h2).ge (le_ciSup (hbdd r) (k + 1)))
  -- Oscillating subsequence `m k = ⌊(k + 2) * Sseq k⌋` satisfies `m k → ∞`, `Sseq k / m k → 0`, `m k / Rseq k → 0`.
  let m : ℕ → ℕ := fun k => Nat.floor (((k : ℝ) + 2) * Sseq k)
  have hm_ge : ∀ k : ℕ, ((k : ℝ) + 1) * Sseq k ≤ (m k : ℝ) := fun k => by
    have hnn : 0 ≤ ((k : ℝ) + 2) * Sseq k := mul_nonneg (by positivity) (by linarith [hS1 k])
    have hlt := Nat.lt_floor_add_one (((k : ℝ) + 2) * Sseq k)
    have hS1k := hS1 k
    change ((k : ℝ) + 1) * Sseq k ≤ (Nat.floor (((k : ℝ) + 2) * Sseq k) : ℝ)
    linarith
  have hm_le : ∀ k : ℕ, (m k : ℝ) ≤ ((k : ℝ) + 2) * Sseq k := fun k =>
    Nat.floor_le (mul_nonneg (by positivity) (by linarith [hS1 k]))
  have hm_tendsto : Tendsto m atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun k hk => ?_⟩
    have h1 : (b : ℝ) ≤ (m k : ℝ) := by
      have hkb : (b : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have hS1k := hS1 k
      have hk1 : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) * Sseq k := by nlinarith
      linarith [hm_ge k]
    exact Nat.cast_le.mp h1
  have hSm_tendsto : Tendsto (fun k : ℕ => Sseq k / (m k : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => div_nonneg (by linarith [hS1 k]) (Nat.cast_nonneg _))
      (fun k => ?_) (by
        have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        exact h)
    have hSk_pos : 0 < Sseq k := lt_of_lt_of_le one_pos (hS1 k)
    have hmk_pos : (0 : ℝ) < (m k : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hSk_pos) (hm_ge k)
    rw [div_le_div_iff₀ hmk_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), one_mul]
    linarith [hm_ge k]
  have hmR_tendsto : Tendsto (fun k : ℕ => (m k : ℝ) / Rseq k) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h1.congr fun k => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
    refine squeeze_zero (fun k => div_nonneg (Nat.cast_nonneg _) (by linarith [hS1 k, hSR k]))
      (fun k => ?_) h0
    have hSk_pos : 0 < Sseq k := lt_of_lt_of_le one_pos (hS1 k)
    have hRk_eq : Rseq k = ((k : ℝ) + 2) ^ 2 * Sseq k := (stepA k (seqA k)).hR_eq
    have hRk_pos : 0 < Rseq k := lt_trans hSk_pos (hSR k)
    rw [div_le_div_iff₀ hRk_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2), one_mul, hRk_eq]
    have hmul := mul_le_mul_of_nonneg_right (hm_le k) (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2)
    nlinarith
  have hnot_HR := Q_eta_oscillating_not_HR hd hηstar_m hηstar_0 hηstar_1
    hS1 (fun k => le_trans (hS1 k) (hSR k).le) hm_tendsto hSm_tendsto hmR_tendsto hηstar_win
  have hliminf_le : liminf (fun n : ℕ =>
      (SubProbMeasure.iidSubProb (Q_eta hd ηstar hηstar_m hηstar_0 hηstar_1) n).expect (φ n)) atTop ≤ α := by
    refine liminf_le_of_subseq
      (iidExpect_mem_Icc (Q_eta hd ηstar hηstar_m hηstar_0 hηstar_1) φ hφ_m)
      (fun k => le_trans (Nat.le_succ k) (stepA k (seqA k)).hn) fun ε hε => ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
    filter_upwards [eventually_ge_atTop K] with k hk
    have hbd := Q_eta_iid_minorant_bound hd hηstar_m hηstar_0 hηstar_1
      (seqA k).hη_m (seqA k).hη0 (seqA k).hη1 (hS1 k) (hηstar_agree k) (nseq k) (hφ_m (nseq k))
    have hdiv : (nseq k : ℝ) / Sseq k ≤ 1 / ((k : ℝ) + 1) := by
      have hSk_pos : 0 < Sseq k := lt_of_lt_of_le one_pos (hS1 k)
      rw [div_le_div_iff₀ hSk_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), one_mul]
      linarith [(stepA k (seqA k)).hS_n]
    have h2_lt : 2 / ((k : ℝ) + 1) < ε := by
      have hk' : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have h1 : 2 / ε < (k : ℝ) + 1 := by linarith
      have h2 := (div_lt_iff₀ hε).mp h1
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      linarith
    have habs := (abs_le.mp hbd).2
    have hsz := (stepA k (seqA k)).hsize_k
    dsimp only [nseq] at habs hdiv
    have h2_eq : 2 / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by ring
    linarith
  exact ⟨Q_eta hd ηstar hηstar_m hηstar_0 hηstar_1,
    Q_eta_hasContinuousMargins hd ηstar hηstar_m hηstar_0 hηstar_1,
    Q_eta_standardized_eq hd ηstar hηstar_m hηstar_0 hηstar_1,
    hnot_HR.1, hnot_HR.2, hliminf_le⟩

end DiagonalImpossibility

end SolveAll.HuslerReissDomainGoodnessOfFit

namespace SolveAll

open Filter Topology SolveAll.HuslerReissDomainGoodnessOfFit

/-- **Main Impossibility Theorem (Disproof of `solveall:goodness-of-fit-test-for-the-husler-reiss-domain-of-attraction`):**
For every dimension `d ≥ 2`, every significance level `α ∈ (0, 1)`, and every sequence of measurable
`[0, 1]`-valued tests `φ n : (Fin n → Fin d → ℝ) → ℝ` (covering all deterministic `{0, 1}` tests,
randomized tests, full-sample tests, and—since every constructed alternative `P` has exact continuous
standard `Pareto(1)` margins with `standardizedVec P X = X` a.s.—also all oracle marginally
standardized and threshold-exceedance tests based on `{U_i : max_j U_{i,j} > r_n}`) satisfying
pointwise asymptotic size control `limsup_{n → ∞} E_{P^{⊗ n}}[φ n] ≤ α` on the strict Hüsler–Reiss
domain of attraction `InStrictHuslerReissDomain`:

1. **(No consistency / no uniform `limsup` power even on `H₁^MDA`):** For every `β > α`, there
   exists a probability measure `P` on `ℝ^d` with exact continuous standard `Pareto(1)` margins
   (`HasContinuousMargins P` and `SubProbEq (P.map (standardizedVec P) _) P`, giving identical
   raw-sample and marginally-standardized test expectations for all `n`), belonging to BOTH
   `InAffineMDA P G` and `InStandardizedMDA P G` of a genuine max-stable limit `G` with unit
   Fréchet marginals, yet outside BOTH `InHuslerReissDomain P` and `InHuslerReissDomainStd P`
   (for every weakly conditionally negative definite variogram matrix `Γ`), with
   `limsup_{n → ∞} E_{P^{⊗ n}}[φ n] < β`.
2. **(No everywhere-nontrivial `liminf` power on `H₁`):** There exists a probability measure `P` on
   `ℝ^d` with exact continuous standard `Pareto(1)` margins (`HasContinuousMargins P` and
   `SubProbEq (P.map (standardizedVec P) _) P`, giving identical raw-sample and
   marginally-standardized test expectations for all `n`), outside BOTH `InHuslerReissDomain P`
   and `InHuslerReissDomainStd P`, with `liminf_{n → ∞} E_{P^{⊗ n}}[φ n] ≤ α`. -/
theorem HuslerReissDomainGoodnessOfFit
    (d : ℕ) (hd : 2 ≤ d)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (φ : ∀ n : ℕ, (Fin n → Fin d → ℝ) → ℝ)
    (hφ_m : ∀ n, Measurable (φ n))
    (hφ_01 : ∀ n X, 0 ≤ φ n X ∧ φ n X ≤ 1)
    (hsize : ∀ (P : SubProbMeasure (Fin d → ℝ)) (hP : HasContinuousMargins P),
      InStrictHuslerReissDomain P →
      SubProbEq (P.map (standardizedVec P) (measurable_standardizedVec hP)) P →
      limsup (fun n : ℕ => (SubProbMeasure.iidSubProb P n).expect (φ n)) atTop ≤ α) :
    (∀ β : ℝ, α < β →
      ∃ (P : SubProbMeasure (Fin d → ℝ)) (G : (Fin d → ℝ) → ℝ) (hP : HasContinuousMargins P),
        SubProbEq (P.map (standardizedVec P) (measurable_standardizedVec hP)) P ∧
        (∀ n : ℕ, (SubProbMeasure.iidSubProb (P.map (standardizedVec P) (measurable_standardizedVec hP)) n).expect (φ n) =
          (SubProbMeasure.iidSubProb P n).expect (φ n)) ∧
        Continuous G ∧
        InAffineMDA P G ∧
        InStandardizedMDA P G ∧
        (∀ k : ℕ, 1 ≤ k → ∀ z : Fin d → ℝ, (G (fun j => (k : ℝ) * z j)) ^ k = G z) ∧
        (∀ (j : Fin d) (y : ℝ), 0 < y → Tendsto (fun M : ℝ => G (margVec j y M)) atTop (𝓝 (rexp (-1 / y)))) ∧
        ¬ InHuslerReissDomain P ∧
        ¬ InHuslerReissDomainStd P ∧
        limsup (fun n : ℕ => (SubProbMeasure.iidSubProb P n).expect (φ n)) atTop < β) ∧
    (∃ (P : SubProbMeasure (Fin d → ℝ)) (hP : HasContinuousMargins P),
      SubProbEq (P.map (standardizedVec P) (measurable_standardizedVec hP)) P ∧
      (∀ n : ℕ, (SubProbMeasure.iidSubProb (P.map (standardizedVec P) (measurable_standardizedVec hP)) n).expect (φ n) =
        (SubProbMeasure.iidSubProb P n).expect (φ n)) ∧
      ¬ InHuslerReissDomain P ∧
      ¬ InHuslerReissDomainStd P ∧
      liminf (fun n : ℕ => (SubProbMeasure.iidSubProb P n).expect (φ n)) atTop ≤ α) := by
  have _ : 0 < α ∧ α < 1 ∧ (∀ n X, 0 ≤ φ n X ∧ φ n X ≤ 1) := ⟨hα0, hα1, hφ_01⟩
  refine ⟨fun β hαβ => ?_, ?_⟩
  · obtain ⟨P, G, hP, hstd, hGcont, hAff, hStdMDA, hMS, hFr, hNotAff, hNotStd, hlt⟩ :=
      no_uniform_limsup_power_on_MDA hd hαβ φ hφ_m hsize
    exact ⟨P, G, hP, hstd, fun n => (hstd.iidSubProb n).expect_eq (hφ_m n),
      hGcont, hAff, hStdMDA, hMS, hFr, hNotAff, hNotStd, hlt⟩
  · obtain ⟨P, hP, hstd, hNotAff, hNotStd, hle⟩ :=
      no_everywhere_nontrivial_liminf_power hd φ hφ_m hsize
    exact ⟨P, hP, hstd, fun n => (hstd.iidSubProb n).expect_eq (hφ_m n),
      hNotAff, hNotStd, hle⟩

end SolveAll



