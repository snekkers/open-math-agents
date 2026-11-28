import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalAverage

/-! Bounds for the real gamma and zeta factors in the CM case of Louboutin's
Theorem 2. We only need arguments `s = 1 + t` with `0 < t ≤ 1`. -/

open Finset MeasureTheory Set intervalIntegral
open scoped Interval ENNReal

namespace SawinAnalyticAux

private theorem convexOn_rpow_of_nonpos {p : ℝ} (hp : p ≤ 0) :
    ConvexOn ℝ (Ioi 0) (fun x : ℝ => x ^ p) := by
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun y : ℝ => y ^ p) (p * x ^ (p - 1)) x :=
    fun x hx => Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hx).ne')
  have hdiff : DifferentiableOn ℝ (fun x : ℝ => x ^ p) (Ioi 0) :=
    fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi _) hdiff.continuousOn ?_ ?_
  · simpa only [interior_Ioi] using hdiff
  · rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    exact mul_le_mul_of_nonpos_left
      (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : p - 1 ≤ 0) hx hy hxy) hp

private theorem midpoint_rpow_le_integral {p a : ℝ} (hp : p ≤ 0) (ha : 1 / 2 < a) :
    a ^ p ≤ ∫ x in (a - 1 / 2)..(a + 1 / 2), x ^ p := by
  let l := a - 1 / 2
  let r := a + 1 / 2
  have hl : 0 < l := by dsimp [l]; linarith
  have hlen : r - l = 1 := by dsimp [r, l]; ring
  have hlr : l < r := by linarith
  have hsubset : Icc l r ⊆ Ioi (0 : ℝ) := fun x hx => hl.trans_le (mem_Icc.mp hx).1
  have hcont : ContinuousOn (fun x : ℝ => x ^ p) (Icc l r) :=
    fun x hx => ((Real.hasDerivAt_rpow_const (p := p)
      (Or.inl (mem_Ioi.mp (hsubset hx)).ne')).continuousAt).continuousWithinAt
  have ht0 : volume (Ioc l r) ≠ 0 := by
    rw [Real.volume_Ioc, hlen]
    simp
  have htInf : volume (Ioc l r) ≠ ∞ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hfs : ∀ᵐ x ∂volume.restrict (Ioc l r), id x ∈ Icc l r :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun _ hx => Ioc_subset_Icc_self hx)
  have hfi : IntegrableOn (fun x : ℝ => x) (Ioc l r) :=
    (continuous_id.intervalIntegrable l r).1
  have hgi : IntegrableOn (fun x : ℝ => x ^ p) (Ioc l r) :=
    (hcont.intervalIntegrable_of_Icc hlr.le).1
  have h := ((convexOn_rpow_of_nonpos hp).subset hsubset (convex_Icc _ _)).map_set_average_le
    hcont isClosed_Icc ht0 htInf hfs hfi hgi
  change (⨍ x in Ioc l r, x) ^ p ≤ ⨍ x in Ioc l r, x ^ p at h
  change a ^ p ≤ ∫ x in l..r, x ^ p
  have hAvg : ∀ f : ℝ → ℝ, (⨍ x in Ioc l r, f x) = ∫ x in l..r, f x := by
    intro f
    simpa [uIoc_of_le hlr.le, hlen] using interval_average_eq_div f l r
  rw [hAvg, hAvg, integral_id] at h
  have hmid : (r ^ 2 - l ^ 2) / 2 = a := by dsimp [r, l]; ring
  simpa only [hmid] using h

/-- A midpoint integral bound for the tail of the real zeta series. -/
theorem zetaTail_le {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, ((n : ℝ) + 2) ^ (-1 - t)) ≤ (3 / 2 : ℝ) ^ (-t) / t := by
  let f (x : ℝ) := x ^ (-1 - t)
  have hInt {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable f volume a b := by
    apply intervalIntegrable_rpow (Or.inr ?_)
    rw [uIcc_of_le hab]
    exact fun hz => ha.not_ge hz.1
  have hPartial (n : ℕ) : (∑ j ∈ range n, f ((j : ℝ) + 2)) ≤
      ∫ x in (3 / 2 : ℝ)..((n : ℝ) + 3 / 2), f x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have hMid := midpoint_rpow_le_integral (p := -1 - t) (a := (n : ℝ) + 2)
        (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [show (n : ℝ) + 2 - 1 / 2 = (n : ℝ) + 3 / 2 by ring,
        show (n : ℝ) + 2 + 1 / 2 = ((n + 1 : ℕ) : ℝ) + 3 / 2 by push_cast; ring] at hMid
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hfirst : (3 / 2 : ℝ) ≤ (n : ℝ) + 3 / 2 := by linarith
      have hnext : (n : ℝ) + 3 / 2 ≤ ((n + 1 : ℕ) : ℝ) + 3 / 2 := by push_cast; linarith
      exact (add_le_add ih hMid).trans_eq
        (intervalIntegral.integral_add_adjacent_intervals (hInt (by norm_num) hfirst)
          (hInt (by linarith) hnext))
  refine Real.tsum_le_of_sum_range_le (fun _ => Real.rpow_nonneg (by positivity) _) (fun n => ?_)
  refine (hPartial n).trans ?_
  have hn : (3 / 2 : ℝ) ≤ (n : ℝ) + 3 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz : (0 : ℝ) ∉ [[(3 / 2 : ℝ), (n : ℝ) + 3 / 2]] := by
    rw [uIcc_of_le hn]
    exact fun h => (by norm_num : ¬ (3 / 2 : ℝ) ≤ 0) h.1
  change (∫ x in (3 / 2 : ℝ)..((n : ℝ) + 3 / 2), x ^ (-1 - t)) ≤ _
  rw [integral_rpow (Or.inr ⟨by linarith, hz⟩), show -1 - t + 1 = -t by ring,
    div_neg_eq_neg_div, ← neg_div, neg_sub]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (by positivity) _)) ht.le

noncomputable def zetaSeries (t : ℝ) : ℝ :=
  1 + ∑' n : ℕ, ((n : ℝ) + 2) ^ (-1 - t)

private theorem gammaThreeHalves : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

/-- The normalized archimedean factor for a totally odd character. -/
theorem gammaFactor_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    Real.Gamma (1 + t / 2) / Real.pi ^ (t / 2) ≤ (2 : ℝ) ^ (-t) := by
  have hGamma : Real.Gamma (1 + t / 2) ≤ (Real.sqrt Real.pi / 2) ^ t := by
    rcases ht1.eq_or_lt with rfl | htlt
    · rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, gammaThreeHalves, Real.rpow_one]
    · have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
        (s := 1) (t := 3 / 2) (a := 1 - t) (b := t) (by norm_num) (by norm_num)
        (by linarith) ht (by ring)
      rw [show (1 - t) * 1 + t * (3 / 2) = 1 + t / 2 by ring,
        Real.Gamma_one, Real.one_rpow, one_mul, gammaThreeHalves] at h
      exact h
  calc
    _ ≤ (Real.sqrt Real.pi / 2) ^ t / Real.pi ^ (t / 2) :=
      div_le_div_of_nonneg_right hGamma (by positivity)
    _ = _ := by
      rw [Real.div_rpow (Real.sqrt_nonneg _) (by norm_num),
        ← Real.rpow_div_two_eq_sqrt t Real.pi_pos.le, Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
      field_simp

/-- On `1 < s ≤ 2`, the CM gamma–zeta factor in Louboutin's argument is at most one. -/
theorem gammaZetaFactor_le_one {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (t * zetaSeries t) * (Real.Gamma (1 + t / 2) / Real.pi ^ (t / 2)) ≤ 1 := by
  have hz : t * zetaSeries t ≤ t + (3 / 2 : ℝ) ^ (-t) := by
    calc
      _ ≤ t * (1 + (3 / 2 : ℝ) ^ (-t) / t) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (zetaTail_le ht)) ht.le
      _ = _ := by rw [mul_add, mul_one, ← mul_div_assoc, mul_comm t _, mul_div_cancel_right₀ _ ht.ne']
  have hExp : (3 / 2 : ℝ) ^ ((1 - t) • (0 : ℝ) + t • (-1 : ℝ)) ≤
      (1 - t) • (3 / 2 : ℝ) ^ (0 : ℝ) + t • (3 / 2 : ℝ) ^ (-1 : ℝ) :=
    (convexOn_rpow_left (by norm_num : 0 < (3 / 2 : ℝ))).2
      (Set.mem_univ _) (Set.mem_univ _) (sub_nonneg.mpr ht1) ht.le (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, Real.rpow_zero,
    Real.rpow_neg_one] at hExp
  have hChord : (3 / 2 : ℝ) ^ (-t) ≤ 1 - t / 3 := by
    norm_num at hExp
    linarith
  have hTwo : 1 + (2 / 3 : ℝ) * t ≤ (2 : ℝ) ^ t := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have hlog : (2 / 3 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le.trans' (by norm_num)
    have hexp : 1 + Real.log 2 * t ≤ Real.exp (Real.log 2 * t) := by
      simpa only [add_comm] using Real.add_one_le_exp (Real.log 2 * t)
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hlog ht.le)).trans hexp
  have hzg : t * zetaSeries t ≤ (2 : ℝ) ^ t := (by linarith :
    t * zetaSeries t ≤ 1 + (2 / 3 : ℝ) * t).trans hTwo
  have hGamma0 : 0 ≤ Real.Gamma (1 + t / 2) / Real.pi ^ (t / 2) :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (by positivity)
  calc
    _ ≤ (2 : ℝ) ^ t * ((2 : ℝ) ^ (-t)) :=
      mul_le_mul hzg (gammaFactor_le ht ht1) hGamma0 (by positivity)
    _ = 1 := by rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ)), add_neg_cancel, Real.rpow_zero]

/-- The elementary optimization in Louboutin's argument for CM fields with
`2 ≤ r`, where `r` is the logarithm of the relative root discriminant.
The premise is the pointwise form of the estimate from the Hecke integral. -/
theorem optimizedBound_of_pointwise (d : ℕ) {r M : ℝ} (hr : 2 ≤ r)
    (h : ∀ t ∈ Ioc (0 : ℝ) 1,
      M ≤ 2 * Real.exp ((d : ℝ) * (r * t / 2)) *
        (zetaSeries t * (Real.Gamma (1 + t / 2) / Real.pi ^ (t / 2))) ^ d) :
    M ≤ 2 * (Real.exp 1 * r / 2) ^ d := by
  let t : ℝ := 2 / r
  have hr0 : 0 < r := by linarith
  have ht : 0 < t := div_pos (by norm_num) hr0
  have ht1 : t ≤ 1 := (div_le_one₀ hr0).mpr hr
  have hrt : r * t / 2 = 1 := by dsimp [t]; field_simp
  have hinv : 1 / t = r / 2 := by simp only [t, one_div, inv_div]
  let G := Real.Gamma (1 + t / 2) / Real.pi ^ (t / 2)
  have hG0 : 0 ≤ G := div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (by positivity)
  have hz0 : 0 ≤ zetaSeries t := by
    exact add_nonneg zero_le_one (tsum_nonneg fun n => Real.rpow_nonneg (by positivity) _)
  have hfactor : zetaSeries t * G ≤ r / 2 := by
    rw [← hinv, le_div_iff₀ ht, mul_comm _ t, ← mul_assoc]
    exact gammaZetaFactor_le_one ht ht1
  calc
    M ≤ 2 * Real.exp ((d : ℝ) * (r * t / 2)) * (zetaSeries t * G) ^ d := h t ⟨ht, ht1⟩
    _ ≤ 2 * Real.exp ((d : ℝ) * (r * t / 2)) * (r / 2) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hz0 hG0) hfactor _) (by positivity)
    _ = 2 * (Real.exp 1 * r / 2) ^ d := by
      rw [hrt, Real.exp_nat_mul, mul_div_assoc, mul_pow, mul_assoc]

/-- Once the two kernel terms are dominated by a nonnegative majorant, the
split Mellin integral satisfies the factor-two estimate of Louboutin (21). -/
theorem norm_splitMellin_le {S T : ℝ → ℂ} {B : ℝ → ℝ} {W : ℂ} (hW : ‖W‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hB : ∀ x > 0, 0 ≤ B x)
    (hi : IntegrableOn (fun x => B x * x ^ t) (Ioi (0 : ℝ)))
    (hS : ∀ x > 1, ‖S x‖ ≤ B x) (hT : ∀ x > 1, ‖T x‖ ≤ B x) :
    ‖(∫ x in Ioi (1 : ℝ), S x) + W * (∫ x in Ioi (1 : ℝ), T x * ((x⁻¹ : ℝ) : ℂ))‖ ≤
      2 * ∫ x in Ioi (0 : ℝ), B x * x ^ t := by
  have hs : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi (by norm_num)
  have hAB : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ B x * x ^ t :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx =>
      mul_nonneg (hB x hx) (Real.rpow_nonneg hx.le _))
  have hmono := setIntegral_mono_set hi hAB (Filter.Eventually.of_forall hs)
  have hmajor (x : ℝ) (hx : 1 < x) : B x ≤ B x * x ^ t := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.one_le_rpow hx.le ht) (hB x (zero_lt_one.trans hx))
  have hIS : ‖∫ x in Ioi (1 : ℝ), S x‖ ≤ ∫ x in Ioi (0 : ℝ), B x * x ^ t := by
    refine (MeasureTheory.norm_integral_le_of_norm_le (hi.mono_set hs) ?_).trans hmono
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx =>
      (hS x hx).trans (hmajor x hx))
  have hIT : ‖∫ x in Ioi (1 : ℝ), T x * ((x⁻¹ : ℝ) : ℂ)‖ ≤
      ∫ x in Ioi (0 : ℝ), B x * x ^ t := by
    refine (MeasureTheory.norm_integral_le_of_norm_le (hi.mono_set hs) ?_).trans hmono
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    refine Filter.Eventually.of_forall fun x hx => ?_
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx0.le)]
    have hInv : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx.le
    exact ((mul_le_of_le_one_right (norm_nonneg _) hInv).trans (hT x hx)).trans (hmajor x hx)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, two_mul]
  exact add_le_add hIS ((mul_le_of_le_one_left (norm_nonneg _) hW).trans hIT)

end SawinAnalyticAux

#print axioms SawinAnalyticAux.zetaTail_le
#print axioms SawinAnalyticAux.gammaFactor_le
#print axioms SawinAnalyticAux.gammaZetaFactor_le_one
#print axioms SawinAnalyticAux.optimizedBound_of_pointwise
#print axioms SawinAnalyticAux.norm_splitMellin_le
