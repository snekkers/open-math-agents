import SawinAnalyticAux
import SawinCMNormalizationAux

/-! Translate the pointwise bound for the relative residue into an explicit
discriminant bound when the optimizing argument lies in `(1, 2]`. -/

open Complex NumberField Set
open SawinCMNormalizationAux SawinAnalyticAux

namespace SawinResidueOptimizeAux

private theorem riemannZeta_re_one_add {t : ℝ} (ht : 0 < t) :
    (riemannZeta ((1 + t : ℝ) : ℂ)).re = zetaSeries t := by
  let f (n : ℕ) : ℝ := (n : ℝ) ^ (-1 - t)
  have hs : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  have hZ : riemannZeta ((1 + t : ℝ) : ℂ) = ((∑' n, f n : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using ht), Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [one_div, ← Complex.cpow_neg, ← Complex.ofReal_neg, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow (Nat.cast_nonneg n), show -(1 + t) = -1 - t by ring]
  rw [hZ, Complex.ofReal_re, ← hs.sum_add_tsum_nat_add 2]
  norm_num [zetaSeries, f, Finset.sum_range_succ, Nat.cast_add,
    Real.zero_rpow (by linarith : -1 - t ≠ 0)]

variable (F K : Type*) [Field F] [Field K] [NumberField F] [NumberField K]

private theorem log_relativeScale :
    Real.log (relativeScale F K) =
      (Real.log (|(discr K : ℝ)| / |(discr F : ℝ)|) -
        (Module.finrank ℚ F : ℝ) * Real.log Real.pi) / 2 := by
  have cast_abs (n : ℤ) : (n.natAbs : ℝ) = |(n : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hK : |(discr K : ℝ)| ≠ 0 := (abs_pos.mpr (by exact_mod_cast discr_ne_zero K)).ne'
  have hF : |(discr F : ℝ)| ≠ 0 := (abs_pos.mpr (by exact_mod_cast discr_ne_zero F)).ne'
  unfold relativeScale
  rw [Real.log_exp, Real.log_div hK hF]
  change Real.log ((discr K).natAbs : ℝ) / 2 - Real.log ((discr F).natAbs : ℝ) / 2 -
      (Module.finrank ℚ F : ℝ) * Real.log Real.pi / 2 = _
  rw [cast_abs, cast_abs]
  ring

/-- The explicit discriminant expression of H2 follows from the
pointwise estimate when the log relative root discriminant is at least two. -/
theorem residue_le_of_pointwise {M : ℝ}
    (hr : 2 ≤ Real.log (|(discr K : ℝ)| / |(discr F : ℝ)|) / (Module.finrank ℚ F : ℝ))
    (hM : ∀ σ : ℝ, 1 < σ → M ≤ 2 * (relativeScale F K ^ (σ - 1) *
      (riemannZeta (σ : ℂ)).re ^ Module.finrank ℚ F *
      Real.Gamma ((σ + 1) / 2) ^ Module.finrank ℚ F)) :
    M ≤ 2 * (Real.exp 1 * Real.log (|(discr K : ℝ)| / |(discr F : ℝ)|) /
      (2 * (Module.finrank ℚ F : ℝ))) ^ Module.finrank ℚ F := by
  let d := Module.finrank ℚ F
  let L := Real.log (|(discr K : ℝ)| / |(discr F : ℝ)|)
  let r := L / (d : ℝ)
  have hd : (d : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have hdr : (d : ℝ) * r = L := by
    dsimp [r]
    field_simp [hd]
  have hm := optimizedBound_of_pointwise d (r := r) hr (M := M)
  have hB : ∀ t ∈ Ioc (0 : ℝ) 1,
      M ≤ 2 * Real.exp ((d : ℝ) * (r * t / 2)) *
        (zetaSeries t * (Real.Gamma (1 + t / 2) / Real.pi ^ (t / 2))) ^ d := by
    intro t ht
    have hpos : 0 < t := ht.1
    have heq : relativeScale F K ^ t =
        Real.exp ((d : ℝ) * (r * t / 2)) / (Real.pi ^ (t / 2)) ^ d := by
      rw [Real.rpow_def_of_pos (relativeScale_pos F K), log_relativeScale F K,
        Real.rpow_def_of_pos Real.pi_pos, ← Real.exp_nat_mul, ← Real.exp_sub]
      change Real.exp ((L - (d : ℝ) * Real.log Real.pi) / 2 * t) = _
      congr 1
      rw [← hdr]
      ring
    have h := hM (1 + t) (by linarith)
    rw [show (1 + t : ℝ) - 1 = t by ring, show (1 + t + 1 : ℝ) / 2 = 1 + t / 2 by ring,
      riemannZeta_re_one_add hpos, heq] at h
    refine h.trans_eq ?_
    rw [mul_pow, div_pow]
    ring
  refine (hm hB).trans_eq ?_
  change 2 * (Real.exp 1 * (L / (d : ℝ)) / 2) ^ d =
    2 * (Real.exp 1 * L / (2 * (d : ℝ))) ^ d
  congr 2
  ring

end SawinResidueOptimizeAux

#print axioms SawinResidueOptimizeAux.residue_le_of_pointwise
