import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Tactic.Positivity

/-! Encode integral ideals of a degree-`d` number field by `d` positive
integers whose product is the ideal norm. At every rational prime, each
prime ideal above it has its own slot and contributes with its residue degree. -/

open NumberField
open scoped BigOperators ENNReal NumberField

namespace SawinDedekindAux

section Packing

variable {α ι : Type*} [DecidableEq ι]
variable (slot : α → ι) (p e : α → ℕ)

private def packFactor (a : α) (i : ι) : ℕ :=
  if slot a = i then p a ^ e a else 1

private def pack (m : Multiset α) (i : ι) : ℕ :=
  (m.map fun a => packFactor slot p e a i).prod

private theorem pack_cons (a : α) (m : Multiset α) (i : ι) :
    pack slot p e (a ::ₘ m) i = packFactor slot p e a i * pack slot p e m i := by
  simp [pack]

private theorem packFactor_ne_zero (hp : ∀ a, (p a).Prime) (a : α) (i : ι) :
    packFactor slot p e a i ≠ 0 := by
  unfold packFactor
  split
  · exact pow_ne_zero _ (hp a).ne_zero
  · exact one_ne_zero

private theorem pack_ne_zero (hp : ∀ a, (p a).Prime) (m : Multiset α) (i : ι) :
    pack slot p e m i ≠ 0 := by
  induction m using Multiset.induction_on with
  | empty => simp [pack]
  | cons a m ih =>
    rw [pack_cons]
    exact mul_ne_zero (packFactor_ne_zero slot p e hp a i) ih

private theorem pack_factorization [DecidableEq α] (hp : ∀ a, (p a).Prime)
    (hkey : Function.Injective fun a => (slot a, p a)) (m : Multiset α) (a : α) :
    (pack slot p e m (slot a)).factorization (p a) = m.count a * e a := by
  induction m using Multiset.induction_on with
  | empty => simp [pack]
  | cons b m ih =>
    rw [pack_cons, Nat.factorization_mul (packFactor_ne_zero slot p e hp b _) (pack_ne_zero slot p e hp m _),
      Finsupp.add_apply, ih]
    by_cases hba : b = a
    · subst b
      rw [Multiset.count_cons_self, packFactor, if_pos rfl, Nat.factorization_pow_self (hp a)]
      simp [Nat.add_mul, Nat.add_comm]
    · rw [Multiset.count_cons_of_ne (Ne.symm hba), packFactor]
      by_cases hs : slot b = slot a
      · have hq : p b ≠ p a := fun h => hba (hkey (Prod.ext hs h))
        rw [if_pos hs, Nat.factorization_pow, (hp b).factorization]
        simp [Finsupp.single_eq_of_ne (Ne.symm hq)]
      · simp [hs]

private theorem pack_injective [DecidableEq α] (hp : ∀ a, (p a).Prime)
    (he : ∀ a, 0 < e a) (hkey : Function.Injective fun a => (slot a, p a)) :
    Function.Injective (pack slot p e) := by
  intro m n h
  apply Multiset.ext.mpr
  intro a
  have h' := congrArg (fun f : ι → ℕ => (f (slot a)).factorization (p a)) h
  simp only [pack_factorization slot p e hp hkey] at h'
  exact Nat.eq_of_mul_eq_mul_right (he a) h'

private theorem prod_pack [Fintype ι] (m : Multiset α) :
    (∏ i, pack slot p e m i) = (m.map fun a => p a ^ e a).prod := by
  induction m using Multiset.induction_on with
  | empty => simp [pack]
  | cons a m ih =>
    simp only [pack_cons, Finset.prod_mul_distrib, ih, Multiset.map_cons, Multiset.prod_cons]
    simp [packFactor]

end Packing

section Ideals

variable (K : Type*) [Field K] [NumberField K]

private abbrev PrimeIdeal := {P : Ideal (𝓞 K) // Prime P}

private noncomputable def rationalPrimeIdeal (p : ℕ) : Ideal ℤ := Ideal.span {(p : ℤ)}

private theorem rationalPrimeIdeal_isPrime {p : ℕ} (hp : p.Prime) :
    (rationalPrimeIdeal p).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)

private theorem rationalPrimeIdeal_isMaximal {p : ℕ} (hp : p.Prime) :
    (rationalPrimeIdeal p).IsMaximal :=
  (rationalPrimeIdeal_isPrime hp).isMaximal (Ideal.span_singleton_eq_bot.not.mpr
    (by exact_mod_cast hp.ne_zero))

private structure PrimeNorm (P : PrimeIdeal K) where
  prime : ℕ
  exponent : ℕ
  prime_isPrime : prime.Prime
  exponent_pos : 0 < exponent
  prime_mem : (prime : 𝓞 K) ∈ P.val
  absNorm_eq : P.val.absNorm = prime ^ exponent

private noncomputable def primeNorm (P : PrimeIdeal K) : PrimeNorm K P := by
  have hP : P.val.IsPrime := Ideal.isPrime_of_prime P.prop
  have : P.val.IsMaximal := hP.isMaximal P.prop.ne_zero
  exact Classical.choice (show Nonempty (PrimeNorm K P) from by
    obtain ⟨p, f, hf, hpMem, hp, hn⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.val
    exact ⟨⟨p, f, hp, hf, hpMem, hn⟩⟩)

private abbrev primeOverType (p : ℕ) := (rationalPrimeIdeal p).primesOver (𝓞 K)

private noncomputable def primeOver (P : PrimeIdeal K) : primeOverType K (primeNorm K P).prime := by
  let a := primeNorm K P
  have hP : P.val.IsPrime := Ideal.isPrime_of_prime P.prop
  have hQ : (rationalPrimeIdeal a.prime).IsMaximal := rationalPrimeIdeal_isMaximal a.prime_isPrime
  have hUnder : (P.val.under ℤ).IsPrime := hP.comap _
  have hle : rationalPrimeIdeal a.prime ≤ P.val.under ℤ := by
    rw [rationalPrimeIdeal, Ideal.span_singleton_le_iff_mem]
    change algebraMap ℤ (𝓞 K) (a.prime : ℤ) ∈ P.val
    simpa using a.prime_mem
  exact ⟨P.val, hP, ⟨hQ.eq_of_le hUnder.ne_top hle⟩⟩

private noncomputable def primeSlotEmbedding (p : ℕ) (hp : p.Prime) :
    primeOverType K p ↪ Fin (Module.finrank ℚ K) := by
  classical
  have : (rationalPrimeIdeal p).IsMaximal := rationalPrimeIdeal_isMaximal hp
  have : (rationalPrimeIdeal p).IsPrime := rationalPrimeIdeal_isPrime hp
  letI : Fintype (primeOverType K p) :=
    (IsDedekindDomain.primesOver_finite (rationalPrimeIdeal p) (𝓞 K)).fintype
  have hcard : Fintype.card (primeOverType K p) ≤ Module.finrank ℚ K := by
    rw [← RingOfIntegers.rank K, ← Ideal.sum_ramification_inertia_eq_finrank (rationalPrimeIdeal p) (𝓞 K)]
    change (Finset.univ : Finset (primeOverType K p)).card ≤ _
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro P _
    have : P.val.IsPrime := P.prop.1
    exact Nat.succ_le_of_lt (mul_pos (Ideal.ramificationIdx_pos P.val ℤ) (Ideal.inertiaDeg_pos P.val ℤ))
  exact (Fintype.equivFin (primeOverType K p)).toEmbedding.trans (Fin.castLEEmb hcard)

private noncomputable def primeSlot (P : PrimeIdeal K) : Fin (Module.finrank ℚ K) :=
  primeSlotEmbedding K (primeNorm K P).prime (primeNorm K P).prime_isPrime (primeOver K P)

private theorem primeSlotEmbedding_val_injective {p q : ℕ} {hp : p.Prime} {hq : q.Prime}
    (P : primeOverType K p) (Q : primeOverType K q) (hpq : p = q)
    (hslot : primeSlotEmbedding K p hp P = primeSlotEmbedding K q hq Q) : P.val = Q.val := by
  subst q
  exact congrArg Subtype.val ((primeSlotEmbedding K p hp).injective hslot)

private theorem primeKey_injective :
    Function.Injective (fun P : PrimeIdeal K => (primeSlot K P, (primeNorm K P).prime)) := by
  intro P Q h
  apply Subtype.ext
  exact primeSlotEmbedding_val_injective K (primeOver K P) (primeOver K Q)
    (congrArg Prod.snd h) (congrArg Prod.fst h)

private noncomputable def idealFactors (I : Ideal (𝓞 K)) : Multiset (PrimeIdeal K) :=
  (UniqueFactorizationMonoid.normalizedFactors I).attach.map fun P =>
    ⟨P.val, UniqueFactorizationMonoid.prime_of_normalized_factor _ P.prop⟩

private theorem idealFactors_map (I : Ideal (𝓞 K)) :
    (idealFactors K I).map Subtype.val = UniqueFactorizationMonoid.normalizedFactors I := by
  simp [idealFactors, Multiset.map_map]

private theorem idealFactors_prod {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ((idealFactors K I).map Subtype.val).prod = I := by
  rw [idealFactors_map]
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors
    (show I ≠ 0 from hI)
  have hunit : (u : Ideal (𝓞 K)) = 1 := (Ideal.isUnit_iff.mp u.isUnit).trans Ideal.one_eq_top.symm
  simpa only [hunit, mul_one] using hu

/-- Encode an ideal as `d` positive integers. A rational prime contributes to
one slot for each prime ideal above it, with the exponent from its ideal norm. -/
noncomputable def idealTuple (I : {I : Ideal (𝓞 K) // I ≠ ⊥}) : Fin (Module.finrank ℚ K) → ℕ :=
  pack (primeSlot K) (fun P => (primeNorm K P).prime) (fun P => (primeNorm K P).exponent)
    (idealFactors K I.val)

theorem idealTuple_ne_zero (I : {I : Ideal (𝓞 K) // I ≠ ⊥}) (i : Fin (Module.finrank ℚ K)) :
    idealTuple K I i ≠ 0 :=
  pack_ne_zero _ _ _ (fun P => (primeNorm K P).prime_isPrime) _ _

theorem idealTuple_injective : Function.Injective (idealTuple K) := by
  intro I J h
  have hFactors : idealFactors K I.val = idealFactors K J.val :=
    pack_injective _ _ _ (fun P => (primeNorm K P).prime_isPrime)
      (fun P => (primeNorm K P).exponent_pos) (primeKey_injective K) h
  apply Subtype.ext
  rw [← idealFactors_prod K I.prop, hFactors, idealFactors_prod K J.prop]

theorem prod_idealTuple (I : {I : Ideal (𝓞 K) // I ≠ ⊥}) :
    (∏ i, idealTuple K I i) = I.val.absNorm := by
  rw [idealTuple, prod_pack]
  calc
    _ = ((idealFactors K I.val).map (fun P => Ideal.absNorm P.val)).prod :=
      congrArg Multiset.prod (Multiset.map_congr rfl fun P _ => (primeNorm K P).absNorm_eq.symm)
    _ = Ideal.absNorm ((idealFactors K I.val).map Subtype.val).prod := by
      rw [map_multiset_prod, Multiset.map_map]
      rfl
    _ = _ := by rw [idealFactors_prod K I.prop]

/-- Coefficientwise domination by the number of ordered `d`-factorizations. -/
theorem idealCount_le_factorTuples {n : ℕ} (hn : 0 < n) :
    Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} ≤
      Nat.card {f : Fin (Module.finrank ℚ K) → ℕ // ∏ i, f i = n} := by
  classical
  let T := {f : Fin (Module.finrank ℚ K) → ℕ // ∏ i, f i = n}
  have bound (f : T) (i : Fin (Module.finrank ℚ K)) : f.val i ≤ n := by
    apply Nat.le_of_dvd hn
    exact (Finset.dvd_prod_of_mem (f := f.val) (Finset.mem_univ i)).trans (dvd_of_eq f.prop)
  have : Finite T := Finite.of_injective
    (fun f : T => fun i : Fin (Module.finrank ℚ K) => (⟨f.val i, (bound f i).trans_lt (Nat.lt_succ_self n)⟩ : Fin (n + 1)))
    (fun f g h => Subtype.ext (funext fun i => congrArg (fun u => (u i).val) h))
  let nz (I : {I : Ideal (𝓞 K) // I.absNorm = n}) : {I : Ideal (𝓞 K) // I ≠ ⊥} :=
    ⟨I.val, fun h => hn.ne' (I.prop.symm.trans (h ▸ Ideal.absNorm_bot))⟩
  let packFixed (I : {I : Ideal (𝓞 K) // I.absNorm = n}) : T :=
    ⟨idealTuple K (nz I), (prod_idealTuple K (nz I)).trans I.prop⟩
  exact Nat.card_le_card_of_injective packFixed (fun I J h => by
    have h' : idealTuple K (nz I) = idealTuple K (nz J) := congrArg Subtype.val h
    exact Subtype.ext (congrArg (fun x => x.val : {I : Ideal (𝓞 K) // I ≠ ⊥} → Ideal (𝓞 K))
      (idealTuple_injective K h')))

private theorem tsum_prod_fin {α : Type*} (w : α → ℝ≥0∞) (d : ℕ) :
    (∑' f : Fin d → α, ∏ i, w (f i)) = (∑' a, w a) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => α)).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod', pow_succ']
    simp only [ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right]

/-- The ideal-norm Dirichlet series is dominated by the `d`th power of the
ordinary Dirichlet series. Both sides are expressed as nonnegative sums. -/
theorem tsum_idealNorm_rpow_le (s : ℝ) :
    (∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, ENNReal.ofReal ((I.val.absNorm : ℝ) ^ (-s))) ≤
      (∑' n : ℕ, ENNReal.ofReal ((n : ℝ) ^ (-s))) ^ Module.finrank ℚ K := by
  let w (n : ℕ) := ENNReal.ofReal ((n : ℝ) ^ (-s))
  have hterm (I : {I : Ideal (𝓞 K) // I ≠ ⊥}) :
      w I.val.absNorm = ∏ i, w (idealTuple K I i) := by
    simp only [w]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _),
      Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _) _, ← Nat.cast_prod, prod_idealTuple]
  change (∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, w I.val.absNorm) ≤ (∑' n, w n) ^ _
  simp only [hterm, ← tsum_prod_fin]
  exact ENNReal.tsum_comp_le_tsum_of_injective (idealTuple_injective K) (fun f => ∏ i, w (f i))

/-- Group a nonnegative weight on nonzero ideals by the integer norm. -/
theorem tsum_idealNorm_eq_tsum_count (w : ℕ → ℝ≥0∞) (h0 : w 0 = 0) :
    (∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, w I.val.absNorm) =
    ∑' n, (Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} : ℝ≥0∞) * w n := by
  let g (I : Ideal (𝓞 K)) := I.absNorm
  let f (I : Ideal (𝓞 K)) := w (g I)
  have hsupport : Function.support f ⊆ {I : Ideal (𝓞 K) | I ≠ ⊥} := by
    intro I hI h
    exact hI (by simp [f, g, h, h0])
  calc
    _ = ∑' I, f I := tsum_subtype_eq_of_support_subset hsupport
    _ = _ := by
      rw [← ENNReal.tsum_fiberwise f g]
      refine tsum_congr fun n => ?_
      change (∑' I : {I : Ideal (𝓞 K) // I.absNorm = n}, w I.val.absNorm) = _
      let : Fintype {I : Ideal (𝓞 K) // I.absNorm = n} :=
        (Ideal.finite_setOfPred_absNorm_eq n).fintype
      simp [fun I : {I : Ideal (𝓞 K) // I.absNorm = n} => I.prop,
        tsum_fintype, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card]

/-- At real `s > 1`, the Dedekind zeta value is bounded by the `d`th
power of the Riemann zeta value. -/
theorem dedekindZeta_re_le_riemannZeta_re_pow {s : ℝ} (hs : 1 < s) :
    (dedekindZeta K (s : ℂ)).re ≤ (riemannZeta (s : ℂ)).re ^ Module.finrank ℚ K := by
  let b (n : ℕ) : ℝ := (n : ℝ) ^ (-s)
  let count (n : ℕ) := Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}
  let a (n : ℕ) : ℝ := (count n : ℝ) * b n
  have hb0 : b 0 = 0 := by simp [b, Real.zero_rpow (neg_ne_zero.mpr (zero_lt_one.trans hs).ne')]
  have hb (n : ℕ) : 0 ≤ b n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ha (n : ℕ) : 0 ≤ a n := mul_nonneg (Nat.cast_nonneg _) (hb n)
  have hbSummable : Summable b := Real.summable_nat_rpow.mpr (by linarith)
  have hB : (∑' n, ENNReal.ofReal (b n)) ^ Module.finrank ℚ K ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hb hbSummable,
      ← ENNReal.ofReal_pow (tsum_nonneg hb)]
    exact ENNReal.ofReal_ne_top
  have hA : (∑' n, ENNReal.ofReal (a n)) ≤
      (∑' n, ENNReal.ofReal (b n)) ^ Module.finrank ℚ K := by
    have hterm (n : ℕ) : ENNReal.ofReal (a n) = (count n : ℝ≥0∞) * ENNReal.ofReal (b n) := by
      simp [a, ENNReal.ofReal_mul (Nat.cast_nonneg (count n))]
    simp only [hterm]
    rw [← tsum_idealNorm_eq_tsum_count K (fun n => ENNReal.ofReal (b n)) (by simp [hb0])]
    exact tsum_idealNorm_rpow_le K s
  have haSummable : Summable a := by
    simpa only [ENNReal.toReal_ofReal (ha _)] using
      ENNReal.summable_toReal (ne_top_of_le_ne_top hB hA)
  have hDed : dedekindZeta K (s : ℂ) = ((∑' n, a n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, dedekindZeta, LSeries]
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · subst n
      simp [a, hb0]
    · rw [LSeries.term_of_ne_zero hn]
      simp [a, b, count, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv,
        Complex.ofReal_cpow (Nat.cast_nonneg n)]
  have hRiem : riemannZeta (s : ℂ) = ((∑' n, b n : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hs), Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    simp [b, Real.rpow_neg (Nat.cast_nonneg n), one_div, Complex.ofReal_cpow (Nat.cast_nonneg n)]
  rw [hDed, hRiem, Complex.ofReal_re, Complex.ofReal_re]
  rw [← ENNReal.ofReal_tsum_of_nonneg ha haSummable,
    ← ENNReal.ofReal_tsum_of_nonneg hb hbSummable, ← ENNReal.ofReal_pow (tsum_nonneg hb)] at hA
  exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (tsum_nonneg hb) _)).mp hA

end Ideals
end SawinDedekindAux

#print axioms SawinDedekindAux.idealTuple_ne_zero
#print axioms SawinDedekindAux.idealTuple_injective
#print axioms SawinDedekindAux.prod_idealTuple
#print axioms SawinDedekindAux.idealCount_le_factorTuples
#print axioms SawinDedekindAux.tsum_idealNorm_rpow_le
#print axioms SawinDedekindAux.tsum_idealNorm_eq_tsum_count
#print axioms SawinDedekindAux.dedekindZeta_re_le_riemannZeta_re_pow
