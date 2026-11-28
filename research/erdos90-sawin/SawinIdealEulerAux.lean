import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Multiset.Filter
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! Absolute convergence permits the Euler product expansion over finite
multisets of prime ideals. -/

open Filter NumberField UniqueFactorizationMonoid
open scoped NumberField Topology

namespace SawinIdealEulerAux

section Multisets

variable {α : Type*}

private def multisetTerm (a : α → ℂ) (m : Multiset α) : ℂ :=
  (m.map a).prod

private abbrev Supported (S : Finset α) :=
  {m : Multiset α // ∀ x ∈ m, x ∈ S}

private def insertSupportedEquiv [DecidableEq α] (S : Finset α) (p : α) (hp : p ∉ S) :
    ℕ × Supported S ≃ Supported (insert p S) where
  toFun nm := ⟨Multiset.replicate nm.1 p + nm.2.val, by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact Finset.mem_insert.mpr (Or.inl (Multiset.eq_of_mem_replicate hx))
    · exact Finset.mem_insert.mpr (Or.inr (nm.2.prop x hx))⟩
  invFun m := (m.val.count p, ⟨m.val.filter (· ≠ p), by
    intro x hx
    obtain ⟨hx, hxp⟩ := Multiset.mem_filter.mp hx
    exact (Finset.mem_insert.mp (m.prop x hx)).resolve_left hxp⟩)
  left_inv := by
    rintro ⟨n, m⟩
    have hmem : p ∉ m.val := fun h => hp (m.prop p h)
    apply Prod.ext
    · change (Multiset.replicate n p + m.val).count p = n
      rw [Multiset.count_add, Multiset.count_replicate_self,
        Multiset.count_eq_zero_of_notMem hmem, add_zero]
    · apply Subtype.ext
      change (Multiset.replicate n p + m.val).filter (· ≠ p) = m.val
      rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr
        (fun x hx hxp => hxp (Multiset.eq_of_mem_replicate hx)),
        Multiset.filter_eq_self.mpr (fun x hx => show x ≠ p from
          fun hxp => hmem (hxp ▸ hx)), zero_add]
  right_inv m := by
    apply Subtype.ext
    change Multiset.replicate (m.val.count p) p + m.val.filter (· ≠ p) = m.val
    rw [← Multiset.filter_eq', Multiset.filter_add_not]

set_option maxHeartbeats 800000 in
private theorem hasSum_supported (a : α → ℂ) (ha : ∀ i, ‖a i‖ < 1)
    (h : Summable fun m : Multiset α => ‖multisetTerm a m‖) (S : Finset α) :
    HasSum (fun m : Supported S => multisetTerm a m.val) (∏ i ∈ S, (1 - a i)⁻¹) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    let : Unique (Supported (∅ : Finset α)) :=
      { default := ⟨0, by simp⟩
        uniq := fun m => Subtype.ext (Multiset.eq_zero_iff_forall_notMem.mpr
          (fun x hx => Finset.notMem_empty x (m.prop x hx))) }
    rw [Finset.prod_empty]
    convert (hasSum_unique (fun m : Supported (∅ : Finset α) => multisetTerm a m.val)) using 1
    change 1 = (Multiset.map a 0).prod
    simp
  | insert p S hp ih =>
    rw [Finset.prod_insert hp]
    let e := insertSupportedEquiv S p hp
    have hpSum := hasSum_geometric_of_norm_lt_one (ha p)
    have heq (nm : ℕ × Supported S) :
        multisetTerm a (e nm).val = a p ^ nm.1 * multisetTerm a nm.2.val := by
      change multisetTerm a (Multiset.replicate nm.1 p + nm.2.val) =
        a p ^ nm.1 * multisetTerm a nm.2.val
      simp only [multisetTerm, Multiset.map_add, Multiset.prod_add,
        Multiset.map_replicate, Multiset.prod_replicate]
    have hnorm : Summable (fun nm : ℕ × Supported S => ‖multisetTerm a (e nm).val‖) :=
      h.comp_injective (Subtype.val_injective.comp e.injective)
    have hmul : Summable (fun nm : ℕ × Supported S => a p ^ nm.1 * multisetTerm a nm.2.val) :=
      (hnorm.congr (fun nm => congrArg norm (heq nm))).of_norm
    have hpair : HasSum (fun nm : ℕ × Supported S => a p ^ nm.1 * multisetTerm a nm.2.val)
        ((1 - a p)⁻¹ * ∏ i ∈ S, (1 - a i)⁻¹) :=
      HasSum.mul (f := fun n : ℕ => a p ^ n) (g := fun m : Supported S => multisetTerm a m.val)
        (s := (1 - a p)⁻¹) (t := ∏ i ∈ S, (1 - a i)⁻¹) hpSum ih hmul
    exact e.hasSum_iff.mp (hpair.congr_fun heq)

/-- A summable series indexed by finite multisets factors into the product of
the geometric series indexed by individual entries. -/
theorem hasProd_multiset (a : α → ℂ) (ha : ∀ i, ‖a i‖ < 1)
    (h : Summable fun m : Multiset α => ‖(m.map a).prod‖) :
    HasProd (fun i => (1 - a i)⁻¹) (∑' m : Multiset α, (m.map a).prod) := by
  classical
  let supp (S : Finset α) : Set (Multiset α) := {m | ∀ i ∈ m, i ∈ S}
  let f (S : Finset α) (m : Multiset α) := (supp S).indicator (multisetTerm a) m
  have hpoint (m : Multiset α) : Tendsto (fun S => f S m) atTop (𝓝 (multisetTerm a m)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop m.toFinset] with S hS
    have hm : m ∈ supp S := fun i hi => hS (Multiset.mem_toFinset.mpr hi)
    exact (Set.indicator_of_mem hm _).symm
  have hdom : ∀ᶠ S in (atTop : Filter (Finset α)), ∀ m, ‖f S m‖ ≤ ‖multisetTerm a m‖ := by
    exact Eventually.of_forall fun S m => by
      change ‖(supp S).indicator (multisetTerm a) m‖ ≤ _
      by_cases hm : m ∈ supp S
      · rw [Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm, norm_zero]
        exact norm_nonneg _
  have ht := tendsto_tsum_of_dominated_convergence h hpoint hdom
  change Tendsto (fun S : Finset α => ∏ i ∈ S, (1 - a i)⁻¹) atTop
    (𝓝 (∑' m : Multiset α, multisetTerm a m))
  refine ht.congr' (Eventually.of_forall (fun S => ?_))
  change (∑' m : Multiset α, f S m) = _
  rw [← tsum_subtype]
  exact (hasSum_supported a ha h S).tsum_eq

end Multisets

section Ideals

variable (K : Type*) [Field K] [NumberField K]

abbrev PrimeIdeal := {p : Ideal (𝓞 K) // Prime p}
abbrev NonzeroIdeal := {I : Ideal (𝓞 K) // I ≠ 0}

private noncomputable def primeFactors (I : Ideal (𝓞 K)) : Multiset (PrimeIdeal K) :=
  (normalizedFactors I).attach.map fun p => ⟨p.val, prime_of_normalized_factor _ p.prop⟩

private theorem primeFactors_map (I : Ideal (𝓞 K)) :
    (primeFactors K I).map Subtype.val = normalizedFactors I := by
  simp [primeFactors, Multiset.map_map]

/-- Unique factorization identifies nonzero integral ideals with finite
multisets of prime ideals. -/
private noncomputable def idealFactorEquiv : Multiset (PrimeIdeal K) ≃ NonzeroIdeal K where
  toFun m := ⟨(m.map Subtype.val).prod, Multiset.prod_ne_zero fun h => by
    obtain ⟨p, _, hp⟩ := Multiset.mem_map.mp h
    exact p.prop.ne_zero hp⟩
  invFun I := primeFactors K I.val
  left_inv m := by
    apply (Multiset.map_injective Subtype.val_injective)
    rw [primeFactors_map, normalizedFactors_prod_eq, Multiset.map_map]
    · exact Multiset.map_congr rfl (fun _ _ => normalize_eq _)
    · intro p hp
      obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hp
      exact q.prop.irreducible
  right_inv I := by
    apply Subtype.ext
    change ((primeFactors K I.val).map Subtype.val).prod = I.val
    rw [primeFactors_map, Ideal.prod_normalizedFactors_eq_self I.prop]

/-- For a multiplicative weight whose ideal sum converges absolutely, the
Euler product over nonzero prime ideals converges to that sum. -/
theorem hasProd_idealSum (w : Ideal (𝓞 K) →* ℂ)
    (hprime : ∀ p : PrimeIdeal K, ‖w p.val‖ < 1)
    (h : Summable fun I : NonzeroIdeal K => ‖w I.val‖) :
    HasProd (fun p : PrimeIdeal K => (1 - w p.val)⁻¹) (∑' I : NonzeroIdeal K, w I.val) := by
  let e := idealFactorEquiv K
  have hterm (m : Multiset (PrimeIdeal K)) : w (e m).val = (m.map (fun p => w p.val)).prod := by
    change w (m.map Subtype.val).prod = _
    rw [map_multiset_prod, Multiset.map_map]
    rfl
  have hM : Summable fun m : Multiset (PrimeIdeal K) => ‖(m.map (fun p => w p.val)).prod‖ := by
    exact (h.comp_injective e.injective).congr (fun m => congrArg norm (hterm m))
  have hp := hasProd_multiset (fun p : PrimeIdeal K => w p.val) hprime hM
  rw [← e.tsum_eq]
  simpa only [hterm] using hp

end Ideals

end SawinIdealEulerAux

#print axioms SawinIdealEulerAux.hasProd_multiset
#print axioms SawinIdealEulerAux.hasProd_idealSum
