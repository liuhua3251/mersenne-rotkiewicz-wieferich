module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Set.Finite.Basic
public import MersenneRotkiewiczWieferich.OrderLift

@[expose] public section

/-!
# Rotkiewicz's Theorem on Squarefree Mersenne Numbers and Non-Wieferich Primes

Proves:
1. For primes `q` and `p` with `p ∣ mersenne q`, `p ^ 2 ∣ mersenne q` iff `p` is a
   Wieferich prime (`p ^ 2 ∣ 2 ^ (p - 1) - 1`).
2. Every prime divisor of any squarefree Mersenne number `mersenne n` is non-Wieferich.
3. If infinitely many Mersenne numbers are squarefree, then there are infinitely many
   non-Wieferich primes (Rotkiewicz 1965).
-/

namespace MersenneRotkiewiczWieferich.Internal

/-- Part 1 (prime exponent `q`): if `q` and `p` are prime and `p ∣ mersenne q`, then
`p ^ 2 ∣ mersenne q ↔ p ^ 2 ∣ 2 ^ (p - 1) - 1`. -/
theorem sq_dvd_mersenne_iff_wieferich_cond {q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hdvd : p ∣ mersenne q) :
    p ^ 2 ∣ mersenne q ↔ p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  have hp2 : p ≠ 2 := prime_ne_two_of_dvd_mersenne hp hq.ne_zero hdvd
  have : Fact p.Prime := ⟨hp⟩
  have h2q : (2 : ZMod p) ^ q = 1 := dvd_mersenne_iff_two_pow_eq_one_zmod.mp hdvd
  have hOrdDvdQ : orderOf (2 : ZMod p) ∣ q := orderOf_dvd_iff_pow_eq_one.mpr h2q
  have hOrdNeOne : orderOf (2 : ZMod p) ≠ 1 := by
    intro h1
    have hPow := pow_orderOf_eq_one (2 : ZMod p)
    rw [h1, pow_one] at hPow
    exact two_ne_one_zmod hp hPow
  have hOrdEqQ : orderOf (2 : ZMod p) = q :=
    (hq.eq_one_or_self_of_dvd _ hOrdDvdQ).resolve_left hOrdNeOne
  have hFlt : (2 : ZMod p) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (two_ne_zero_zmod hp hp2)
  have hQDvd : q ∣ p - 1 := hOrdEqQ ▸ orderOf_dvd_iff_pow_eq_one.mpr hFlt
  exact sq_dvd_mersenne_iff_sq_dvd_pow_sub_one hp hq.pos hQDvd hdvd

/-- Every prime divisor of a squarefree Mersenne number `mersenne n` fails the
Wieferich condition `p ^ 2 ∣ 2 ^ (p - 1) - 1`. -/
lemma not_wieferich_cond_of_prime_dvd_squarefree_mersenne {n p : ℕ}
    (hsq : Squarefree (mersenne n)) (hp : p.Prime) (hdvd : p ∣ mersenne n) :
    ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1) := by
  have hn : n ≠ 0 := by
    intro h0
    subst h0
    exact hsq.ne_zero mersenne_zero
  have hp2 : p ≠ 2 := prime_ne_two_of_dvd_mersenne hp hn hdvd
  have : Fact p.Prime := ⟨hp⟩
  let d : ℕ := orderOf (2 : ZMod p)
  have hdDvdN : d ∣ n :=
    orderOf_dvd_iff_pow_eq_one.mpr (dvd_mersenne_iff_two_pow_eq_one_zmod.mp hdvd)
  have hdPos : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro hd0
    have : 0 ∣ n := hd0 ▸ hdDvdN
    exact hn (zero_dvd_iff.mp this)
  have hdDvdP1 : d ∣ p - 1 :=
    orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one (two_ne_zero_zmod hp hp2))
  have hpDvdMd : p ∣ mersenne d :=
    dvd_mersenne_iff_two_pow_eq_one_zmod.mpr (pow_orderOf_eq_one (2 : ZMod p))
  intro hWief
  have hSqMd : p ^ 2 ∣ mersenne d :=
    (sq_dvd_mersenne_iff_sq_dvd_pow_sub_one hp hdPos hdDvdP1 hpDvdMd).mpr hWief
  have hSqMn : p * p ∣ mersenne n := by
    rw [← sq]
    exact hSqMd.trans (mersenne_dvd_mersenne_of_dvd hdDvdN)
  exact Nat.squarefree_iff_prime_squarefree.mp hsq p hp hSqMn

/-- Rotkiewicz's theorem (1965): if infinitely many Mersenne numbers are squarefree,
then infinitely many primes fail the Wieferich condition. -/
theorem rotkiewicz_infinite_non_wieferich_internal :
    {n : ℕ | Squarefree (mersenne n)}.Infinite →
      {p : ℕ | p.Prime ∧ ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)}.Infinite := by
  intro hInf hFin
  let S : Finset ℕ := hFin.toFinset
  let B : ℕ := ∏ p ∈ S, p
  have hBPos : 0 < B :=
    Finset.prod_pos (fun p hpS => (hFin.mem_toFinset.mp hpS).1.pos)
  have hSub : {n : ℕ | Squarefree (mersenne n)} ⊆ (Finset.range (B + 1) : Set ℕ) := by
    intro n hsq
    have hFactorsSub : (mersenne n).primeFactors ⊆ S := by
      intro p hpF
      have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hpF
      have hpDvd : p ∣ mersenne n := Nat.dvd_of_mem_primeFactors hpF
      have hNotW : ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1) :=
        not_wieferich_cond_of_prime_dvd_squarefree_mersenne hsq hpPrime hpDvd
      exact hFin.mem_toFinset.mpr ⟨hpPrime, hNotW⟩
    have hMnDvdB : mersenne n ∣ B := by
      rw [← Nat.prod_primeFactors_of_squarefree hsq]
      exact Finset.prod_dvd_prod_of_subset _ _ id hFactorsSub
    have hMnLeB : mersenne n ≤ B := Nat.le_of_dvd hBPos hMnDvdB
    have hNLeMn : n ≤ mersenne n := by
      have hLt : n < 2 ^ n := Nat.lt_two_pow_self
      dsimp [mersenne]
      omega
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  exact hInf ((Finset.range (B + 1)).finite_toSet.subset hSub)

end MersenneRotkiewiczWieferich.Internal
