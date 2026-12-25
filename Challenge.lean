module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.Tactic.MkIffOfInductiveProp

@[expose] public section

/-!
# Rotkiewicz's Theorem on Squarefree Mersenne Numbers & Non-Wieferich Primes (statement)

Trusted statement surface matching `FormalConjecturesForMathlib.NumberTheory.WieferichPrime`
and the Rotkiewicz (1965) Mersenne–Wieferich theorems verbatim.
-/

/-- Wieferich prime to base `a`: `p.Prime ∧ p ^ 2 ∣ a ^ (p - 1) - 1`. -/
@[mk_iff]
structure IsWieferichPrimeBase (a p : ℕ) : Prop where
  prime : p.Prime
  sq_dvd_pow_sub_one : p ^ 2 ∣ a ^ (p - 1) - 1

abbrev IsWieferichPrime (p : ℕ) : Prop := IsWieferichPrimeBase 2 p

namespace Mersenne

theorem sq_dvd_mersenne_iff_isWieferichPrime
    {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hdvd : p ∣ mersenne q) :
    p ^ 2 ∣ mersenne q ↔ IsWieferichPrime p := by
  sorry

theorem rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne :
    {n : ℕ | Squarefree (mersenne n)}.Infinite →
      {p : ℕ | p.Prime ∧ ¬ IsWieferichPrime p}.Infinite := by
  sorry

end Mersenne
