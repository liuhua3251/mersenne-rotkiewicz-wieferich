module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.Tactic.MkIffOfInductiveProp

import MersenneRotkiewiczWieferich

@[expose] public section

/-!
# Rotkiewicz's Theorem on Squarefree Mersenne Numbers & Non-Wieferich Primes (solution)

Restates `Challenge.lean` verbatim and proves both theorems from
`MersenneRotkiewiczWieferich.Internal` with standard axioms only.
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
  rw [IsWieferichPrime, isWieferichPrimeBase_iff]
  have h := MersenneRotkiewiczWieferich.Internal.sq_dvd_mersenne_iff_wieferich_cond hq hp hdvd
  exact ⟨fun hsq => ⟨hp, h.mp hsq⟩, fun hw => h.mpr hw.2⟩

theorem rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne :
    {n : ℕ | Squarefree (mersenne n)}.Infinite →
      {p : ℕ | p.Prime ∧ ¬ IsWieferichPrime p}.Infinite := by
  intro hInf
  have hRaw :=
    MersenneRotkiewiczWieferich.Internal.rotkiewicz_infinite_non_wieferich_internal hInf
  have hEq :
      {p : ℕ | p.Prime ∧ ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)} =
      {p : ℕ | p.Prime ∧ ¬ IsWieferichPrime p} := by
    ext p
    simp only [Set.mem_ofPred_eq, IsWieferichPrime, isWieferichPrimeBase_iff]
    exact ⟨fun ⟨hp, hnot⟩ => ⟨hp, fun hw => hnot hw.2⟩,
      fun ⟨hp, hnot⟩ => ⟨hp, fun hsq => hnot ⟨hp, hsq⟩⟩⟩
  rwa [← hEq]

end Mersenne
