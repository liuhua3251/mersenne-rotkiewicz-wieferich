# Rotkiewicz's Theorem on Squarefree Mersenne Numbers & Non-Wieferich Primes

A Lean 4 (`v4.36.0`) / Mathlib formalization of Rotkiewicz's (1965) theorems connecting Mersenne numbers `mersenne n = 2 ^ n - 1` and Wieferich primes (`p ^ 2 ∣ 2 ^ (p - 1) - 1`):

- **`Mersenne.sq_dvd_mersenne_iff_isWieferichPrime`**: for primes `q` and `p` with `p ∣ mersenne q`, `p ^ 2 ∣ mersenne q ↔ IsWieferichPrime p`.
- **`Mersenne.rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne`**: if `{n : ℕ | Squarefree (mersenne n)}` is infinite, then `{p : ℕ | p.Prime ∧ ¬ IsWieferichPrime p}` is infinite.

## Layout

- `Challenge.lean`: verbatim `IsWieferichPrimeBase`, `IsWieferichPrime`, and target statements in `namespace Mersenne`.
- `MersenneRotkiewiczWieferich/OrderLift.lean`: elementary binomial lifting modulo `p ^ 2` in `ℕ`, `mersenne d ∣ mersenne n` when `d ∣ n`, and `p ∣ mersenne d ↔ (2 : ZMod p) ^ d = 1`.
- `MersenneRotkiewiczWieferich/Rotkiewicz.lean`: proves the prime-exponent equivalence, shows every prime factor of a squarefree `mersenne n` is non-Wieferich, and derives infinitude via `Nat.prod_primeFactors_of_squarefree`.
- `Solution.lean`: identical public imports and definitions as `Challenge.lean` (importing the library privately), proving both theorems with standard axioms only (`propext`, `Quot.sound`, `Classical.choice`).

## Verification

```bash
python3 scripts/check-lean-sources.py
palomar-kit check --full
```

## License

Apache-2.0 — see [LICENSE](LICENSE).
