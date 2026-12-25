module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.Tactic

@[expose] public section

/-!
# Order and Binomial Lifting Lemmas for Mersenne Numbers

Provides elementary lifting lemmas connecting divisibility by `p ^ 2` in
`mersenne d = 2 ^ d - 1` and in the Fermat quotient `2 ^ (p - 1) - 1` whenever
`d ∣ p - 1` and `p ∣ mersenne d`, without needing `ZMod (p ^ 2)` or `padicValNat`.
-/

namespace MersenneRotkiewiczWieferich.Internal

/-- Elementary binomial expansion mod `p ^ 2` in `ℕ`:
`(1 + p * t) ^ k = 1 + k * p * t + p ^ 2 * q` for some `q : ℕ`. -/
lemma exists_pow_one_add_mul_eq (p t k : ℕ) :
    ∃ q : ℕ, (1 + p * t) ^ k = 1 + k * p * t + p ^ 2 * q := by
  induction k with
  | zero =>
    exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨k * t ^ 2 + q + p * t * q, ?_⟩
    rw [pow_succ', hq]
    ring

/-- If `d ∣ n`, then `mersenne d ∣ mersenne n`. -/
lemma mersenne_dvd_mersenne_of_dvd {d n : ℕ} (h : d ∣ n) :
    mersenne d ∣ mersenne n := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ (d * k) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hEq : mersenne (d * (k + 1)) = 2 ^ d * mersenne (d * k) + mersenne d := by
      dsimp [mersenne]
      rw [Nat.mul_succ, pow_add, mul_comm (2 ^ (d * k)) (2 ^ d)]
      have hmul : 2 ^ d * (2 ^ (d * k) - 1) = 2 ^ d * 2 ^ (d * k) - 2 ^ d :=
        by rw [Nat.mul_sub_left_distrib, mul_one]
      have hle : 2 ^ d ≤ 2 ^ d * 2 ^ (d * k) := Nat.le_mul_of_pos_right _ h1
      rw [hmul]
      omega
    rw [hEq]
    exact dvd_add (dvd_mul_of_dvd_right ih (2 ^ d)) dvd_rfl

/-- Any prime dividing `mersenne n` for `n ≠ 0` is odd (not equal to `2`). -/
lemma prime_ne_two_of_dvd_mersenne {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hdvd : p ∣ mersenne n) : p ≠ 2 := by
  intro hEq
  subst hEq
  have hOdd : Odd (mersenne n) := mersenne_odd.mpr hn
  exact (Nat.not_even_iff_odd.mpr hOdd) (even_iff_two_dvd.mpr hdvd)

/-- For an odd prime `p`, `(2 : ZMod p) ≠ 0`. -/
lemma two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h0
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
  exact hp2 (le_antisymm hle hp.two_le)

/-- For any prime `p`, `(2 : ZMod p) ≠ 1`. -/
lemma two_ne_one_zmod {p : ℕ} (hp : p.Prime) : (2 : ZMod p) ≠ 1 := by
  intro h1
  have h0 : ((1 : ℕ) : ZMod p) = 0 := by
    have : (1 : ZMod p) + 1 = 0 + 1 := by simpa [one_add_one_eq_two] using h1
    simpa using add_right_cancel this
  have hd : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp h0
  exact hp.not_dvd_one hd

/-- Divisibility `p ∣ mersenne d` is equivalent to `(2 : ZMod p) ^ d = 1`. -/
lemma dvd_mersenne_iff_two_pow_eq_one_zmod {p d : ℕ} :
    p ∣ mersenne d ↔ (2 : ZMod p) ^ d = 1 := by
  constructor
  · intro hdvd
    obtain ⟨t, ht⟩ := hdvd
    have hEq : 2 ^ d = p * t + 1 := by
      rw [← succ_mersenne d, ht]
    have hCast : ((2 ^ d : ℕ) : ZMod p) = ((p * t + 1 : ℕ) : ZMod p) :=
      congrArg (fun x : ℕ => (x : ZMod p)) hEq
    simpa [ZMod.natCast_self] using hCast
  · intro hpow
    have hCast : ((mersenne d + 1 : ℕ) : ZMod p) = 1 := by
      rw [succ_mersenne d]
      simpa using hpow
    have hZero : ((mersenne d : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add, Nat.cast_one] at hCast
      exact add_right_cancel (hCast.trans (zero_add (1 : ZMod p)).symm)
    exact (ZMod.natCast_eq_zero_iff (mersenne d) p).mp hZero

/-- Core lifting equivalence: if `p` is prime, `0 < d`, `d ∣ p - 1`, and
`p ∣ mersenne d`, then `p ^ 2 ∣ mersenne d ↔ p ^ 2 ∣ 2 ^ (p - 1) - 1`. -/
lemma sq_dvd_mersenne_iff_sq_dvd_pow_sub_one {p d : ℕ} (hp : p.Prime)
    (hd_pos : 0 < d) (hd_dvd : d ∣ p - 1) (hpm : p ∣ mersenne d) :
    p ^ 2 ∣ mersenne d ↔ p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  obtain ⟨t, ht⟩ := hpm
  obtain ⟨k, hk⟩ := hd_dvd
  have h2d : 2 ^ d = 1 + p * t := by
    have := succ_mersenne d
    omega
  have hk_pos : 0 < k := by
    have hp2 : 2 ≤ p := hp.two_le
    by_contra hk0
    have hkZero : k = 0 := by omega
    rw [hkZero, mul_zero] at hk
    omega
  have hk_lt : k < p := by
    have hle : k ≤ d * k := Nat.le_mul_of_pos_left k hd_pos
    have hp2 : 2 ≤ p := hp.two_le
    omega
  obtain ⟨q, hq⟩ := exists_pow_one_add_mul_eq p t k
  have hPowSub : 2 ^ (p - 1) - 1 = k * p * t + p ^ 2 * q := by
    have hPow : 2 ^ (p - 1) = 1 + (k * p * t + p ^ 2 * q) := by
      calc
        2 ^ (p - 1) = 2 ^ (d * k) := by rw [hk]
        _ = (2 ^ d) ^ k := by rw [pow_mul]
        _ = (1 + p * t) ^ k := by rw [h2d]
        _ = 1 + (k * p * t + p ^ 2 * q) := by rw [hq, add_assoc]
    rw [hPow, Nat.add_sub_cancel_left]
  have hNotDvdK : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt hk_pos hk_lt
  rw [hPowSub, Nat.dvd_add_left ⟨q, rfl⟩]
  have hEq1 : p ^ 2 ∣ k * p * t ↔ p ∣ k * t := by
    rw [sq, show k * p * t = p * (k * t) by ring]
    exact mul_dvd_mul_iff_left hp.ne_zero
  have hEq2 : p ∣ k * t ↔ p ∣ t := by
    constructor
    · intro h
      exact (hp.dvd_mul.mp h).resolve_left hNotDvdK
    · intro h
      exact dvd_mul_of_dvd_right h k
  have hEq3 : p ∣ t ↔ p ^ 2 ∣ mersenne d := by
    rw [ht, sq]
    exact (mul_dvd_mul_iff_left hp.ne_zero).symm
  exact (hEq3.symm.trans hEq2.symm).trans hEq1.symm

end MersenneRotkiewiczWieferich.Internal
