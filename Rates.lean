import Mathlib

/-! Quantitative induction in Sections 10 and 11 of Meng's manuscript. -/

namespace DyadicRates
open Finset

variable (g : ℕ → ℕ)

def A (m : ℕ) := g (2 ^ m)
def S (m : ℕ) := ∑ n ∈ Ico 1 (2 ^ m), g n
def I (m p : ℕ) := g (p * 2 ^ (m - 1)) +
  ∑ n ∈ (Ico (2 ^ m + 1) (2 ^ (m + 1))).erase (3 * 2 ^ (m - 1)), g n

def Fast (m k x a : ℕ) := x ^ k * 2 ^ (m ^ 2) < a ^ k

lemma split (m : ℕ) (hm : 1 ≤ m) : S g (m + 1) = S g m + A g m + I g m 3 := by
  have h : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h' : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
  have ht : 3 * 2 ^ (m - 1) ∈ Ico (2 ^ m + 1) (2 ^ (m + 1)) := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    rw [mem_Ico, Nat.succ_sub_one, pow_succ, pow_succ]
    omega
  unfold S A I
  rw [add_sum_erase _ _ ht, ← sum_Ico_consecutive g (show 1 ≤ 2 ^ m + 1 by omega) h',
    sum_Ico_succ_top h]

lemma weaken {m k x y a : ℕ} (le : x ≤ y) (h : Fast m k y a) : Fast m k x a :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le k)) h

lemma strict {m k x a : ℕ} (h : Fast m k x a) : x < a := by
  by_contra! e
  exact (not_le_of_gt h) ((Nat.pow_le_pow_left e k).trans
    (Nat.le_mul_of_pos_right _ (by positivity)))

theorem tail (base : S g 11 < 2 * A g 10)
    (first : ∀ m, 11 ≤ m → Fast m 20 (2 * A g (m - 1)) (A g m))
    (second : ∀ m, 11 ≤ m → ∀ p : ℕ, p.Prime → 2 < p →
      Fast m 50 (2 * A g (m - 1) + I g m p) (A g m))
    (m : ℕ) (hm : 11 ≤ m) :
    Fast m 20 (S g m) (A g m) ∧ ∀ p : ℕ, p.Prime → 2 < p →
      Fast m 50 (S g m + I g m p) (A g m) ∧
      Fast m 50 (g (p * 2 ^ (m - 1))) (A g m) := by
  have bound : S g m < 2 * A g (m - 1) := by
    induction m, hm using Nat.le_induction with
    | base => exact base
    | succ n hn ih =>
      have h := strict (second n hn 3 (by decide) (by decide))
      rw [split g n (by omega), Nat.add_sub_cancel]
      omega
  refine ⟨weaken bound.le (first m hm), fun p hp h2 => ?_⟩
  have h := weaken (Nat.add_le_add_right bound.le _) (second m hm p hp h2)
  exact ⟨h, weaken (by unfold I; omega) h⟩

#print axioms tail
end DyadicRates
