import FormalConjectures.ErdosProblems.«1160»

/-!
A reduction of both pinned statements to the inputs of the explicit proof.

The only group-theoretic premises are the census through order 2000,
the bound for orders 2001 to 2047, and the interval estimate for m ≥ 11.
We use the types of the original open declarations without invoking them.
-/

namespace DyadicBridge

open Erdos1160 Filter

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/- Read just the first two columns of the 2000 small-order rows.
The elaborator produces a literal list of natural numbers. -/
open Lean Elab Term in
elab "orderCounts" : term => do
  let raw := include_str "paper"/"anc"/"census.txt"
  let lines := (raw.splitOn "\n").take 2000
  let mut counts := #[0]
  for line in lines do
    let [n, g] := line.splitOn " " | throwError "Bad census row"
    unless n.toNat? == some counts.size do throwError "Bad order"
    let some a := g.toNat? | throwError "Bad count"
    counts := counts.push a
  unless counts.size == 2001 do throwError "Incomplete table"
  return toExpr counts.toList

def data : List ℕ := orderCounts

def entry (n : ℕ) := data.getD n 0

def cumulative (n : ℕ) := (data.take n).sum

theorem full_length : data.length = 2001 := by decide +kernel
theorem full_sum : cumulative 2001 = 49910531351 := by decide +kernel
theorem power_ten : entry 1024 = 49487367289 := by decide +kernel

theorem small_thresholds : ∀ m : Fin 11,
    (cumulative (2 ^ m.val) ≤ entry (2 ^ m.val) ↔ m.val ≤ 1 ∨ 7 ≤ m.val) ∧
    (cumulative (2 ^ m.val) = entry (2 ^ m.val) ↔ m.val = 1) := by
  decide +kernel

theorem small_majority : ∀ m : Fin 10,
    (cumulative (2 ^ (m.val+1)) < 2 * entry (2 ^ m.val) ↔ m.val = 0 ∨ 8 ≤ m.val) := by
  decide +kernel

theorem small_pointwise : ∀ m : Fin 7, ∀ n : Fin 64,
    2 ≤ m.val → 0 < n.val → n.val < 2 ^ m.val → entry n.val < entry (2 ^ m.val) := by
  decide +kernel

noncomputable def A (m : ℕ) := g (2^m)
noncomputable def S (m : ℕ) := ∑ n ∈ Finset.Ico 1 (2^m), g n
noncomputable def interval (m : ℕ) := ∑ n ∈ Finset.Ico (2^m+1) (2^(m+1)), g n

/-- The last field is the weaker integer consequence at p = 3 of the
second inequality (10.2) of the manuscript. -/
structure Inputs : Prop where
  census : ∀ n : ℕ, 1 ≤ n → n ≤ 2000 → g n = entry n
  final47 : ∑ n ∈ Finset.Ico 2001 2048, g n ≤ 32001853
  step : ∀ m : ℕ, 11 ≤ m → 2 * A (m-1) + interval m < A m

theorem by_census (h : Inputs) (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 2001) :
    ∑ j ∈ Finset.Ico 1 n, g j = cumulative n := by
  induction n, lo using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.sum_empty]
    decide +kernel
  | succ n hn ih =>
    have len : n < data.length := by rw [full_length]; omega
    rw [Finset.sum_Ico_succ_top hn, ih (by omega), h.census n hn (by omega)]
    unfold cumulative entry
    rw [List.sum_take_succ data n len, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem len]
    rfl

theorem A_small (h : Inputs) (m : ℕ) (hm : m ≤ 10) : A m = entry (2^m) := by
  apply h.census _ Nat.one_le_two_pow
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hm).trans (by decide)

theorem S_small (h : Inputs) (m : ℕ) (hm : m ≤ 10) : S m = cumulative (2^m) := by
  apply by_census h _ Nat.one_le_two_pow
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hm).trans (by decide)

theorem split_sum (m : ℕ) : S (m+1) = S m + A m + interval m := by
  have h1 : 1 ≤ 2^m := Nat.one_le_two_pow
  have h2 : 2^m + 1 ≤ 2^(m+1) := by rw [pow_succ]; omega
  unfold S A interval
  rw [← Finset.sum_Ico_consecutive g (show 1 ≤ 2^m+1 by omega) h2,
    Finset.sum_Ico_succ_top h1]

theorem propagate (h : Inputs) (m : ℕ) (hm : 11 ≤ m) : S m < 2 * A (m-1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    change ∑ j ∈ Finset.Ico 1 2048, g j < 2*A 10
    rw [← Finset.sum_Ico_consecutive g (show 1 ≤ 2001 by decide)
      (show 2001 ≤ 2048 by decide), by_census h 2001 (by decide) (by decide),
      full_sum, A_small h 10 le_rfl]
    change 49910531351 + ∑ j ∈ Finset.Ico 2001 2048, g j < 2*entry 1024
    rw [power_ten]
    have ht := h.final47
    omega
  | succ m hm ih =>
    rw [split_sum, Nat.add_sub_cancel]
    have hstep := h.step m hm
    omega

theorem thresholds (h : Inputs) (m : ℕ) :
    (S m ≤ A m ↔ m ≤ 1 ∨ 7 ≤ m) ∧ (S m = A m ↔ m = 1) := by
  by_cases hm : m ≤ 10
  · rw [S_small h m hm, A_small h m hm]
    exact small_thresholds ⟨m, by omega⟩
  have h1 := propagate h m (by omega)
  have h2 := h.step m (by omega)
  omega

theorem majority (h : Inputs) (m : ℕ) :
    S (m+1) < 2 * A m ↔ m = 0 ∨ 8 ≤ m := by
  by_cases hm : m < 10
  · rw [S_small h (m+1) (by omega), A_small h m (by omega)]
    exact small_majority ⟨m, hm⟩
  have h1 := propagate h (m+1) (by omega)
  rw [Nat.add_sub_cancel] at h1
  omega

theorem one_term (m n : ℕ) (hn : 0 < n) (hlt : n < 2^m) : g n ≤ S m :=
  Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (Finset.mem_Ico.mpr ⟨hn, hlt⟩)

theorem strict (h : Inputs) (n m : ℕ) (hn : 0 < n) (hm : 2 ≤ m) (hlt : n < 2^m) :
    g n < g (2^m) := by
  by_cases h6 : m ≤ 6
  · have hpow : 2^m ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) h6
    change g n < A m
    rw [h.census n hn (by omega), A_small h m (by omega)]
    exact small_pointwise ⟨m, by omega⟩ ⟨n, by omega⟩ hm hn hlt
  obtain ⟨hs, he⟩ := thresholds h m
  exact lt_of_le_of_lt (one_term m n hn hlt) (show S m < A m by omega)

theorem pointwise (h : Inputs) : type_of% @Erdos1160.erdos_1160 := by
  intro n m hn hnm
  rcases hnm.eq_or_lt with he | hlt
  · rw [he]
  by_cases hm : 2 ≤ m
  · exact (strict h n m hn hm hlt).le
  exact le_trans (one_term m n hn hlt) ((thresholds h m).1.mpr (by omega))

theorem eventual (h : Inputs) : type_of% @Erdos1160.erdos_1160.variants.sum := by
  exact eventually_atTop.mpr ⟨7, fun m hm => (thresholds h m).1.mpr (.inr hm)⟩

#print axioms full_sum
#print axioms thresholds
#print axioms majority
#print axioms strict
#print axioms pointwise
#print axioms eventual

end DyadicBridge
