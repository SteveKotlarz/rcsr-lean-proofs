/-
Copyright (c) 2026 Steven Kotlarz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steven Kotlarz
-/
import RcsrProofs.Bcs.Headline
import RcsrProofs.Bcs.CountOdd
import RcsrProofs.Bcs.CountEven
import RcsrProofs.Bcs.SumIdentities
import Mathlib.Algebra.BigOperators.Fin

/-!
# The bcs coordination sequence: main theorem

Assembles the per-class level-set counts into the coordination-sequence
formula: odd shells via `bcs_coordination_odd`, even shells via
`bcs_coordination_even`, unified in `bcs_coordination_sequence`.

The statement is purely graph-theoretic: `sphere n` is the set of states of
the bcs net whose graph distance from the base vertex (least walk length) is
exactly `n`.
-/

namespace Bcs

open Finset

/-- `D` on class index 0 is `D1` (and so on): definitional dispatch. -/
theorem D_zero (x y z : Int) : D (0, x, y, z) = D1 x y z := rfl
theorem D_one (x y z : Int) : D (1, x, y, z) = D2 x y z := rfl
theorem D_two (x y z : Int) : D (2, x, y, z) = D3 x y z := rfl
theorem D_three (x y z : Int) : D (3, x, y, z) = D4 x y z := rfl
theorem D_four (x y z : Int) : D (4, x, y, z) = D5 x y z := rfl
theorem D_five (x y z : Int) : D (5, x, y, z) = D6 x y z := rfl
theorem D_six (x y z : Int) : D (6, x, y, z) = D7 x y z := rfl
theorem D_seven (x y z : Int) : D (7, x, y, z) = D8 x y z := rfl

/-- The even-parity classes (1, 5, 6, 7 in mathematical numbering; indices
0, 4, 5, 6) contribute nothing to odd shells. -/
theorem classCard_idx0_odd (n : ℕ) (hn : n % 2 = 1) : classCard 0 n = 0 := by
  unfold classCard
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨x, y, z⟩ - heq
  rw [D_zero] at heq
  have hpar : D1 x y z % 2 = 0 := by unfold D1; split <;> omega
  rw [heq] at hpar
  omega

theorem classCard_idx4_odd (n : ℕ) (hn : n % 2 = 1) : classCard 4 n = 0 := by
  unfold classCard
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨x, y, z⟩ - heq
  rw [D_four] at heq
  have hpar : D5 x y z % 2 = 0 := by unfold D5; omega
  rw [heq] at hpar
  omega

theorem classCard_idx5_odd (n : ℕ) (hn : n % 2 = 1) : classCard 5 n = 0 := by
  unfold classCard
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨x, y, z⟩ - heq
  rw [D_five] at heq
  have hpar : D6 x y z % 2 = 0 := by unfold D6; omega
  rw [heq] at hpar
  omega

theorem classCard_idx6_odd (n : ℕ) (hn : n % 2 = 1) : classCard 6 n = 0 := by
  unfold classCard
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨x, y, z⟩ - heq
  rw [D_six] at heq
  have hpar : D7 x y z % 2 = 0 := by unfold D7; omega
  rw [heq] at hpar
  omega

/-- `classCard` at an odd-class index is the corresponding `levelCard`. -/
theorem classCard_idx1 (n : ℕ) : classCard 1 n = CountOdd.levelCard D2 n := rfl
theorem classCard_idx2 (n : ℕ) : classCard 2 n = CountOdd.levelCard D3 n := rfl
theorem classCard_idx3 (n : ℕ) : classCard 3 n = CountOdd.levelCard D4 n := rfl
theorem classCard_idx7 (n : ℕ) : classCard 7 n = CountOdd.levelCard D8 n := rfl

/-- **The bcs coordination sequence, odd shells.** For every odd `n = 2k+1`
with `k ≥ 1` (that is, odd `n ≥ 3`), the number of states of the bcs net at
graph distance exactly `n` from the base vertex is `6n² + 2`. -/
theorem bcs_coordination_odd (k : ℕ) (hk : 1 ≤ k) :
    (sphere (2 * k + 1)).ncard = 6 * (2 * k + 1) ^ 2 + 2 := by
  rw [sphere_ncard_eq_sum, Fin.sum_univ_eight]
  have h1 := classCard_idx0_odd (2 * k + 1) (by omega)
  have h5 := classCard_idx4_odd (2 * k + 1) (by omega)
  have h6 := classCard_idx5_odd (2 * k + 1) (by omega)
  have h7 := classCard_idx6_odd (2 * k + 1) (by omega)
  rw [h1, h5, h6, h7, classCard_idx1, classCard_idx2, classCard_idx3, classCard_idx7,
    CountOdd.levelCard_D2_closed, CountOdd.levelCard_D3_closed,
    CountOdd.levelCard_D4_closed, CountOdd.levelCard_D8_closed k hk]
  have := sum_odd k
  omega

/-- The odd-parity classes (indices 1, 2, 3, 7) contribute nothing to even
shells: their distance functions take odd values only. -/
theorem classCard_idx1_even (n : ℕ) (hn : n % 2 = 0) : classCard 1 n = 0 :=
  CountOdd.levelCard_D2_even n hn

theorem classCard_idx2_even (n : ℕ) (hn : n % 2 = 0) : classCard 2 n = 0 :=
  CountOdd.levelCard_D3_even n hn

theorem classCard_idx3_even (n : ℕ) (hn : n % 2 = 0) : classCard 3 n = 0 :=
  CountOdd.levelCard_D4_even n hn

theorem classCard_idx7_even (n : ℕ) (hn : n % 2 = 0) : classCard 7 n = 0 :=
  CountOdd.levelCard_D8_even n hn

/-- `classCard` at an even-class index is the corresponding `levelCard`. -/
theorem classCard_idx0 (n : ℕ) : classCard 0 n = CountEven.levelCard D1 n := rfl
theorem classCard_idx4 (n : ℕ) : classCard 4 n = CountEven.levelCard D5 n := rfl
theorem classCard_idx5 (n : ℕ) : classCard 5 n = CountEven.levelCard D6 n := rfl
theorem classCard_idx6 (n : ℕ) : classCard 6 n = CountEven.levelCard D7 n := rfl

/-- **The bcs coordination sequence, even shells** (stated with the `D1`
level count as an explicit hypothesis; discharged by `levelCard_D1_closed` in
`bcs_coordination_even` below). -/
theorem bcs_coordination_even_of_D1 (k : ℕ) (hk : 2 ≤ k)
    (hD1 : CountEven.levelCard D1 (2 * k) = 6 * k ^ 2 + 2) :
    (sphere (2 * k)).ncard = 6 * (2 * k) ^ 2 + 2 := by
  rw [sphere_ncard_eq_sum, Fin.sum_univ_eight]
  rw [classCard_idx1_even (2 * k) (by omega), classCard_idx2_even (2 * k) (by omega),
    classCard_idx3_even (2 * k) (by omega), classCard_idx7_even (2 * k) (by omega),
    classCard_idx0, classCard_idx4, classCard_idx5, classCard_idx6, hD1,
    CountEven.levelCard_D5_closed k (by omega), CountEven.levelCard_D6_closed k (by omega),
    CountEven.levelCard_D7_closed k (by omega)]
  have := sum_even k
  omega

/-- **The bcs coordination sequence, even shells.** For every even `n = 2k`
with `k ≥ 2` (that is, even `n ≥ 4`), the number of states at graph distance
exactly `n` from the base vertex is `6n² + 2`. -/
theorem bcs_coordination_even (k : ℕ) (hk : 2 ≤ k) :
    (sphere (2 * k)).ncard = 6 * (2 * k) ^ 2 + 2 := by
  rw [sphere_ncard_eq_sum, Fin.sum_univ_eight]
  rw [classCard_idx1_even (2 * k) (by omega), classCard_idx2_even (2 * k) (by omega),
    classCard_idx3_even (2 * k) (by omega), classCard_idx7_even (2 * k) (by omega),
    classCard_idx0, classCard_idx4, classCard_idx5, classCard_idx6,
    CountEven.levelCard_D1_closed k hk,
    CountEven.levelCard_D5_closed k (by omega), CountEven.levelCard_D6_closed k (by omega),
    CountEven.levelCard_D7_closed k (by omega)]
  have := sum_even k
  omega

/-- **The bcs coordination sequence.** For every `n ≥ 3`, the number of
states of the bcs net at graph distance exactly `n` from the base vertex
is `6n² + 2`. Together with the kernel-checked initial terms (1, 6, 24, 56)
in `Certificate.lean`, this determines the full coordination sequence. -/
theorem bcs_coordination (n : ℕ) (hn : 3 ≤ n) :
    (sphere n).ncard = 6 * n ^ 2 + 2 := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    have hk2 : 2 ≤ k := by omega
    simpa [two_mul] using bcs_coordination_even k hk2
  · subst hk
    have hk1 : 1 ≤ k := by omega
    exact bcs_coordination_odd k hk1

/-- Shell 0 is the base state alone. -/
theorem bcs_coordination_0 : (sphere 0).ncard = 1 := by
  rw [sphere_ncard_eq_sum]; decide +kernel

/-- Shell 1: the six nearest neighbors. -/
theorem bcs_coordination_1 : (sphere 1).ncard = 6 := by
  rw [sphere_ncard_eq_sum]; decide +kernel

/-- Shell 2 is the one genuinely exceptional value: 24, not 6·2²+2 = 26. -/
theorem bcs_coordination_2 : (sphere 2).ncard = 24 := by
  rw [sphere_ncard_eq_sum]; decide +kernel

/-- **The complete coordination sequence of the bcs net**, every shell:
1, 6, 24, then 6n² + 2 from n = 3 on. -/
theorem bcs_coordination_sequence (n : ℕ) :
    (sphere n).ncard =
      if n = 0 then 1 else if n = 1 then 6 else if n = 2 then 24
      else 6 * n ^ 2 + 2 := by
  split_ifs with h0 h1 h2
  · subst h0; exact bcs_coordination_0
  · subst h1; exact bcs_coordination_1
  · subst h2; exact bcs_coordination_2
  · exact bcs_coordination n (by omega)

end Bcs
