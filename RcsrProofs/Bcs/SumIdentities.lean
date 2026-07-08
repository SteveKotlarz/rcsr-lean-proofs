/-
Copyright (c) 2026 Steven Kotlarz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steven Kotlarz
-/
import Mathlib.Tactic.Ring


/-!
# Arithmetic assembly identities for the bcs coordination sequence

The per-class level-set counts of the bcs distance functions sum to 6n²+2:
on even shells the count is class 1 + three copies of the 5/6/7 family; on odd
shells it is four copies of the 2/3/4/8 family. Both identities are stated with
explicit parity witnesses so no natural-number division appears anywhere.
-/

namespace Bcs

/-- Even shells, n = 2m: (6m²+2) + 3·(6m²) = 6(2m)² + 2. -/
theorem sum_even (m : ℕ) :
    (6 * m ^ 2 + 2) + 3 * (6 * m ^ 2) = 6 * (2 * m) ^ 2 + 2 := by ring

/-- Odd shells, n = 2m+1: 4 · (6m² + 6m + 2) = 6(2m+1)² + 2. -/
theorem sum_odd (m : ℕ) :
    4 * (6 * m ^ 2 + 6 * m + 2) = 6 * (2 * m + 1) ^ 2 + 2 := by ring

/-- Division-form bridges: the quasipolynomial (3n²+4)/2 at even n = 2m is 6m²+2. -/
theorem class1_form (m : ℕ) : (3 * (2 * m) ^ 2 + 4) / 2 = 6 * m ^ 2 + 2 := by
  have h : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
  omega

/-- (3n²)/2 at even n = 2m is 6m². -/
theorem class567_form (m : ℕ) : 3 * (2 * m) ^ 2 / 2 = 6 * m ^ 2 := by
  have h : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
  omega

/-- (3n²+1)/2 at odd n = 2m+1 is 6m²+6m+2. -/
theorem class2348_form (m : ℕ) :
    (3 * (2 * m + 1) ^ 2 + 1) / 2 = 6 * m ^ 2 + 6 * m + 2 := by
  have h : (2 * m + 1) ^ 2 = 4 * m ^ 2 + 4 * m + 1 := by ring
  omega

end Bcs
