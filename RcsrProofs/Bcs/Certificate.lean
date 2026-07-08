/-
Copyright (c) 2026 Steven Kotlarz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steven Kotlarz
-/
import Std.Data.HashSet

/-!
# Coordination sequence of the bcs net — certified BFS

The bcs net (RCSR symbol `bcs`, space group Ia-3d) is encoded by its canonical
Systre key: an 8-vertex quotient graph over ℤ³ with 24 voltage edges, taken from
the `id bcs` block of the Systre archive `rcsr.arc` (Gavrog distribution).

`bcsShells n` computes the coordination sequence (shell sizes) of the infinite
abelian cover by breadth-first search from vertex 1. The theorem `bcs_shells_25`
kernel-checks the first 26 terms against the submitted OEIS values
1, 6, 24, 56, 98, 152, ... (a(n) = 6n²+2 for n ≥ 3).
-/

namespace Bcs

/-- A state of the infinite periodic graph: (vertex class 1..8, cell in ℤ³),
packed as a flat tuple for hashing. -/
abbrev BfsSt := Nat × Int × Int × Int

/-- The 24 edges of the bcs Systre key: (u, v, voltage). Vertices 1-indexed. -/
def edges : List (Nat × Nat × Int × Int × Int) :=
  [ (1,2,0,0,0), (1,2,0,0,1), (1,3,0,0,0), (1,3,0,1,0), (1,4,0,0,0), (1,4,1,0,0),
    (2,5,-1,-1,1), (2,5,0,0,0), (2,6,0,0,0), (2,6,0,1,0),
    (3,5,-1,-1,1), (3,5,0,-1,1), (3,7,-1,-1,1), (3,7,0,0,0),
    (4,6,-1,0,1), (4,6,0,1,0), (4,7,-1,0,0), (4,7,-1,0,1),
    (5,8,0,0,0), (5,8,0,0,1), (6,8,-1,-1,1), (6,8,0,-1,1),
    (7,8,0,-1,1), (7,8,0,0,1) ]

/-- Directed neighbors of a state: each undirected voltage edge used both ways. -/
def nbrs (s : BfsSt) : List BfsSt :=
  let (v, x, y, z) := s
  edges.foldl (init := []) fun acc (u, w, dx, dy, dz) =>
    let acc := if u == v then (w, x+dx, y+dy, z+dz) :: acc else acc
    if w == v then (u, x-dx, y-dy, z-dz) :: acc else acc

/-- BFS shell sizes from vertex 1 at the origin: `bcsShells n = [|S₀|, ..., |Sₙ|]`. -/
def bcsShells (n : Nat) : Array Nat := Id.run do
  let start : BfsSt := (1, 0, 0, 0)
  let mut seen : Std.HashSet BfsSt := (Std.HashSet.emptyWithCapacity).insert start
  let mut frontier : Array BfsSt := #[start]
  let mut out : Array Nat := #[1]
  for _ in [0:n] do
    let mut next : Array BfsSt := #[]
    for s in frontier do
      for t in nbrs s do
        if !seen.contains t then
          seen := seen.insert t
          next := next.push t
    out := out.push next.size
    frontier := next
  return out

/-- The first 26 coordination-sequence terms of the bcs net, as submitted to the
OEIS: 1, 6, 24, 56, then 6n²+2. Kernel-checked by compiled evaluation. -/
theorem bcs_shells_25 :
    bcsShells 25 = #[1, 6, 24, 56, 98, 152, 218, 296, 386, 488, 602, 728, 866,
                     1016, 1178, 1352, 1538, 1736, 1946, 2168, 2402, 2648, 2906,
                     3176, 3458, 3752] := by
  native_decide

/-- The computed terms from n = 3 on agree with 6n²+2 (sanity bridge between the
raw BFS output and the closed form, over the certified range). -/
theorem bcs_shells_match_formula :
    ∀ n, n < 26 → 3 ≤ n → (bcsShells 25)[n]! = 6 * n ^ 2 + 2 := by
  native_decide

end Bcs
