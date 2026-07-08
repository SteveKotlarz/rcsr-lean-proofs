# rcsr-lean-proofs

Machine-checked coordination-sequence theorems for [RCSR](http://rcsr.net/)
periodic nets, by **Steven Kotlarz**.

Developed with AI assistance (a multi-agent AI system); every result is verified by
the Lean 4 kernel, and the author signs and stands behind all of it.

## Solved nets

| Net | OEIS | Theorem | Directory |
|---|---|---|---|
| **bcs** (Ia-3d, 6-coordinated) | [A397625](https://oeis.org/A397625) | a(n) = 6n² + 2 for n ≥ 3 | [`RcsrProofs/Bcs/`](RcsrProofs/Bcs/) |

## The bcs theorem

`Bcs.bcs_coordination_sequence` (in [`RcsrProofs/Bcs/Main.lean`](RcsrProofs/Bcs/Main.lean)):
the complete coordination sequence — a(0) = 1, a(1) = 6, a(2) = 24, and
`6n² + 2` for every `n ≥ 3`. The statement is purely graph-theoretic —
`sphere n` is defined by shortest walk length on the net, which is encoded by
its canonical Systre key (RCSR archive `rcsr.arc`, block `id bcs`: 8 quotient
vertices, 24 voltage edges over ℤ³). The key itself is embedded verbatim as a
string and parsed *inside the kernel* (`KeyParse.lean`), so even the
transcription from the published archive to the Lean edge list is
machine-checked.

**Axiom audit.** The theorem depends on exactly

```
[propext, Classical.choice, Quot.sound]
```

— the three standard axioms of classical mathematics as used throughout
mathlib, and nothing else. In particular it does **not** rely on
`native_decide` (compiled evaluation): every step, including all finite
counting and the parsing of the Systre key, is checked by the Lean kernel
itself. Reproduce the audit with `#print axioms Bcs.bcs_coordination_sequence`
and `#print axioms Bcs.parseKey_bcsKeyLine`.

**Trust boundary, stated plainly.** The kernel guarantees everything from the
embedded key string to the theorem: the string parses to the edge list
(`KeyParse.lean`), the edge list agrees with the inductive adjacency relation
the theorem is stated over (`Consistency.lean`, `adj_iff_mem_nbrs`), and the
theorem follows. What the kernel cannot guarantee is (a) that the embedded
string equals the published `rcsr.arc` line — a direct byte comparison
against the Gavrog repository, one glance — and (b) that the five-line,
walk-based definition of `sphere` says what the words "coordination sequence"
mean. Formal verification ends where the world begins; we have tried to make
that final gap as small and as visible as possible.

The proof route, file by file:

| File | Content |
|---|---|
| `Certificate.lean` | Independent cross-check: BFS on the Systre key inside Lean reproduces the first 26 published terms (`native_decide`; not used by the main theorem) |
| `Metric.lean` | Exact closed form of the graph distance: the maximum of six affine forms plus a +2 correction on two exceptional lattice lines. The formula appears to be new |
| `Lipschitz.lean`, `Descent.lean` | The two local conditions: the formula changes by exactly ±1 across every edge, and every non-base state has a neighbor one step closer |
| `Distance.lean` | Local conditions ⇒ the formula *is* the graph distance (`dist_is_least`) |
| `BallCount.lean` | Counting toolkit: product-filter factorization; the change of variables (s,u,v) = (x+y+z, x−y+z, −x+y+z) |
| `CountOdd.lean`, `CountEven.lean` | Exact level-set cardinalities of the eight vertex classes (parity-split quadratics) |
| `Assembly.lean`, `Headline.lean`, `SumIdentities.lean`, `Main.lean` | Shell partition, graph-distance bridge, and the final assembly to 6n² + 2 |
| `KeyParse.lean`, `Consistency.lean` | The transcription chain, inside the kernel: the verbatim published key string parses to the edge list, and the edge list coincides with the theorem's adjacency relation |
| `../GraphDistChar.lean` | The net-agnostic kernel, over any `SimpleGraph`: a function with descent + 1-Lipschitz local conditions equals the graph distance |

## Verify it yourself

```
elan toolchain install $(cat lean-toolchain | tr -d '\n')   # or just: elan default $(cat lean-toolchain)
lake exe cache get    # prebuilt mathlib (~5 GB download)
lake build            # the kernel checks everything (~8 minutes; Consistency.lean is the long pole)
```

## License

Apache 2.0 (see `LICENSE`).
