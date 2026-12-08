# METRON arithmetic: learned laws, proved for every bit width

AIDON Research · Technical note 2 · https://aidontech.com/research-formal-proof

METRON, AIDON's exact co-processor, learned per-bit laws for addition, subtraction, comparison and multiplication from 32-bit examples. This repository contains those laws, frozen, and a Lean 4 proof. The proof shows that, composed as described below, the laws give exactly the result of Lean's own bit-vector operations at every width.

## Check it yourself

You need [elan](https://github.com/leanprover/elan), the Lean version manager. The version is pinned in `lean-toolchain`: Lean 4.35.0, core library only, no Mathlib, no imports.

```
./check.sh
```

The script does three things:
1. It checks the files against `SHA256SUMS`.
2. It asks Lean to check `Proof.lean`, which must be accepted with no `sorry` and only Lean's three standard axioms.
3. It asks Lean to check `Control.lean`, which must be rejected.

On our desktop PC (AMD Ryzen 9 5900XT), step 2 takes about 31 seconds. You can also run `lean Proof.lean` directly.

## What is proved

These are the six theorems at the end of `Proof.lean`, in namespace `P196`. On the right-hand side of each is an operation from Lean's core library, written by the Lean developers, not by us.

| theorem | statement | widths |
|---|---|---|
| `B1_soma` | `comp (L_soma x.getLsbD y.getLsbD) j = (x + y).getLsbD j` | every w, every bit j < w |
| `B2_subtracao` | `comp (L_subtracao x.getLsbD y.getLsbD) j = (x - y).getLsbD j` | every w, every bit j < w |
| `B3_cmp_bits` | `comp (L_cmp x.getLsbD y.getLsbD) j = (x - y).getLsbD j` | every w, every bit j < w |
| `B3_ult` | `cmp_32 x.getLsbD y.getLsbD (comp (L_cmp x.getLsbD y.getLsbD)) (w - 32) = x.ult y` | w ≥ 32 |
| `B3_slt` | `cmp_33 x.getLsbD y.getLsbD (comp (L_cmp x.getLsbD y.getLsbD)) (w - 32) = x.slt y` | w ≥ 32 |
| `B4_mult` | `accs (Lmult x.getLsbD y.getLsbD) w t = (x * y).getLsbD t` | every w, every bit t < w |

Multiplication is `x * y` on `BitVec w`, that is, modulo 2^w. Comparison, unsigned and signed, is proved from 32 bits up.

## What was learned, what we declared, what is proved

- **Learned.** These are the cell laws: 32 for addition, 32 for subtraction, 34 for comparison and 1,024 for multiplication (32 stages × 32 bits). Each law gives one output bit from a few bits of the inputs and of the output bits already computed below it.
  - METRON learned them from 32-bit examples, and they were frozen before the proof was written.
  - In `Proof.lean` they are the XOR/AND formulas named `soma_j`, `subtracao_j`, `cmp_j` and `m_i_j`.
- **Declared by us.** This is how the laws are put together:
  - bit j is computed after the bits below it (`comp`);
  - multiplication adds one partial product per stage, w stages for width w (`accs`), and below bit i stage i copies the accumulator;
  - outside what was learned (above bit 31, and outside the 32 × 32 block of multiplication), laws learned for bit 31 are reused, shifted (the `n + 32` cases, `Lstage` and `refd`).

  Going beyond 32 bits is part of this declared structure. It was not learned.
- **Proved, and checked by the Lean kernel.** The frozen laws, composed this way, equal Lean's operations at every width, and comparison does so from 32 bits up. Lean also decides the 1,158 cell identities behind the proof.

## The control

`Control.lean` is the addition part of the proof with one change in one learned law: in `soma_31`, the first term `x (30 + o)` is replaced by `s (30 + o)`. Lean rejects it. A checker that accepted everything would accept this file too.

## Notes

- `Proof.lean` and `Control.lean` are byte-identical to the files of the run on 14 November 2026, where they were named `Prova196.lean` and `Controlo196.lean`. The MD5 of `Proof.lean` is `da8458eb5c31f69b03c869f6512122d9`.
- We did not edit the files for publication, so the comments are in Portuguese, and `§` numbers refer to our internal lab notebook.
- Lean prints some deprecation warnings, such as `if_pos`. They are warnings, not errors.
- This repository shows the laws and the proof. It does not show how METRON finds laws.

© 2026 AIDON Technologies, Inc. All rights reserved. Published so that anyone can check it. Contact: contact@aidontech.com
