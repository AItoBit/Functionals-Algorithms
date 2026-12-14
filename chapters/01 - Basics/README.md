# Chapter 1 — Basics

*Functional Algorithms, Verified!* · Page 7

## Lean 4

[Basics.lean](Basics.lean)

The examples cover algebraic types, coercions, multisets, function updates, structural induction and Euclid's computation induction. The reversal exercise proves the exact canonical count `(n + 1)(n + 2) / 2` and verifies the linear accumulator version.

**Cost convention.** On pp. 13–14 the raw rule charges one more step per recursive call than the printed recurrence. `append_cost_gap` compares the increments 5 and 4. Both are distinguished from the canonical increment 1. These are abstract step counts.

[Build and verification](../../VERIFICATION.md)

[All chapters](../README.md) · [Next chapter](../02%20-%20Sorting/)
