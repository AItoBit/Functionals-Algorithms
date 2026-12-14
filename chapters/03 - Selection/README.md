# Chapter 3 — Selection

*Functional Algorithms, Verified!* · Part I · Sorting and Selection · Page 35

## Lean 4

[Selection.lean](Selection.lean) · [SelectionExercises.lean](SelectionExercises.lean) · [SelectionTime.lean](SelectionTime.lean)

The rank specification counts duplicates and uses zero-based indexing. The proofs cover uniqueness, the three-way recurrence, the pivot bounds, total median-of-medians selection, and Exercises 3.1–3.8. `SelectionTime` proves the size envelope with cutoff 20, the real-coefficient Akra–Bazzi Light theorem, and a linear bound uniform in the rank.

The lower median of an even list can have exactly half the elements above it. The argument uses a weak inequality in place of the strict inequality printed in (3.11). Indexing outside the specified range returns a default value.

[Build and verification](../../VERIFICATION.md)

[Previous chapter](../02%20-%20Sorting/) · [All chapters](../README.md) · [Next chapter](../04%20-%20Binary%20Trees/)
