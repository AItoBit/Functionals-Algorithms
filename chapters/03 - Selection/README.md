# Chapter 3 — Selection

*Functional Algorithms, Verified!* · Part I · Sorting and Selection · Page 35

## Lean 4

[Selection.lean](Selection.lean) · [SelectionExercises.lean](SelectionExercises.lean) · [SelectionTime.lean](SelectionTime.lean)

The rank specification counts duplicates and uses zero-based indexing. The proofs cover uniqueness, the three-way recurrence, the pivot bounds, total median-of-medians selection, and Exercises 3.1–3.8. `SelectionTime` proves the size envelope with cutoff 20, the real-coefficient Akra–Bazzi Light theorem, and a linear bound uniform in the rank.

The lower median of an even list can have exactly half the elements above it. The argument uses a weak inequality in place of the strict inequality printed in (3.11). Indexing outside the specified range returns a default value.

**Exercises 3.6 and 3.8.** Cutoff 1 suffices for termination. Cutoff 0 makes the singleton case recurse on itself. The draft uses 20 to avoid recursive overhead on small inputs. `Tmom_select` uses Appendix B.2's unit charge per element for partitioning. For group width `w`, the leading fraction of the two recursive sizes is bounded by `(2 + w + floor(w/2)) / (2w)`. The first width yielding strict contraction by this argument is 5. Widths 3 and 4 give equality, which leaves this argument inconclusive.

[Build and verification](../../VERIFICATION.md)

[Previous chapter](../02%20-%20Sorting/) · [All chapters](../README.md) · [Next chapter](../04%20-%20Binary%20Trees/)
