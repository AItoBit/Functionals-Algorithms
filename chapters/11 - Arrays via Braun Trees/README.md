# Chapter 11 — Arrays via Braun Trees

*Functional Algorithms, Verified!* · Part II · Search Trees · Page 121

## Lean 4

[BraunCosts.lean](BraunCosts.lean) · [BraunTrees.lean](BraunTrees.lean)

Array indices start at zero and Braun paths start at one. Both ordinary and flexible arrays are verified, including the two linear conversion algorithms and Exercises 11.1–11.7. Lookup uses `Option` on missing keys. The extra cost proofs give two-sided bounds on repeated extensions and logarithmic bounds on all four flexible-array operations.

[Build and verification](../../VERIFICATION.md)

[Previous chapter](../10%20-%20Beyond%20Insert%20and%20Delete%20-%20Union%2C%20Intersection%20and%20Difference/) · [All chapters](../README.md) · [Next chapter](../12%20-%20Tries/)
