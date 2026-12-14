# Chapter 9 — AVL Trees

*Functional Algorithms, Verified!* · Part II · Search Trees · Page 101

## Lean 4

[AVL.lean](AVL.lean) · [AVLSet.lean](AVLSet.lean)

The proofs include 9.1–9.7 and Exercises 9.1–9.7. They cover the logarithmic bound, generalized balance, Fibonacci shapes, linear construction, height-based and balance-factor updates, and simulation of the four-constructor representation. The preservation results treat balance and height changes. The companion `AVLSet` verifies the Chapter 6 set laws for all three representations and all positive height gaps. `split_max` returns an option on empty input.

[Build and verification](../../VERIFICATION.md)

[Previous chapter](../08%20-%20Red-Black%20Trees/) · [All chapters](../README.md) · [Next chapter](../10%20-%20Beyond%20Insert%20and%20Delete%20-%20Union%2C%20Intersection%20and%20Difference/)
