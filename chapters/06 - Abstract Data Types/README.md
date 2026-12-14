# Chapter 6 — Abstract Data Types

*Functional Algorithms, Verified!* · Part II · Search Trees · Page 75

## Lean 4

[AbstractDataTypes.lean](AbstractDataTypes.lean) · [SetClients.lean](SetClients.lean)

The interfaces and their model laws are separate structures. `Simulates.comp` proves that invariant-preserving operations compose. Exercises 6.1 and 6.2 connect the set and characteristic-function views and identify abstract lookup as evaluation. For Exercise 6.3, `TreeMap.implements_map` verifies every law in Figure 6.2 directly on key-value trees, using a right-spine join for deletion. `SetClients` proves that any two conforming implementations answer membership queries identically after the same finite history.

[Build and verification](../../VERIFICATION.md)

[Previous chapter](../05%20-%20Binary%20Search%20Trees/) · [All chapters](../README.md) · [Next chapter](../07%20-%202-3%20Trees/)
