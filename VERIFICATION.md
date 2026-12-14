# Verifying the Lean chapters

The source is the April 4, 2021 draft of *Functional Algorithms, Verified!* by Tobias Nipkow and coauthors. The Lean files follow the book's chapter numbering. Each chapter README links to its source files and describes the results and any corrections to the draft.

## Build

Use Lean 4.24.0 and the Mathlib revision pinned in `lakefile.toml` and `lake-manifest.json`. From the repository root, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean Examples.lean
```

The [chapter index](chapters/README.md) lists the available modules. For a single chapter, use its module name, for example `lake build Sorting`. Chapter 3 has separate modules for the main algorithm, exercises and time analysis.

## What the checks cover

The build checks definitions, termination and proofs. The audit imports the chapter modules and traverses the dependencies of all their theorem declarations using the same Lean traversal as `#print axioms`. It rejects new axioms and dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The displayed counts include compiler-generated lemmas. They do not measure how many textbook results are covered.

Running times refer to explicit step or comparison counts in the draft. Numerical examples are separate from proofs quantified over all inputs. For operations with preconditions, such as selecting an element or taking the minimum, read the hypotheses of the theorem together with the definition.


## Executable checks

`Examples.lean` checks array conversions and heap extraction against ordinary lists, four merge sorts against the library sort, and median-of-medians on every valid rank of inputs with duplicates. It checks all enqueue/dequeue sequences of up to 14 operations against lists. The dynamic programming examples reproduce Table 18.1, distinguish negative cycles by whether they can reach the sink, and confirm the optimal weighted search cost of 200 on the five-key example.

## Reading the draft alongside the code

| Chapter | Point to check |
| --- | --- |
| 1 | The raw call rule and the printed append recurrence differ by one step per cons. The code keeps both. |
| 3 | For even group counts the lower median can have exactly half the medians above it. The pivot proof uses the non-strict bound. |
| 7 | A 3-node stores two keys. The existence result for every size uses the key count, and a checked counterexample rules out two internal nodes. |
| 8 | The printed join fails on two black singletons. The corrected branch and the counterexample are both formalized. |
| 18 | Root selection minimizes the score, with ties broken in favor of the greatest key. The quadratic bound counts candidate roots. |
