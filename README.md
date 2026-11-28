# A counterexample to Kimberling’s H-357

**The pattern holds through 1,050. It first fails at 1,051.** In 1983, Clark Kimberling asked whether a symmetry among multiples of the golden ratio always produces a sum of two Fibonacci numbers. He reported that a computer had checked the first 666 cases. [Original question, *The Fibonacci Quarterly* 21(3), p. 237](https://www.fq.math.ca/Scanned/21-3/advanced21-3.pdf#page=2).

## The mirror pairs

Sort the first $N$ positive multiples of the golden ratio $\varphi=(1+\sqrt{5})/2$ by their fractional parts. Keep each multiple’s original index. Pair the first index with the last, the second with the next-to-last, and so on. If $N$ is odd, the middle index pairs with itself. **Is every paired index sum a sum of two Fibonacci numbers?**

[![Animation of the sorted and folded rows. Index 402 initially pairs with 441. Adding the 1,051st multiple puts 1,051 opposite 402.](media/mirror-pair.gif)](https://raw.githubusercontent.com/Gh0stBlock/kimberling-h357/main/media/the-mirror-fold.mp4)

[Full film (43 seconds, 1080p MP4)](https://raw.githubusercontent.com/Gh0stBlock/kimberling-h357/main/media/the-mirror-fold.mp4) · [Download the 4K film (60 fps)](https://github.com/Gh0stBlock/kimberling-h357/releases/download/v1.0.0/kimberling-the-fold-4k60.mp4)

| Multiples | Mirror ranks | Paired indices | Sum |
| ---: | :--- | :--- | :--- |
| 1,050 | 471 and 580 | 402 and 441 | $843 = 233 + 610$ |
| 1,051 | 471 and 581 | 402 and 1,051 | $1453$ |

The new multiple lands at rank 581. Index 402 stays at rank 471 and becomes its mirror partner, since $471+581=1051+1$.

**Why 1,453 is impossible.** The nearby Fibonacci numbers are 377, 610, 987 and 1,597. Omitting 987 leaves both summands at most 610, since 1,597 already exceeds the target. Their sum would be at most 1,220. Using 987 leaves $1453-987=466$, strictly between 377 and 610. This rules out every pair, including repeated terms and zero.

## Verify the result

| Claim | Verification |
| :--- | :--- |
| The indices 402 and 1,051 have the stated ranks among the real fractional parts, and their sum refutes H-357. | [Lean proof of `Kimberling.h357_false`](Main.lean) |
| Every smaller prefix passes. Exactly four of the 526 unordered mirror pairs fail at 1,051, all with the same sum of 1,453. | [Independent exact Python checker](verify_h357.py) |

**Exact arithmetic.** With Python 3.8 or newer, run the checker from the repository root. It checks all 276,150 unordered pairs through $N=1050$ and compares two ways of sorting the fractional parts, one using integer square roots and one using residues of the convergent $2584/1597$.

```sh
python3 verify_h357.py
```

**Formal proof.** With [elan](https://github.com/leanprover/elan) installed, the project selects Lean 4.33.1 and the pinned Mathlib revision. Fetch the compiled dependencies for the five imported modules, then build the proof.

```sh
lake exe cache get Mathlib.Algebra.Order.Floor.Ring Mathlib.Data.Nat.Fib.Basic \
  Mathlib.NumberTheory.Real.Irrational Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum.Prime
lake build
```

The final theorem and the seven intermediate axiom checks report only `propext`, `Classical.choice` and `Quot.sound`.

## Historical record

The editors listed H-357 as outstanding in 1987. The journal’s index through 2024 still marks it unsolved. We found no earlier published counterexample. One later citation to the entire 1983 column remains unidentified, so historical priority is open. [1987 editorial note, p. 288](https://www.fq.math.ca/Scanned/25-3/advanced25-3.pdf#page=5) · [2024 index, PDF p. 17](https://www.fq.math.ca/FQindex/F-AdvProblems-62-4.pdf#page=17) · [Column citation record](https://api.openalex.org/works/W4402902085).
