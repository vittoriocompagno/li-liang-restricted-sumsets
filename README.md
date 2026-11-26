# On the Li--Liang Conjecture for Restricted Sumsets in $\mathbb{Z}_p$

Partial resolutions, Lean 4 formalization, and exhaustive computational verification for **Conjecture 4.1** of J. Li and X. Liang, *Inverse theorems and non-arithmetic critical pairs for restricted sumsets in $\mathbb{Z}_p$* (`arXiv:2609.10148v3`).

## Problem

For a prime $p$ and nonempty subsets $A, B \subset \mathbb{Z}_p$ with $|A| = k$, $|B| = l$, $l \ge 3$, $k \ge l + 3$, and $k + 2l \le p + 1$, a pair $(A, B)$ is **critical** if its restricted sumset
$$A \mathbin{\widehat{+}} B = \{a + b : a \in A,\, b \in B,\, a \neq b\}$$
attains the Alon--Nathanson--Ruzsa lower bound $|A \mathbin{\widehat{+}} B| = k + l - 2$.
Li and Liang conjectured that every critical pair in the range $k + 2l \le p + 1$ consists of arithmetic progressions with a common difference, with $B$ the first or last $l$ terms of $A$.

## Results

Full proofs are in [`paper/main.pdf`](paper/main.pdf) (source [`paper/main.tex`](paper/main.tex)):

1. **Theorem 2.1 (Base case $l = 3$, sharp range $k \le p - 4$):** Every critical pair with $|B| = 3$ and $6 \le |A| \le p - 4$ is arithmetic. This resolves the $l = 3$ case of the Li--Liang conjecture and is best possible by the Li--Liang counterexample family at $k = p - 3$. As an immediate corollary, every non-arithmetic critical pair with $l = 4$, $k \ge 7$, $k \le p - 4$ is uniformly redundant.
2. **Theorem 3.1 (No $2$-block counterexamples for any $l \ge 3$):** For all $l \ge 3$ and $k + 2l \le p + 1$, every non-arithmetic critical pair satisfies $3 \le \beta_{e_2 - e_1}(A) \le l$ for all distinct isolated points $e_1, e_2 \in E$.
3. **Theorem 4.1 (Top band and boundary uniqueness for $l = 4$):** For every prime $p \ge 17$, every $3$-AP-free subset $B \subset \mathbb{Z}_p$ of size $4$ satisfies $|2B - B| \ge 12$. This eliminates $|A + B| = p - 1$ for $l = 4$ across all primes and proves that the $p = 13$ example of Li and Liang is the unique $l = 4$ boundary pair ($A + B = \mathbb{Z}_p$, $p = k + 6$) across all primes.
4. **Lemma 5.1 & Theorem 5.2 (No-Wraparound Lemma and small $|E|$ elimination):** A uniformly redundant pair with $A$ non-AP cannot lie in common-difference arithmetic progressions of lengths $L_A, L_B$ with $L_A + L_B - 1 \le p$ and $L_B \le k$. Combined with inverse theorems of Hamidoune--Rødseth (2000), Hamidoune--Serra--Zémor (2006), and Grynkiewicz (2024), this eliminates:
   - $|E| = 2$ unconditionally for $l = 4$ across all primes (and for all $l \ge 5$ under uniform redundancy);
   - $|E| = 3$ for $p \ge 53$ and $k + l \le p - 6$ under uniform redundancy;
   - $|E| \le \min(0.01l - 1,\, k - l + 1)$ under uniform redundancy.

What remains open for $l = 4$: uniformly redundant pairs with $|E| = 3$ ($p \le 47$, or $k \in \{p - 9, p - 8, p - 7\}$) and $|E| = 4$ (where $|A + B| = k + 6$ exceeds the $3k - 4$ threshold $k + 5$).

## Lean 4 Formalization

[`lean/`](lean/) contains a standalone Lean 4 (`v4.36.0`) formalization with **zero external dependencies**, **zero `sorry`s**, and **zero nonstandard axioms** (pure kernel `decide`, no `native_decide`):

| File | Formalized results |
| --- | --- |
| [`Basic.lean`](lean/RestrictedSumsets/Basic.lean) | Primality, Bézout's identity, Euclid's lemma, modular cancellation |
| [`NoWraparound.lean`](lean/RestrictedSumsets/NoWraparound.lean) | **Lemma 5.1 (No-Wraparound Lemma)** for arbitrary $p, k, L_A, A, B$ |
| [`IntervalShift.lean`](lean/RestrictedSumsets/IntervalShift.lean) | Exact right/left cyclic interval-shift formulas (Theorems 2.1 & 3.1) and Step 3 gap inequality |
| [`Theorem3.lean`](lean/RestrictedSumsets/Theorem3.lean) | **Theorem 4.1 (`theorem3_all_primes`)**: $|2B - B| \ge 12$ for all primes $p \ge 17$ and all $3$-AP-free $4$-subsets $B \subset \mathbb{Z}_p$ |

The remaining human-readable proofs (Theorems 2.1, 3.1, and the inverse-theorem applications in Theorem 5.2) are in [`paper/main.pdf`](paper/main.pdf).

## Reproducing All Checks

```bash
# 1. Build and kernel-verify the Lean 4 proofs (prints axioms)
cd lean && lake build

# 2. Run the standalone exact algebraic + finite-case Python verifier
python3 scripts/verify_results.py

# 3. Compile and run the exhaustive C++ bitmask search (p = 17..31)
g++ -O3 -std=c++17 scripts/search_sumset.cpp -o search_sumset
./search_sumset

# 4. Recompile the LaTeX paper (with tectonic or pdflatex)
tectonic paper/main.tex
```

## Exhaustive Computational Verification

Using [`scripts/search_sumset.cpp`](scripts/search_sumset.cpp), Conjecture 4.1 was exhaustively verified with zero counterexamples for:
- $p = 17, 19$: all admissible $(k, l)$ across the full sumset band;
- $p = 23$: all $l \in \{3, 4, 5\}$ across the full band, and all $l \in \{3, \dots, 7\}$ at $|A + B| = p - 1$;
- $p = 29$ ($l \le 7$) and $p = 31$ ($l \le 6$): top band $|A + B| = p - 1$;
- $p = 23$ ($l \in \{4, 5, 6\}$, $p = k + 2l - 2$): boundary $A + B = \mathbb{Z}_{23}$ (zero pairs).

## License

MIT (see [`LICENSE`](LICENSE)).
