[Published manuscript and proof archive](https://doi.org/10.5281/zenodo.25746794)

# Tight time-space tradeoffs for noiseless sparse parity and adaptive statistical query complexity

Qian Peng (corresponding author, qianpeng@student.unimelb.edu.au) and Peiwei Wu  
December 27, 2026

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [Citation metadata](CITATION.cff)

## Results

**One pass.** A learner sees independent uniform binary examples with exact parity labels. Time counts examples. Space counts bits of state between examples, including the final answer. With $N=\binom nk$ and $\ell=\log_2 N$, Theorem 1 gives

$$
\log_2 T_*(M)=\Theta\!\left(\log_2\ell+\min\{\ell,k\log_2(n\ell/M)\}\right)
$$

uniformly for sufficiently large $n$, $1\le k\le\lfloor n/2\rfloor$ and $\lceil\ell\rceil\le M\le 2^{-28}n\ell$. The bounds match on the logarithmic scale. The lower bound uses a uniform support and the deterministic upper bound works for each support. At $k=\Theta(\log n)$, polynomial sample budgets require and permit $\Theta(n\log^2 n)$ bits. For $1\le k\le C\log n$, the covering construction gives $n^{o(k)}$ samples at $M=\lfloor nk/\log_2 n\rfloor$, ruling out a universal $n^{\Omega(k)}$ lower bound there.

**Adaptive statistical queries.** For a known orthonormal family of $N\ge2$ binary signs on a known finite law, the oracle returns expectations of bounded queries with adversarial additive error at most $\tau$. Set $A=\tau^{-2}$. For $0<\tau<1/2$, Theorem 4 and the end of Section 7 give the optimal worst-case number of queries up to absolute factors,

$$
\Theta\!\left(1+N/A+\log_2\!\left(1+\frac{\log_2\min(A,N)}{1+\max(0,\log_2(A/N))}\right)\right).
$$

At $A=N$ the complexity is $\Theta(\log\log N)$ as $N$ grows. Zero tolerance allows a single query. At tolerance at least $1/2$, two targets can give identical answers indefinitely.

The unnumbered refinements in Section 2 give $T\le C\min\{\ell+N/M,\ell(Cn\ell/M)^k\}$ under the hypotheses of Proposition 5. For fixed $k\ge2$ and linear memory, coordinate filtering gives $O((\log n)^k)$ samples. At weight one, overlapping batches give the upper half of $\Theta(\log n+n/M)$, in agreement with the single-pass case of the [separate multipass paper](https://doi.org/10.5281/zenodo.25690751).

Section 1.3 compares the results with previous bounds. Section 5 includes the deduction from the Brown–Bun–Smith one-bit theorem and hypercontractivity. Appendix A gives an alternative proof of the known fixed-degree polynomial bound.

## Reproduction

From this directory run

```sh
tectonic main.tex
python3 -I -B verify.py
```

The source contains the bibliography. Tectonic may need its standard package bundle on the first build. The checker needs Python 3.8 or later, uses only the standard library, and runs offline with assertions enabled. Success ends with `PASS, finite checks only` and exit code zero.

| Part of the argument | What the program checks |
| --- | --- |
| Counting and covers | A count-based enumeration of all $2^{24}$ two-step width-two tables for $n=2,k=1$ gives optimum $7/8$. There are 110 small covering parameter triples including the assignment to unions of coordinate groups, plus separate tests of two overlapping windows and small coordinate filters and additional checks of collision and buffer bounds. |
| Interval tests and deletion | Seven small programs check first failures and posterior updates. Two more test positive surviving mass after deletion, including a merge across two steps. The tests compare merged moments, saved records, projection errors and deletion charges against finite bounds. |
| One-row and scale estimates | All nonempty row cells for $n=2,3$ at four moment orders, rational potential identities, and selected large-parameter inequalities including the upper memory endpoint. |
| Statistical queries | Signed sums, clipping, ties toward zero on both sides, common-answer attrition, 195,840 Walsh query and candidate-set comparisons, a binomial calculation with nonzero clipping loss on 1,024 coordinate signs, and examples at the tolerance boundaries. |
| Fixed-degree polynomials | Truth tables, weights and derivatives for 35,276 polynomials, along with selected slice and tuple identities. |

The script uses integer and rational arithmetic for the probability checks. It uses floating-point logarithms to select small cover lengths and then checks the resulting inequalities with integers. The proofs of the uniform bounds, limiting estimates and existence of good signings are analytic. The script does not optimize arbitrary adaptive query trees or certify general branching programs.

## Lean 4 formalization

The proof archive `sparse-parity-lean4-v102.tar.gz` covers the seven numbered results and the bounds for fixed positive degree in Appendix A. The formal proof of the bias estimate uses slices. The unnumbered improvements in Sections 2 and 6, the constant-factor weight-one estimate, the multipass extension and the Python checks are separate. See the statement map and printed signatures inside the archive.

The DOI above identifies the published text. This copy clarifies the weight-one case, sharpens the sample bounds and includes further finite checks. Its fingerprints are in `manuscript.sha256` inside the archive. The proofs and exported proof stream are unchanged. The included proof-checking logs refer to that original export.
