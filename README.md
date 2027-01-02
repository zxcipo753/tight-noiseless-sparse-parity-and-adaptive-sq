# Tight time-space tradeoffs for noiseless sparse parity and adaptive statistical query complexity

**Qian Peng, Peiwei Wu**

Sole corresponding author and repository contact — Qian Peng <qianpeng@student.unimelb.edu.au>

[Preprint and companion, v1.0.2](https://doi.org/10.5281/zenodo.25746794) · [All versions](https://doi.org/10.5281/zenodo.25679757) · [Challenge](SparseParityChallenge.lean) · [Solution](SparseParitySolution.lean) · [Comparison](comparator.json) · [Metadata](formalization.yaml)

How many fresh examples does it take to identify a noiseless parity in one pass with probability at least $2/3$?
For $k=\Theta(\log n)$, the optimal sample count at $\Theta(nk)$ bits is
$n^{\Theta(\log\log n)}$. A polynomial sample budget requires and permits memory of order
$n\log^2 n$. More generally, the bounds below determine the **logarithm** of the optimum
up to absolute factors over a specified memory range.

For a known orthonormal family of $N\ge2$ signs on a known finite probability space,
the adaptive statistical query bounds match up to absolute factors for $0<\tau<1/2$.
At $\tau=1/\sqrt N$ the cost is $\Theta(\log\log N)$ as $N$ grows.
Appendix A treats bias, lower bounds and buffering for fixed-degree multilinear polynomials over $\mathbb F_2$.

The proof library covers the seven numbered results and the fixed-positive-degree conclusions of Appendix A.
The 15 theorems below are the comparison targets, in order, all in `SparseParity`.
Display numbers follow the printed paper. TeX labels `eq:2` through `eq:15` print one higher.
The [scope notes](#proof-choices-and-limits) distinguish the printed conclusions from the intermediate estimates used in Lean.

## One-pass identification

Write $N=\binom nk$ and $\ell=\log_2 N$. Each example consists of an independent uniform binary vector
and its exact parity on the hidden $k$-subset. The parity sign is the product of the selected coordinate signs.
[`parity_odd`](SparseParity/Parameters.lean) identifies the label with odd intersection size.

[`Program`](SparseParity/Program.lean) has a start state, time-dependent transitions, state-only maps at block ends
and a decoder of the final state. Time $T=ar$ counts examples in $a$ blocks of $r$ rows.
At most $2^M$ states are available at every layer, including the output layer. The clock, transition tables
and computation on the current row are free. One block with identity relabeling represents an ordinary length-$T$
program, padding smaller layers with unused states. [`compile_program`](SparseParity/Flatten.lean) verifies
the conversion from blocks to chronological transitions. There is no separate reverse-compiler theorem.

[`feasible`](SparseParity/Optimum.lean) fixes the shape and state type and selects a program independently of the input
by a finite probability law. Success must be at least $2/3$ under a uniform support (`each = false`)
or for each support (`each = true`). The library's [`random_program`](SparseParity/Randomness.lean)
reduces an arbitrary probability space of coins with measurable selection fibers to that finite law.
The minimum `optimum`, written $T_\ast$, defaults to zero if no length works.
A zero-length program can only guess. For a uniform support it succeeds with probability $1/N$.
The finite alphabets and the possibly infinite probability spaces for coins live in Lean's `Type`.
All logarithms written $\ln$ are natural. Integer dimensions, memory budgets and lengths are natural numbers.

### Theorem 1 and Corollaries 2–3

1. [`one_pass_tradeoff`](SparseParity/Tradeoff.lean#L115) takes
   $n\ge 2^{2048}$, $1\le k\le\lfloor n/2\rfloor$ and $\lceil\ell\rceil\le M\le n\ell/2^{28}$.
   For either criterion the minimum is attained, is no larger than any feasible length,
   is at least eight and satisfies

   $$
   S=\ln\ell+\min\{\ln N,\ k\ln(n\ell/M)\},\qquad S/2050\le\ln T_\ast\le10S.
   $$

   This makes the paper's “sufficiently large” explicit. Changing the outer logarithms
   to base two rescales both sides equally. The deterministic upper witness is a separate target in item 9.

2. [`log_sparsity`](SparseParity/Logarithmic.lean#L10) gives both scales in Corollary 2.
   Put $x=\ln n$ and $y=\ln T_\ast$. Fix $a,c,D>0$ and real $C$.
   Eventually, uniformly for $1\le k\le\lfloor n/2\rfloor$, $ax\le k\le Cx$ and $cnk\le M\le Dnk$,
   we have $k\ln x/4096\le y\le60k\ln x$ and $ax\ln x/4096\le y\le60Cx\ln x$.
   A separate feasible pair uses at most $64Cnx^2$ bits and $24Cx^2$ samples.
   The last pair uses its own memory budget and need not fit the original $M$.
   In items 2–3 the bounds are conditional. A reversed band, such as $C<a$ or $D<c$ where applicable,
   can be empty. Taking $C>a$ and $D>c$ gives nonempty bands for all sufficiently large $n$.
3. [`log_memory`](SparseParity/Deterministic.lean#L52) drops the proportional-memory assumption.
   For fixed $a,A>0$ and real $C$, some $c>0$ eventually works for **all** feasible $M,T$
   in that sparsity band with $T\le n^A$, giving $M\ge cn(\ln n)^2$.
4. [`polynomial_memory`](SparseParity/Threshold.lean#L67) gives $M\ge cn\ell$ for some $c>0$
   depending on $a,A>0$, eventually for $1\le k\le\lfloor n/2\rfloor$, $k\ge a\ln n$ and
   every feasible pair with $T\le n^A$. This includes $k/\ln n\to\infty$.
5. [`full_buffer`](SparseParity/Threshold.lean#L9) gives a feasible pair with $M\le16n\ell$ and $T\le6\ell$
   for $\ln n\ge1024$ and $1\le k\le\lfloor n/2\rfloor$. Items 2–5 hold for both success criteria.
6. [`small_sparsities`](SparseParity/SmallSparsity.lean#L18) fixes $C,\varepsilon>0$ and $0<\delta<1$.
   One eventual threshold covers both criteria and every $1\le k\le C\log_2 n$.
   At $M=\lfloor nk/\log_2 n\rfloor$, $\ln T_\ast$ is within $\varepsilon k\ln n$ of zero.
   At $M=\lfloor n^{1-\delta}\rfloor$, it is within the same error of $\delta k\ln n$.
   These give $n^{o(k)}$ and $n^{(\delta+o(1))k}$ respectively. The conclusion states just the two errors.
   The proof derives $k\le n/2$ and uses [`sparse_window`](SparseParity/Asymptotics.lean#L63),
   whose proof establishes feasibility and $T_\ast\ge8$ for the budgets in question.

## Adaptive queries — Theorem 4 and Section 7

Here $N$ counts targets. A known nonnegative law $\mu$ of total mass one on a finite space may have zero masses.
The $N\ge2$ known functions take values in $\{-1,1\}$ everywhere, with pairwise inner product zero under $\mu$.
A [query](SparseParity/Oracle.lean) is bounded by one in absolute value on both label sections.
It can receive any real reply within $\tau$ of its target expectation, including both endpoints.
A tree branches on every real reply. Random choices use a probability space of coins.
The coins select a tree before play. For every target and every reply rule legal at every history,
the event of returning that target must be measurable and have probability at least $2/3$.
The rule sees the transcript and current query. The guarantee is separate for each rule.
Depth is a worst-case budget. Shorter paths can be padded.

7. [`minimum_queries`](SparseParity/Randomness.lean#L161) treats $0<\tau<1/2$,
   covering the printed theorem through $1/4$ and its extension in §7. Put $A=\tau^{-2}$ and

   $$
   S_Q=1+N/A+\log_2\!\left(1+\frac{\log_2\min(A,N)}
   {1+\max(0,\log_2(A/N))}\right).
   $$

   The least feasible depth $Q_\ast$ is attained and satisfies
   $S_Q/8\le Q_\ast\le B\le 2^{43} S_Q$, where $B$ is `queryBudget A N`.
   A deterministic tree at that explicit upper budget identifies every target with certainty.
   The theorem allows the optimal randomized depth to be smaller.
   In [`queryBudget`](SparseParity/Complexity.lean#L57), set $z=\max(40\ln 2,\ln A-\ln N)$.
   Then $B=\max(0,\lfloor\ln(\ln A/z)/\ln(11/10)\rfloor)+1+\lceil 2^{43}N/A\rceil$.
   At $A=N$ this scale is $S_Q=2+\log_2(1+\log_2 N)$.
   The doubly logarithmic order follows by substitution for $N>4$, without a separate asymptotic target.
8. [`query_endpoints`](SparseParity/Randomness.lean#L211) uses the same family assumptions.
   At zero tolerance the minimum is one and a deterministic one-query tree always succeeds.
   At $\tau\ge1/2$ every finite depth is infeasible. This last claim negates `possibleQueries` at each depth,
   avoiding the zero fallback built into `queryMinimum`. It includes $N=2,3,4$ at $\tau=1/\sqrt N$.

## Covering, deletion and a single row

9. **Proposition 5** · [`deterministic_cover`](SparseParity/Deterministic.lean#L10).
   Return to $N=\binom nk$. For $1\le k\le n$, $\ell\ge4$ and $\ell\le M\le n\ell$,
   a single deterministic program of width at most $2^M$ succeeds with probability at least $2/3$
   on every support. Its length is at most $256\ell^2\min\{N,(256n\ell/M)^k\}$.
   [`cover_scale`](SparseParity/UniformCover.lean) also bounds the minimum in the proof library.

10. **Lemma 6** · [`interval_lemma`](SparseParity/StatementsExact.lean#L39).
    Take finite states, concepts and rows, a row inhabitant for initial padding, a transition at each time,
    an initial history and a decoder. Write $w$ for state count and $N$ for concept count.
    The reference law $q$ is nonnegative with total mass one. Under concept $s$, fresh rows have
    mass $q(x)D_s(x)$ with $D_s\ge0$ of $q$-mean one. Fix a natural $m$, $p=m+1$, $H\ge1$, $G\ge0$,
    a nonempty finite family of deletion actions and a set $I$ of ordered $p$-tuples.
    For every nonnegative vector $b$, the $p$-th power of the smallest residual sum after one deletion
    is at most the sum over $I$ of the corresponding products of $b$. Each tuple's product of densities
    has $q$-mean at most $G$.

    An [interval test](SparseParity/Restart.lean#L18) restarts from the specified state at time $a$.
    It lists a concept if its mass of reaching the specified endpoint at $t$ while passing all
    tests internal to $[a,t)$ strictly exceeds $H$ times the fresh reference transition probability.
    The earlier tests have right endpoints strictly below $t$. For each $1\le t\le T$,
    the [record](SparseParity/Observation.lean) contains the states at $0\le i,j<t$,
    row $j+1$ and the current state. For every such pair and every deterministic selector on the record,
    [`eraseBudget`](SparseParity/Coupling.lean) bounds by $B(t)$ the sum over concepts of the probability
    of passing all interval tests ending before $t$ and being deleted. Under these hypotheses the sum
    of the correct-output probabilities is at most

    $$
    H+\sum_{t=1}^{T}t\left[N(G^t w^2/H^m)^{1/(m+1)}+t B(t)\right].
    $$

    The initial history supplies a state and the decoder sends it to a concept, so $w,N>0$.
    Set $B(t)=N\rho_t$ and divide by $N$ to recover (10). The paper takes fair reference
    labels and twice the match indicator as density. Lean allows general normalized densities,
    $p=1$ and $G\ge0$ where the paper assumes $p\ge2$ and $G\ge1$.
    At $T=0$ the sum is empty and a fixed output has summed success one.
    [`interval_bound`](SparseParity/FirstFailure.lean) uses an integrated moment hypothesis.
    Both applications prove the required moment and deletion bounds for their own laws.

11. **Proposition 7** · [`randomized_one_row`](SparseParity/Randomness.lean#L306).
    For $k\le n$, any finite state alphabet of size at most $2^M$, any measurable-fiber random choice
    of programs of length $T=ar$, and any integer $b\ge1$, uniform-support success is at most

    $$
    1/N+\sqrt{2T(2b-1)^k\,2^{M/b}/N}.
    $$

    Here $b$ is the paper's moment parameter $r$. The block length has a separate role.
    The bound may exceed one. It includes $k=0$ and $k=n$, where $N=1$.
    [`one_row`](SparseParity/OneRow.lean) uses the actual width and
    [`successful_lower`](SparseParity/Optimized.lean#L66) gives the optimized lower bounds of (15)
    for deterministic streams with $0<k\le n$, $N\ge3$, the width bound and success at least $2/3$.
    These two results are internal to the library.

## Appendix A — multilinear polynomials

For degree at most $j$, let $D=\sum_{i=0}^j\binom ni$.
[`Coeff`](SparseParity/Polynomial.lean) is the subset of monomials with binary coefficient one.
The empty monomial is available. There are $2^D$ polynomials. Each fresh input is a uniform subset
of the coordinates. Labels are exact evaluations modulo two. For $j=d+1$ with $d\ge0$ put
$F_d=(d+2)256^{d+1}d^d$, using $0^0=1$.

12. [`polynomial_bias`](SparseParity/PolynomialBias.lean#L48) proves (18). For fixed $j=d+1$ and all
    sufficiently large $n$, a uniform polynomial has absolute mean sign exceeding $2^{-n/256}$
    with probability at most $2^{-D/F_d}$.
13. [`random_polynomial_tradeoff`](SparseParity/Randomness.lean#L280) proves (17) and counting.
    For each fixed $j=d+1$, eventually every program selection with measurable fibers on a probability space,
    width at most $2^M$ and mean success at least $2/3$ for a uniform polynomial has $D\le T$
    and either $nD<65536\cdot256 F_d M$ or $2^{n/65536}<T$.
    The length and state type are fixed before the coins select the program.
    The deterministic lower bound [`polynomial_tradeoff`](SparseParity/PolyTradeoff.lean) is used internally.
14. [`appendix_rows`](SparseParity/StatementsExact.lean#L70) takes any natural $n,j$, including zero.
    For $r=\lceil 2^j(D\ln 2+\ln 4)\rceil$ the tape has exactly $2^{r(n+1)}$ states.
    Reading a consistent polynomial after those rows succeeds with probability at least $3/4$ on each target.
    The decoder chooses any consistent polynomial, defaulting to zero on inconsistent tapes.
15. [`polynomial_linear`](SparseParity/PolyCounting.lean#L55) supplies a deterministic program for
    $n>0$, $j=d+1$, with at most $6\cdot2^j nD$ bits, $D\le T\le3\cdot2^jD$,
    mean success at least $2/3$ and success at least $3/4$ on each polynomial.
    The proof chooses $T=2^j(D+2)$. The statement gives the interval above.
    Together with counting this yields the fixed-degree sample order with enough space.

## Proof choices and limits

* **Streaming.** For $k\ge2$, [`many_lower`](SparseParity/TradeLower.lean#L65) uses
  [$h=\max(1,\lfloor k/32\rfloor)$](SparseParity/PivotScale.lean#L30) and
  [$m=\lceil128M/\ell\rceil$, $p=m+1$](SparseParity/TradeParameters.lean#L10).
  Section 6 uses $h=\max(1,\lfloor k/16\rfloor)$ and $p=\lceil4+128M/\ell\rceil$.
  Both use $H=N^{1/32}$. After averaging over supports the lower bound fixes a program
  with at least the mean success. [`sparse_interval`](SparseParity/SparseInterval.lean#L83)
  deletes supports in a binary span. Cancellation gives $G=1$ and the saved record
  bounds the cost of deletion even when the choice depends on a later state.
  The [first-failure argument](SparseParity/FirstFailure.lean#L50) sums the costs over intervals.
  Assuming the stream is too short, Lean bounds these terms directly and obtains
  $(2/3)NT^6\le8NT^4$, contradicting $T\ge8$.
  The intermediate success bound in **display (16)** has no separate Lean proof here.
  In the covering case [`block_choice`](SparseParity/UniformCover.lean#L9) takes
  $b=\lfloor M/(32\ell)\rfloor$ under $32k\ell\le M$. Section 2 takes
  $b=\min(n,\lfloor(M-1)/r\rfloor-1)$ under $12k\ell\le M$.
  The sequential fallback fits width $N$. The alternative **single-bit-stream** deduction in §5
  is outside the formal proof. Theorem 1 includes $k=1$ in its stated range.
  In v1.0.2, §2 adds three upper-bound refinements (a smaller cover, overlapping batches, and linear-memory filtering),
  §6 adds a cutoff remark for $c < 1/12768$, and §8 proves $T_\ast = \Theta(\log n + n/M)$ at $k=1$ using the
  [multipass companion](https://doi.org/10.5281/zenodo.25690751); those refinements, the $k=1$ extension,
  and the optimal logarithmic power at linear memory for fixed $k\ge2$ lie outside this Lean formalization.
* **Queries.** [`legal_code`](SparseParity/Adaptive.lean#L16) chooses zero for $|x|\le1$
  and otherwise uses $\lfloor(x+1)/2\rfloor$ in its proof. This can break ties differently
  from the paper's rounding toward zero. The lower bound needs the error and energy bounds.
  Replies are real. Optional truncation of replies to $[-1,1]$ has no separate Lean root.
  The upper bound clips signed sums to construct bounded **queries**.
  [`large_drop`](SparseParity/Design.lean#L41) uses a single test for $A<2^{42}$ and
  $\lfloor A/2^{41}\rfloor$ pairs otherwise under its large-list hypothesis.
  Section 7 uses the largest even group size up to $\min(m,A/8192)$ for a list of size $m$.
  The [grid](SparseParity/Design.lean#L88) uses zero-based indices.
  At zero tolerance the [exact query](SparseParity/Endpoints.lean#L52) uses weights
  $i/N^2$ for $0\le i<N$ in place of the paper's $2^{-i}$ for $1\le i\le N$.
* **Polynomials.** [Shattering](SparseParity/Shattering.lean#L83) and [slices](SparseParity/Slices.lean)
  replace the derivative proof of the bias estimate. The [lower bound](SparseParity/PolyTradeoff.lean#L9)
  uses the underlying bias moment and the integrated interval bound with short deletion lists.
  Items 12–13 fix the degree before taking the limit. The finite Python tests play no role in the Lean proofs.
  Repeated passes and the sharp transition near full buffering are outside this selection.

## Relation to prior work

**Streaming learning and branching programs.** For researchers studying memory lower bounds,
the question at logarithmic sparsity is whether a polynomial stream can compensate for storing
only order $k$ full rows when a direct buffer uses order $\ell$ rows.
[Kol, Raz and Tal](https://doi.org/10.1145/3055399.3055430)
guess coordinate subsets in [§3](https://www.ias.edu/sites/default/files/math/csdm/16-17/KolRaTa2016.pdf).
Proposition 5 fixes a cover in advance, budgets the retained coordinates and includes the small-width
sequential test. This strategy already accounts for the first regime of Corollary 3.
The positive term in their Theorem 3 log-width bound is at most order $nk$ (Peng and Wu §1.3).
[Garg, Raz and Tal, Corollary 4](https://arxiv.org/abs/1708.02639) give two alternatives.
For $k\le n/2$ they require $\Omega(nk)$ bits or $2^{\Omega(k)}$ samples.
For $k\le n^{0.9}$ they require $\Omega(nk^{0.99})$ bits or $k^{\Omega(k)}$ samples.
At logarithmic $k$ the first sample scale can be polynomial in $n$, and the second memory
scale is below $nk$. Neither comparison forces the $n\log^2 n$ threshold in Corollary 2.
[Lyu, Tal, Wu and Yang, §§3.3–3.4](https://arxiv.org/abs/2310.08070) discuss sparse parity
in a model allowing repeated passes over the same examples. Our learner reads fresh rows once.

**Boolean analysis.** [O'Donnell, Chapter 9](https://doi.org/10.1017/CBO9781139814782)
gives the degree bound for real $q\ge2$ (Theorem 9.21 in the [author's edition](https://arxiv.org/abs/2105.10386)).
The library adapts it to even moments $q=2r$ and Walsh coefficient energy.
[`bounded_degree`](SparseParity/StatementsExact.lean#L57) treats degree at most $k$.
The proof of Proposition 7 uses the [homogeneous inequality](SparseParity/Hypercontractivity.lean#L111),
the [cell estimate](SparseParity/Cells.lean#L124) and a [convex potential](SparseParity/Likelihood.lean).
The paper also derives the second small-sparsity exponent using
[Brown, Bun and Smith, Theorem 4](https://proceedings.mlr.press/v178/brown22a.html) and hypercontractivity.
Appendix A independently recovers the fixed-degree binary consequences of Garg, Raz and Tal,
Corollary 7, and [Beame, Oveis Gharan and Yang, Theorem 6(b)](https://proceedings.mlr.press/v75/beame18a.html).
Their lower bounds allow growing degrees. For the earlier bias estimate of Ben-Eliezer, Hod and Lovett,
see Garg, Raz and Tal, Lemma 5.13. The degree dependence of the constants differs here.

**Statistical query learning.** For learning theorists studying adaptivity, the issue is how
fast a bounded query can shrink a set of candidates when each reply has its own error.
[Blum, Furst, Jackson, Kearns, Mansour and Rudich](https://doi.org/10.1145/195058.195147)
use a common reply in the proof of their SQ dimension lower bound for weak learning (Theorem 12).
Here the [lower bound](SparseParity/Randomness.lean#L102) fixes a rounded oracle for each target,
then fixes coins successful on at least $2N/3$ targets. Orthogonality bounds the total squared
correlation by one, giving $2N/3\le1+qA$ along the common-answer path at depth $q$.
At $A=N$ that inequality alone cannot explain growing depth. A [second path](SparseParity/Adaptive.lean#L139)
through large rounding buckets yields the extra term, and [bounded queries](SparseParity/Search.lean#L112)
attain the same order. The adaptive sparse recovery comparisons in §1.3 use relative reconstruction
error in place of per-answer tolerance. [Metadata](formalization.yaml) lists the sources and their roles.
Novelty and priority are unknown.

## Repository and verification

[`SparseParity.lean`](SparseParity.lean) imports all 68 proof submodules. `SparseParitySolution`
publicly imports that library. `SparseParityChallenge` imports only Mathlib and restates the
definitions with their bodies. Only the 15 selected theorem proofs are holes in the Challenge.
There are no open definitions. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

The [Lake configuration](lakefile.toml) defaults to `SparseParity` and `SparseParitySolution`,
both with warnings as errors. The Challenge is built separately with its placeholder warnings disabled.
The toolchain is `leanprover/lean4:v4.35.0`. The [manifest](lake-manifest.json) pins Mathlib at
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

### Changes from the v1.0.2 companion

The comparison package adds the Challenge, Solution and configuration. Of the 69 library modules
in [`sparse-parity-lean4-v102.tar.gz`](https://zenodo.org/records/25746794/files/sparse-parity-lean4-v102.tar.gz)
(which keeps the exact module sources of v1.0.1 while removing companion scheduler logs and omitting
`Audit.lean`, `Binders.lean`, `Definitions.lean` and `Statements.lean` here), 50 match byte for byte, including the umbrella.
The other 19 have changes for Comparator. The following names refer to files in [`SparseParity/`](SparseParity/).

* `Polynomial.lean` and `PolyInterval.lean` write the real base in the denominators of
  `polyBias` and `polySuccess` as `((2 : ℕ) : ℝ)` (`((2 : Nat) : Real)`).
  Their divisors remain $2^n$ and $2^D$. `PolyTuple.lean` does the same for the fair row law.
  `BiasMoment.lean` simplifies those casts. `PolyCounting.lean`, `PolynomialBias.lean`,
  `PolyTradeoff.lean` and `StatementsExact.lean` align numerals and proofs, including the row ceiling.
* `Randomness.lean` imports the product instances, supplies the component finite types for
  `programFinite` explicitly, and aligns real constants and proof steps under local bindings.
  The program type, success thresholds and coin laws are unchanged.
* `Asymptotics.lean`, `Complexity.lean`, `Deterministic.lean`, `Logarithmic.lean`, `Optimum.lean`,
  `Parameters.lean`, `Scale.lean`, `Threshold.lean`, `TradeLower.lean` and `Tradeoff.lean` likewise
  adjust numeral casts or the proof steps that use them. Real ratios such as $2/3$ remain real divisions.

### Evidence and authorship

The companion reports strict compilation and replay for its original 346 theorems and 173 definitions
and abbreviations. Its NanoDa count of 31,375 includes dependencies. A separate Colab comparison log
supplied for the packaged sources reports the same 15 names on both sides, acceptance by Lean default,
Lean paranoid, lean4lean, NanoDa, con-leche and con-ron, and exit code zero. The last two report
29,764 declarations each with `--verified`. The log warns that the sandbox was disabled and reports
a Mathlib URL warning. It records no commit hash. This is preliminary evidence only.

Qian Peng and Peiwei Wu formulated the framework and proof strategy and reviewed and revised the manuscript
and the scope of the formalization. Antigravity and Codex assisted with proof exploration, Lean development,
verification scripting and drafting. Codex prepared the comparison files and performed a static editorial
pre-audit against the manuscript, companion and supplied log. This review ran no compiler or proof checker.
No independent peer review, protected Palomar verification, or registration is claimed.
The repository is released under the [MIT License](LICENSE).
