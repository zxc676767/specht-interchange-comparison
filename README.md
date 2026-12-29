# Spectral Comparison on Specht Modules: Sharp Hook Bounds, Stars, Small Graphs, and Regular Spectral Gaps

This repository contains the manuscript (`paper.tex`, `paper.pdf`) and standalone, zero-dependency **Lean 4.16.0** formalization (`lean/`) proving four main results toward Gil Alon's $\frac{2}{3}$ spectral comparison conjecture on Specht modules (`arXiv:2610.22151`, 2026) for the interchange process.

## Main Results

Let $G = ([n], w)$ be a weighted graph with nonnegative edge weights $w_{ij} \ge 0$, total weight $W = \sum_{i<j} w_{ij}$, standard graph Laplacian eigenvalues $0 = \mu_1(G) \le \mu_2(G) \le \dots \le \mu_n(G)$, and interchange-process generator $L_G = \sum_{i<j} w_{ij}(1 - (ij)) \in \mathbb{R}[S_n]$. Let $\lambda_{\min}(G, \lambda)$ denote the smallest eigenvalue of $L_G$ acting on the irreducible Specht module $S^\lambda$ ($\lambda \vdash n$). Alon conjectured that for every weighted graph $G$ and every dominance-comparable pair $\sigma \unrhd \tau$ with $\sigma \neq (n)$,
$$\lambda_{\min}(G, \tau) \;\ge\; \frac{2}{3}\,\lambda_{\min}(G, \sigma).$$

1. **Theorem 1 (Exact Exterior-Derivation Spectrum & Sharp Hook Comparison):**
   On every hook Specht module $S^{(n-k, 1^k)} \cong \Lambda^k V$, $L_G$ acts identically as the exterior derivation $d\Lambda^k(L(G)|_V)$, yielding exact eigenvalues $\{\mu_{i_1}(G) + \dots + \mu_{i_k}(G) : 2 \le i_1 < \dots < i_k \le n\}$ and the sharp comparison
   $$\lambda_{\min}\bigl(G, (n-b, 1^b)\bigr) \;\ge\; \frac{b}{a}\,\lambda_{\min}\bigl(G, (n-a, 1^a)\bigr) \qquad (1 \le a < b \le n-1)$$
   on every weighted graph $G$, with equality iff $\mu_2(G) = \dots = \mu_{b+1}(G)$.

2. **Theorem 2 (Complete Resolution for All Stars $K_{1, n-1}$ & Equality Classification):**
   Via the $n$-th Jucys–Murphy element $J_n$, $\lambda_{\min}(K_{1,n-1}, \lambda) = n - 1 - \lambda_1 + m_1(\lambda)$, where $m_1(\lambda)$ is the multiplicity of the largest part. This resolves Alon's $\frac{2}{3}$ conjecture for all $K_{1,n-1}$ ($n \ge 2$) with the refined bound $\frac{n-a}{n-1-a+\lfloor n/a \rfloor} \ge \frac{2}{3}$ ($a = \sigma_1 \ge 2$), and classifies equality as occurring iff $n = 2m$ ($m \ge 2$), $\sigma = (2^m)$, and $\tau = (2, 1^{2m-2})$.

3. **Theorem 3 (Complete Resolution for All Weighted Graphs on $n = 4$ Vertices):**
   Using the explicit Klein-4 orthonormal basis of $V \subset \mathbb{R}^4$ and the quotient $S_4 / V_4 \cong S_3$ for $S^{(2,2)}$, we give an elementary, self-contained proof of Alon's $\frac{2}{3}$ conjecture for *every* weighted graph on $4$ vertices and prove that uniformly weighted stars $t \cdot K_{1,3}$ ($t > 0$) at $((2,2), (2,1,1))$ are the unique non-degenerate equality cases.

4. **Theorem 4 (Conjugate Duality, Spectral-Gap Criterion, Regular Graphs, & $K_{a,b}$):**
   Combining conjugate duality $L_G|_{S^{\lambda'}} \cong 2W I - L_G|_{S^\lambda}$ with the Frobenius trace bound $\lambda_{\min}(G, \sigma) \le W\bigl(1 - \frac{c(\sigma)}{\binom{n}{2}}\bigr)$, we prove a universal spectral-gap criterion that settles Alon's conjecture for all bottom hooks $k \ge n - 1 - \lfloor n/6 \rfloor$ on every $d$-regular graph (and for $\tau = (2, 1^{n-2})$ on *every* $d$-regular graph with $n \ge 3$). We also establish the exact Littlewood–Richardson spectrum formula for $K_{a,b}$ and verify the conjecture exhaustively for all $a + b \le 9$.

## Lean 4.16.0 Formalization

The standalone Lean 4.16.0 project in `lean/` has **zero external dependencies**, **zero `sorry`**, **zero `Classical.choice`**, and **zero custom axioms** (every theorem depends only on `[propext, Quot.sound]`).

| Paper Result | Lean 4 Theorem (`SpechtComparison`) | Content Formalized |
|---|---|---|
| Theorem 1 | `hook_ratio_bound` | Sharp hook comparison $b \sum_{j<a} \mu_j \le a \sum_{j<b} \mu_j$ |
| Theorem 1 | `hook_ratio_equality` | Equality iff $\mu_0 = \mu_1 = \dots = \mu_{b-1}$ |
| Theorem 2 | `star_two_thirds_ineq` | Core star inequality $2(n - 1 - a + \lfloor n/a \rfloor) \le 3(n - a)$ |
| Theorem 2 | `star_equality_characterization` | Core equality iff $a = 2 \land 2 \mid n$ |
| Theorem 2 | `star_partition_two_thirds` | Full partition-level comparison for $K_{1,n-1}$ |
| Theorem 2 | `star_partition_equality` | Full equality classification $\sigma = (2^m), \tau = (2, 1^{2m-2})$ |
| Lemma 5.1(a) | `n4_klein_e2_identity` | Klein-4 minor sum $e_2 = 3q + 4(a_1 a_2 + b_1 b_2 + c_1 c_2)$ |
| Lemma 5.1(b) | `n4_disc_nonneg` | Discriminant nonnegativity $W^2 - 3q \ge 0$ |
| Lemma 5.1(c) | `n4_max_side_ge_disc` | $a^2 \ge W^2 - 3q$ for $a \ge b \ge c \ge 0$ |
| Theorem 3 | `eigenvalue_dispersion_identity` | $(3\mu_4 - S)^2 + 3(\mu_3 - \mu_2)^2 = 4(S^2 - 3e_2)$ |
| Theorem 3 | `sqrt_comparison_identity` | $(W + y)^2 - (4W^2 - 9q) = 2y(W - y)$ when $y^2 = W^2 - 3q$ |
| Theorem 3 | `n4_two_thirds_core_ineq` | $2(W - y) \le 3(2W - \mu_4)$ for all $n = 4$ graphs |
| Theorem 3 | `n4_two_thirds_equality_conditions` | Equality forces $\mu_2 = \mu_3$, $p = 0$, $y \in \{0, W\}$ |
| Theorem 4(c) | `spectral_gap_criterion` | Unconditional spectral-gap criterion |
| Theorem 4(c) | `spectral_gap_criterion_refined` | Frobenius-trace refined spectral-gap criterion |
| Theorem 4(d) | `regular_graph_bottom_hooks` | Regular graphs for $6(n - 1 - k) \le n$ |
| Theorem 4(d) | `regular_graph_n5_nonhook` | Complete $n = 5$ regular-graph resolution |

## Build Instructions

### Lean 4.16.0 Verification & Axiom Audit
```bash
cd lean
lake build
```
This compiles `SpechtComparison.lean` and runs `#print axioms` on all 17 theorems via `SpechtComparison/Audit.lean`.

### LaTeX Manuscript
```bash
pdflatex paper.tex
pdflatex paper.tex
```
