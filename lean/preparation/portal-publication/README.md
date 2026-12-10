# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Weighted squared 2×2 minors versus max-weighted 3×3 minors

## Original statement

    Let $n\ge 3$ and let $x,y,z\in\mathbb R^n$ with $\sum_t z_t^2=1$, $\sum_t z_tx_t=0$ and $\sum_t z_ty_t=0$ (no orthonormality of $x,y$ is required). Put $p_{ij}=x_iy_j-x_jy_i$ and $q_{ijk}=\det\begin{pmatrix}x_i&x_j&x_k\\y_i&y_j&y_k\\z_i&z_j&z_k\end{pmatrix}$. For arbitrary real weights $a_{ij}=a_{ji}$ ($i\ne j$; no sign condition), $\sum_{i<j}a_{ij}p_{ij}^2\le\sum_{i<j<k}\max\{a_{ij},a_{ik},a_{jk}\}\,q_{ijk}^2$.

## Source or original work

    Mathesis: mathoverflow-469781-weighted-orthogonal-minors, version 2.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23931737-proof-of-the-weighted-minor-inequality-in-mathoverflow-469781/blob/9de6d4ae6b4b491a898cf030ee365b987e0d1502/versions/v2/manuscript/weighted-minors/note.tex
    Statement location: quote_1: bytes 2271..2543 sha256 1c6cbca5e64f8942dafc30b98dcaa1373f59c9cd19839561dfc4b3093865c989; quote_2: bytes 2125..2235 sha256 86307c9001c5966e928e2e0ed34b592027adea7959baf6f6c854720d2a9b5111
    Mathesis target: mathesis-papers/10.5281-zenodo.23931737-proof-of-the-weighted-minor-inequality-in-mathoverflow-469781/direct-562d61ca745b0e4248996eac
    Source SHA-256: d43c669bdb2ef9762aec71de8c0fa988f27cd88795c59bc395b023a5a8b4aa48
    Target SHA-256: 1abc59754042e03770dec22d0e97bc4a5e714bc70937121e36050b7752c31bd7
    Public package SHA-256: c0cb995fb07069a4e5fc4096671f5bb783d4a5a4973fb6ba0e732ddcaf6eceda

## Definitions and assumptions

    definitions: For $x,y,z\in\mathbb R^n$: $p_{ij}=x_iy_j-x_jy_i$ and $q_{ijk}=\det\begin{pmatrix}x_i&x_j&x_k\\y_i&y_j&y_k\\z_i&z_j&z_k\end{pmatrix}$. Sums are over increasing index tuples $i<j$ and $i<j<k$ in $[n]$.
    
    domains: $n\in\mathbb N$ with $n\ge 3$; $x,y,z\in\mathbb R^n$; weights $a_{ij}\in\mathbb R$ for $i\ne j$ with $a_{ij}=a_{ji}$ (diagonal unused).
    
    quantifiers: For all $n\ge3$, for all $x,y,z\in\mathbb R^n$ with $\|z\|=1$, $\langle z,x\rangle=\langle z,y\rangle=0$, for all real symmetric off-diagonal weights $a$: the inequality holds.
    
    assumptions: $n\ge3$; $\sum_t z_t^2=1$; $\sum_t z_tx_t=0$; $\sum_t z_ty_t=0$; $a_{ij}=a_{ji}$ for $i\ne j$. No sign condition on $a$, no orthonormality of $x,y$.
    
    boundaries: Weights may be zero or negative; $x=y=0$ allowed (both sides 0). $n=3$ is included (single triple). Equality occurs for constant weights.
    
    nonvacuity: The standard basis vectors $x=e_1,y=e_2,z=e_3$ in $\mathbb R^3$ satisfy the hypotheses (an orthonormal triple, the setting of the MathOverflow question); then $p_{12}=1$, $q_{123}=1$ and the inequality reads $a_{12}\le\max\{a_{12},a_{13},a_{23}\}$, non-trivial in general for generic orthonormal triples in higher $n$.
    
    prerequisites: Lemma 2 (pair-family comparison, c2) and a threshold/level-set decomposition of the weights, plus the mass identity $\sum p_{ij}^2=\sum q_{ijk}^2$ for the shift to signed weights. Orthonormal case also follows from Lyons (2003), Theorem 6.2.
