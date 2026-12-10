# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bottom heaviness of the four q-Stirling families

## Original statement

    Prove Sagan and Swanson’s Conjecture 7.6. For every $n\in\mathbb N$ and $k\in\mathbb Z$, each of the four polynomials $S[n,k]$, $c[n,k]$, $S_B[n,k]$, and $c_B[n,k]$ has bottom-heavy coefficients.
    
    For any of these polynomials $P$, let $d=\deg P$ when $P\ne0$ and set $d=0$ when $P=0$. With $a_j=[q^j]P$, prove that
    $$
    a_r\ge a_{d-r}\qquad\text{for every }r\in\mathbb N\text{ with }2r<d.
    $$

## Source or original work

    Bruce E. Sagan and Joshua P. Swanson, q-Stirling numbers in type B (2022 preprint), arXiv:2205.14078v1, Section 7.5, Conjecture 7.6, p. 40 (definition on p. 39). Journal edition DOI 10.1016/j.ejc.2023.103899.

## Definitions and assumptions

    The variable $q$ is formal, and $\mathbb N$ includes zero. For $a\in\mathbb N$, write $[a]_q=\sum_{0\le j<a}q^j$, so $[0]_q=0$. All four families start with the same row $P[0,k]=\delta_{0,k}$, which is one at $k=0$ and zero otherwise. For $k<0$ all entries are zero. For $n,k\ge0$, the unshifted families of types A and B are given by equations (2), (5), (8), and (9) in successor-row form.
    
    $$
    \begin{aligned}
    S[n+1,k] &= S[n,k-1]+[k]_q S[n,k],\\
    c[n+1,k] &= c[n,k-1]+[n]_q c[n,k],\\
    S_B[n+1,k] &= S_B[n,k-1]+[2k+1]_q S_B[n,k],\\
    c_B[n+1,k] &= c_B[n,k-1]+[2n+1]_q c_B[n,k].
    \end{aligned}
    $$
    
    Here $S$ and $S_B$ are of the second kind, and $c$ and $c_B$ are the signless first-kind families. The coefficient list starts at exponent zero. The strict inequality $2r<d$ makes the condition vacuous for zero and constant polynomials.
