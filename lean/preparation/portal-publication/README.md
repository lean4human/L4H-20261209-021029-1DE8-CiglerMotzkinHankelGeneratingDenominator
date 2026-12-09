# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cigler’s Theorem 1.1 on the denominator of Motzkin Hankel generating functions

## Original statement

    Define the Lucas polynomials and their associated factors by
    
    $$
    L_0(t)=2,\qquad L_1(t)=t,\qquad L_{r+2}(t)=tL_{r+1}(t)-L_r(t)\quad(r\ge0).
    $$
    $$
    A_0(x,t)=1-x,\qquad A_r(x,t)=x^2-L_r(t)x+1\quad(r>0),\qquad
    h_m(x,t)=\prod_{j=0}^{\lfloor m/2\rfloor}A_{m-2j}(x,t)^{\binom mj}.
    $$
    For every integer $m>0$, prove that there is a polynomial $R_m(x,t)\in\mathbb Z[t][x]$ such that
    
    $$
    h_m(x,t)D_m(x,t)=R_m(x,t)
    $$
    in $\mathbb Z[t]\llbracket x\rrbracket$. Equivalently, $D_m(x,t)=R_m(x,t)/h_m(x,t)$, since $h_m(0,t)=1$. The displayed product supplies a denominator and allows cancellation. The separate case $m=0$ is $D_0(x,t)=1/(1-x)$.
    

## Source or original work

    Johann Cigler, Some remarks and conjectures about Hankel determinants of polynomials which are related to Motzkin paths, arXiv:2204.09910v4 (2022), DOI 10.48550/arXiv.2204.09910. §1.1, pp. 4–5, the denominator paragraph following the Lucas root formulas and Theorem 1.1, equations (1.19)–(1.20).

## Definitions and assumptions

    Take $t$ to be an indeterminate. For $n\ge0$, let $M_n(t)$ be the total weight of paths of $n$ steps from $(0,0)$ to $(n,0)$ that stay at nonnegative height. Up and down steps $(1,\pm1)$ have weight $1$. Every horizontal step $(1,0)$ has weight $t$, including at height zero. Writing $M_{n,k}$ for the corresponding weights for endpoint $(n,k)$, set $M_{0,k}=[k=0]$ and $M_{n,k}=0$ for $k<0$. For $m,n\ge0$ use the height-zero moments $M_n=M_{n,0}$ and set
    
    $$
    d_m(n,t)=\det\!\big(M_{m+i+j}(t)\big)_{0\le i,j<n},
    \qquad d_m(0,t)=1,\qquad
    D_m(x,t)=\sum_{n\ge0}d_m(n,t)x^n.
    $$
    
