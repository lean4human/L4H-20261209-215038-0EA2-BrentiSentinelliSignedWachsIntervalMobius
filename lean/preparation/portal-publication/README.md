# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Brenti–Sentinelli Conjecture 6.2 on Möbius values of signed Wachs Bruhat intervals

## Original statement

    For every positive integer $n$ and every comparable pair $u\le v$ in $W(B_n)$, the integer-valued Möbius function of the induced strong Bruhat order satisfies $\mu(u,v)\in\{-1,0,1\}$.

## Source or original work

    Francesco Brenti and Paolo Sentinelli, “Wachs permutations, Bruhat order and weak order,” arXiv:2212.04932v1, 9 December 2022. §6, Conjecture 6.2 (printed and PDF p. 36). See §2, Theorem 2.4 and Proposition 2.6 (pp. 4–5) for the Bruhat order and the signed Wachs definition on p. 6.

## Definitions and assumptions

    Let $[\pm n]=\{-n,\ldots,-1,1,\ldots,n\}$ with its usual integer order. The hyperoctahedral group $B_n$ consists of the bijections $w$ of $[\pm n]$ satisfying $w(-i)=-w(i)$. A signed Wachs permutation is an element $w\in B_n$ such that
    $$
    \bigl|w^{-1}(2a-1)-w^{-1}(2a)\bigr|=1
    \qquad(1\le a\le\lfloor n/2\rfloor).
    $$
    The inverse positions are integers. In particular, the distance between positions $-1$ and $1$ is two.
    
    The set $W(B_n)$ of these permutations inherits the strong Bruhat order from $B_n$. Equivalently, $u\le v$ holds if and only if, for every prefix length and every signed letter $q$, the prefix of the full word $w(-n),\ldots,w(-1),w(1),\ldots,w(n)$ for $u$ contains at most as many entries at least $q$ as the corresponding prefix for $v$. On this induced poset, $\mu(u,u)=1$ and for $u<v$,
    $$
    \mu(u,v)=-\sum_{\substack{x\in W(B_n)\\u\le x<v}}\mu(u,x).
    $$
