# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Primorial coprime gaps up to twice the preceding prime (de Polignac’s conjecture as reported by Ziller)

## Original statement

    Prove or disprove in Lean the primorial-gap conjecture that Ziller attributes to de Polignac. For every integer $k>1$, every positive even integer $t\le 2p_{k-1}$ belongs to $G_k$. Equivalently,
    $$2p_{k-1}\le N_{\min}(k)\qquad\text{for every }k>1.$$
    
    In Section 4, Ziller writes, “De Polignac presumed $2\cdot p_{k-1}\le N_{\min}(k)$[3] for $k>1$.”
    
    Ziller’s Table 1 gives two counterexamples. At $k=6$, the gap $20$ is absent and the threshold is $2p_5=22$. At $k=8$, the gap $32$ is absent and the threshold is $2p_7=34$.

## Source or original work

    Mario Ziller, On differences between consecutive numbers coprime to primorials, arXiv:2007.01808v1 (2020). Section 4, printed and PDF p. 13, with counterexamples in Table 1, printed and PDF p. 12.

## Definitions and assumptions

    Let $p_1=2<p_2<\cdots$ be the primes. For each integer $j\ge 1$, let $P_j=\prod_{i=1}^j p_i$. List the integers in $[1,P_j-1]$ coprime to $P_j$ in increasing order as $a_{j,1},\ldots,a_{j,m_j}$, where $m_j=\varphi(P_j)$. This list starts at $1$ and ends at $P_j-1$. Define
    $$G_j=\{a_{j,i+1}-a_{j,i}:1\le i<m_j\}\cup\{2\}.$$
    
    Coprimality to $P_j$ depends only on the residue modulo $P_j$. Concatenating copies of the list shifted by $0,P_j,2P_j,\ldots$ gives the increasing sequence of all positive integers coprime to $P_j$. The gap from the last entry of one copy to the first of the next is $(P_j+1)-(P_j-1)=2$. Thus $G_j$ is precisely the set of gap values in Ziller’s sequence $D(j)$. All gaps are positive and even because the sequence is strictly increasing and its terms are odd.
    
    Let $N_{\min}(j)$ be the greatest even integer $N\ge 2$ such that every positive even integer $t\le N$ belongs to $G_j$.
