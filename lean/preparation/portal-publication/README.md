# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Expected absorption time for the mirror-step gambler’s ruin with general probabilities

## Original statement

    Give a formula in terms of $N,x,q_1,q_2,p$ for the expected number of steps $g(x)=\mathbb{E}_x[\tau]$, where $\tau$ is the first time the walk reaches $0$ or $N$. Its endpoint values are $g(0)=g(N)=0$, and for every $1\le i\le N-1$ the first-step recurrence is
    $$
    g(i)=1+q_1g(i-1)+q_2g(i+1)+pg(N-i).
    $$
    
    The Lean target asks for a determinantal formula. With $i,j\in\{1,\ldots,N-1\}$, define the interior transition matrix by
    $$
    Q_{ij}=q_1\mathbf{1}_{\{j=i-1\}}+q_2\mathbf{1}_{\{j=i+1\}}+p\mathbf{1}_{\{j=N-i\}}.
    $$
    Here $\mathbf{1}_{\{\cdot\}}$ denotes an indicator. Set $A=I-Q$, and let $A^{(x)}$ be obtained from $A$ by replacing column $x$ with ones. Prove that $\det A\ne 0$ and that
    $$
    \mathbb{E}_x[\tau]=\sum_{n=0}^{\infty}\ \sum_{j=1}^{N-1}(Q^n)_{xj}
    =\frac{\det A^{(x)}}{\det A}.
    $$
    The inner sum is the probability that the walk started at $x$ is still in the interior after $n$ steps.

## Source or original work

    Lucy Martinez, A symbolic computational approach to the generalized gambler’s ruin problem in one and two dimensions, first arXiv version, December 2024. Opening paragraph of Section Five on page sixteen.

## Definitions and assumptions

    Let $N$ be an integer with $N\ge 2$, and let the starting state $x$ be an integer with $1\le x\le N-1$. The real probabilities satisfy $q_1,q_2\ge 0$, $0<p<1$, and $q_1+q_2+p=1$. At each interior state $i$, the walk moves to $i-1$, $i+1$, or $N-i$ with probabilities $q_1$, $q_2$, and $p$, respectively. Probabilities add when destinations coincide. The walk stops on first reaching either endpoint.
