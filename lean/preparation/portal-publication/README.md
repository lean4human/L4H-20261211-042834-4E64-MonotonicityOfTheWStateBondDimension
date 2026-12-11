# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is the minimum bond dimension of the W-state nondecreasing?

## Original statement

    For each positive integer $n$, let $d(n)$ be the least positive integer $d$ for which there exist two complex $d\times d$ matrices $A_0$ and $A_1$ that give a translation-invariant matrix product representation of the normalized $n$-qubit W-state with periodic boundary conditions. That is, for every binary word $(i_1,\ldots,i_n)\in\{0,1\}^n$, the matrices satisfy
    
    $$
    \operatorname{Tr}(A_{i_1}\cdots A_{i_n})=
    \begin{cases}
    \frac{1}{\sqrt{n}}, & \sum_{j=1}^{n} i_j=1,\\
    0, & \sum_{j=1}^{n} i_j\ne 1.
    \end{cases}
    $$
    
    Is $d(n)\le d(n+1)$ for every positive integer $n$?

## Source or original work

    Petr Klimov, Richik Sengupta and Jacob Biamonte. On Translation-Invariant Matrix Product States and advances in MPS representations of the W-state. arXiv preprint, version two, 2023. Section Four, Problem Six and the preceding paragraph, page seventeen. See also the concluding discussion on page eighteen.

## Definitions and assumptions

    At each $n$, the same two matrices are used at all sites, and their entries are arbitrary complex numbers. The factors in the trace are taken in the order of the word.
