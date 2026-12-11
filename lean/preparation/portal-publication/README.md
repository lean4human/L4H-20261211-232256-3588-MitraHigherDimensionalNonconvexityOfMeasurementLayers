# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Nonconvexity of four layers of quantum measurement pairs in higher dimensions

## Original statement

    For each finite dimension $d>2$, let $H_d=\mathbb C^d$. For fixed finite nonempty outcome sets $X,Y$, consider the ordered pairs $(A,B)$ of POVMs on $H_d$, with outcomes $X$ for $A$ and $Y$ for $B$. The four layers consist of the broadcastable, one-side broadcastable, mutually nondisturbing, and nondisturbing pairs.
    
    For every such $d$ and each of the four layers, do there exist outcome sets $X,Y$, two pairs $(A_1,B_1)$ and $(A_2,B_2)$ in that layer with these same outcome sets, and a real $t$ with $0<t<1$, for which the pair
    $$
    \bigl(tA_1+(1-t)A_2,\ tB_1+(1-t)B_2\bigr)
    $$
    lies outside that layer? The combination uses the same $t$ in both coordinates and is taken effect by effect.

## Source or original work

    Arindam Mitra, Layers of classicality in the compatibility of measurements, Physical Review A, volume 104, article 022206, 2021. The question appears in Section Four on page nine of the fourth arXiv version.

## Definitions and assumptions

    A POVM is a family of positive semidefinite effects whose sum is the identity. Thus $\sum_{x\in X} A_x=I$ and $\sum_{y\in Y} B_y=I$, where $I$ is the identity on $H_d$. A state $\rho$ is a positive semidefinite operator of trace one on $H_d$. All channels are completely positive and trace preserving.
    
    A pair is broadcastable if a single channel $\Lambda$ from $H_d$ to $H_d\otimes H_d$ satisfies
    $$
    \operatorname{tr}(\rho E)=\operatorname{tr}(\Lambda(\rho)(E\otimes I))=\operatorname{tr}(\Lambda(\rho)(I\otimes E))
    $$
    for every state $\rho$ and every effect $E$ of either POVM. It is one-side broadcastable if a single channel with the same input and output spaces satisfies
    $$
    \operatorname{tr}(\rho A_x)=\operatorname{tr}(\Lambda(\rho)(A_x\otimes I)),\qquad
    \operatorname{tr}(\rho B_y)=\operatorname{tr}(\Lambda(\rho)(I\otimes B_y))
    $$
    for all states $\rho$ and outcomes $x\in X$, $y\in Y$.
    
    Measuring $A$ without disturbing $B$ means that there is an instrument $(\mathcal I_x)_{x\in X}$, a family of completely positive maps on operators on $H_d$ whose sum $\Phi=\sum_{x\in X}\mathcal I_x$ is a channel, with
    $$
    \operatorname{tr}(\mathcal I_x(\rho))=\operatorname{tr}(\rho A_x),\qquad
    \operatorname{tr}(\Phi(\rho)B_y)=\operatorname{tr}(\rho B_y)
    $$
    for all states $\rho$ and outcomes $x\in X$, $y\in Y$. Measuring $B$ without disturbing $A$ is defined by exchanging the two POVMs and their outcome sets. A pair is mutually nondisturbing if both directions are possible, with an instrument for each direction. It is nondisturbing if at least one direction is possible.
