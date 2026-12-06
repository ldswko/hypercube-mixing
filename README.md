# Coupling the Lazy Random Walk on the Hypercube

CS1715 Final Project · Lloyd Sangwoo Ko

This project formalizes a total variation bound for the lazy random walk on the hypercube in Lean 4. The main theorem, `HypercubeMixing.hypercube_mixing_bound`, proves that for every dimension $d \ge 1$, every starting vertex $x$, and every time $t \ge 0$,

$$
\left\|P^t(x,\cdot)-\pi\right\|_{\mathrm{TV}}
\le d\left(1-\frac{1}{d}\right)^t,
$$

where $P$ is the transition rule and $\pi$ is uniform on the cube. In the theorem statement, the dimension is written as `n + 1` so the type of coordinates is nonempty.

## Definitions and design choices

`Cube d` is the function type `Fin d → Bool`. This makes evaluating the bit at a coordinate ordinary function application. The function `refresh i b x` uses `Function.update` to set coordinate `i` of `x` to `b`. At each step the walk chooses a coordinate uniformly and replaces its bit with an independent fair bit. It stays put with probability $1/2$ and moves to each of its $d$ neighbors with probability $1/(2d)$.

The formalization represents a distribution through expectations of real-valued test functions. For instance, applying the expectation to `eventTest A`, which equals $1$ on $A$ and $0$ elsewhere, gives the probability of $A$. Uniform expectation is `average`, the finite sum divided by the number of elements. The transition `singleStep` maps a test function to the function giving its expected value after one step from each vertex. The recursive function `evolve` iterates this operator $t$ times.

This representation lets the proofs work with finite sums and function identities. In particular, a marginal identity says that evaluating a test on just one component of the pair gives the same expectation as evaluating that test under the corresponding single walk. Total variation is the supremum of the absolute difference of the two expectations over event indicators. Every event on the cube can be represented by a `Finset`, so this is the usual finite-state definition.

## Proof strategy

1. **Check the marginals.** The operator `sharedStep` uses the same random coordinate and bit for both walks. In `shared_fst` and `shared_snd`, induction on time shows that a test depending on one component evolves just as it does under `singleStep`. At time zero both expressions evaluate the test at the corresponding initial vertex. In the successor case the induction hypothesis applies to each possible updated pair, and the remaining average is the single-walk transition.

2. **Prove stationarity.** Refreshing a fixed coordinate averages staying at the current vertex and flipping that bit. The lemma `flip_involutive` proves that flipping twice returns the original vertex, so the flip permutes the cube. Reindexing the uniform sum along this permutation proves `uniform_refresh`. Averaging over the coordinate gives `uniform_stationary`, and induction gives stationarity at every time. Thus when `jointLaw` starts the first walk at $x$ and the second walk uniformly, their time-$t$ marginals are $P^t(x,\cdot)$ and $\pi$.

3. **Bound disagreement.** For a fixed coordinate $j$, refreshing $j$ makes the two bits agree and refreshing any other coordinate leaves their disagreement indicator unchanged. The lemma `sharedStep_disagreement` therefore shows that one step multiplies the expected indicator by $1-1/d$. The lemma `evolve_disagreement` iterates this identity. If the two vertices differ, at least one coordinate differs. Lean proves the corresponding indicator inequality in `offDiagonal_le_sum`, then takes expectations to get the union bound in `shared_offDiagonal_bound`.

4. **Apply the coupling inequality.** For every event $A$, the absolute difference of its indicators on the two vertices is at most the indicator that the vertices differ. The lemma `totalVariation_le_coupling` uses the marginal identities, subtraction, and monotonicity of expectation to turn this pointwise inequality into a bound on the difference of event probabilities. Taking the supremum over $A$ and applying the disagreement estimate gives `hypercube_mixing_bound`.

## Checking the proof

The project uses Lean 4.33.0 and Mathlib. From the project root, run:

```sh
lake exe cache get
lake env lean HypercubeMixing.lean
```

The final `#print axioms` command lists `propext`, `Classical.choice`, and `Quot.sound` as dependencies of the main theorem.

## Reference

The shared-coordinate coupling follows David A. Levin and Yuval Peres, *Markov Chains and Mixing Times*, 2nd ed., Chapter 5, §5.3. The Lean proof obtains the bound by iterating the coordinate disagreement identity and applying a finite union bound. [Textbook PDF](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf)
