# Checker for chem-chaos-proof-cs9

    python3 -I cs9_chaos.py <certificate.json>

Decides whether a file proves that the chemical system CS9 (Plesa and Sprott, arXiv:2601.02787),
`x' = -4x + xy, y' = 6y - yz/5, z' = 4x + 6y - 2z`, is chaotic: positive topological entropy of the time-one map on a
compact invariant set in `{x, y, z >= 0}`. Python 3.10 or later and numpy. The file is parsed strictly as data and
never run. The last line printed is the verdict, one line of JSON; exit status 0 accepted, 1 refused, 2 our own error.

    {"problem": "chem-chaos-proof-cs9", "verdict": "accepted", "checker": "cs9_chaos", "checker_version": "1", ...}

## File format

JSON, at most 64 KiB of ASCII. Numbers are strings `"p"` or `"p/q"` with at most 15 digits on each side.

- `section`: always `{"coordinate": "y", "value": "4", "crossing": "increasing"}`.
- `h_sets`: 1 to 8 boxes `{"a", "b", "alpha", "beta", "delta"}` on the section, meaning
  `{(x, z): a <= x <= b, |z - alpha - beta x| <= delta}` (`beta = "0"` gives a rectangle). They must have disjoint
  x-ranges and lie in `0 < z < 30`, where the flow crosses the section upwards.
- `transition_matrix`: 0-1 matrix `A`; `A[i][j] = 1` claims that box i covers box j under the first return map.
- `grid` (optional): first subdivision `[pieces in x, pieces across]` of each box. A hint; it cannot change what is proved.

Notes under `system`, `coordinates_on_section`, `h_set_convention` and a box's `name` are ignored.

## What is tested

For the first return map `P` to `{y = 4, y' > 0}`, with interval arithmetic for exactly these coefficients:

1. `P` is defined on every box: each orbit goes up through `y = 4`, down once and up again, transversally each time.
2. For `A[i][j] = 1`: a point of `P(N_i)` with `a_j <= x <= b_j` satisfies `|z - alpha_j - beta_j x| < delta_j`, and one
   of the edges `x = a_i`, `x = b_i` is mapped to `x < a_j`, the other to `x > b_j`.
3. Some power of `A` has a diagonal entry of at least 2, so its spectral radius is above 1.

## Why this is enough

By 2, a curve in `N_i` joining its left and right edges contains a piece that `P` maps to such a curve in `N_j`
(intermediate value theorem). Nested intervals then give, for every infinite path in the graph of `A`, a point whose
return orbit follows it. The boxes are disjoint, so `P` on a compact invariant set `L` has the subshift of `A` as a
factor and entropy at least `log(spectral radius) > 0`. The orbits through `L` form a compact set invariant for all
times. Return times are bounded, so by Abramov's formula and the variational principle the time-one map has positive
entropy there. The full proof is in `evidence/chemistry/chem-chaos-proof-cs9/FatManLean-1/proof.pdf`.

## How the orbits are enclosed

IEEE doubles, every operation widened outward by one ulp. Order-9 Taylor steps with Lagrange remainder in
`(ln x, ln y, z)`, mean-value form, errors carried in a moving frame (Lohner's method), a-priori enclosures from the
integral equation. Pieces on which a condition is undecided are bisected; a definite violation is refused at once.

Time: about 6 minutes on 2 cores for the certificate in `evidence/`. Tests: `python3 -I tests/test_chemistry_cs9.py`
(about a minute; add `--full` for the whole certificate).
