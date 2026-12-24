# chem-chaos-proof-cs9: CS9 is chaotic

A computer-assisted proof that `x' = -4x + xy, y' = 6y - yz/5, z' = 4x + 6y - 2z` has a compact invariant set in the
positive octant on which the time-one map has topological entropy greater than 0.077.

- `answer.json`: the certificate. Section `y = 4`; two boxes; transition matrix `[[1, 1], [1, 0]]`, spectral radius
  `(1 + sqrt 5)/2`. Format: `tools/chemistry/README.md`.
- `proof.pdf`: the proof (4 pages): from the covering relations to entropy, and how they are verified.
- `second_verifier.cpp`: a separate C++ program with hardware directed rounding that verifies the same covering
  relations (about 2 minutes). It is not needed for the proof.

Check it:

    python3 -I tools/chemistry/cs9_chaos.py evidence/chemistry/chem-chaos-proof-cs9/FatManLean-1/answer.json

Result: `accepted`, 179,864 interior and 384 edge pieces, all return times at most 6.1651.

Sources: the system and the question are from T. Plesa and J. C. Sprott, Simple chemical systems with chaos,
Chaos 36, 053135 (2026), arXiv:2601.02787. The method is that of covering relations (P. Zgliczynski and M. Gidea,
J. Differential Equations 202, 2004) with Lohner's ODE enclosures. The proof, the certificate and the programs were
written with Claude (Anthropic). They have not been reviewed by a person who works in this field.
