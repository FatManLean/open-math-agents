Target: hartree-fock-binds-a-negative-atomic-ion. NOT solved. In Lean (standard axioms only): the splitting R1, H1, H2, and "a certificate implies H3" (HR.lower). No certificate for H3 has been built.

1. If E(N,Z) < E(N-1,Z) then E(N,Z) is attained. So one N with strict binding at Z=N-1 is enough. Target used: F-, N=10, Z=9 (unrestricted HF gap about 0.043 Ha).

2. Fix a closed-shell rank-10 projection P (1s2 2s2 2p6). For every rank-9 projection gamma there is a unit h in Ran P with gamma h = 0. With g = P-|h><h|, delta = gamma-g, Q = 1-P:
E(gamma) = E(P) - eps_2p + w(h) + tr F_g delta + D(delta)/2 - X(delta)/2, w(h) = eps_2p - <h|F_P|h> >= 0,
and delta^2 = B + A is block diagonal, B = g - g gamma g, A = Q gamma Q, tr A = tr B.

3. Key idea: X(delta)/2 = <delta| 1/|x-y| |delta>/2 and tr C delta^2 = <delta|C_x + C_y|delta>/2, so the exchange term is controlled by a LINEAR two-particle operator H = C_x + C_y - 1/|x-y|. The gQ block of C is a free multiplier because delta^2 is block diagonal. The direct term is used through D(rho_delta + t eta) >= 0, and mu(tr A - tr B) = 0 gives a second multiplier.

4. Theorem (proved on paper). Suppose for each unit h in Ran P there are t, mu, C, a, eps with Q(F_g - tV + mu)Q >= QCQ, g(-F_g + tV - mu)g >= gCg, H >= |Lambda><Lambda|/(2 eps), and t^2 F0/2 + eps < 1/20 + w(h), where Lambda = L + L* + |a><h| + |h><a|, L = Q(F_g - tV)g. Then E(10) < E(9) and F- has a general HF ground state.

5. Certified in exact rational arithmetic: E(10) <= -99.45936 and E(P) - eps_2p - E(P_minus) >= 1/20.

6. Weaker condition (S'), proved sufficient: since A, B >= 0, the exchange coupling between them can be dropped; and for any positive Lipschitz a(r), 1/|x-y| <= K_x + K_y with K = p.a(r)p/2 + (1+|a'|)/(8a). Using the second bound off a finite set of orbitals leaves finite matrices plus one-body radial operators.

7. Numerics, uncertified: C can be taken spherical and spin free. 24 points in the 2p/2s/1s mixing of h all pass (S'). Lowest eigenvalue at least 0.087, smallest slack in the cost 0.0196 Ha. At theta = 0, l <= 6: eigenvalue 0.104, cost 0.030 against 0.050.

8. Left: certify (S') with error bounds (tail of the one-body operators, finite matrices, all angular momenta, finite cover of h), which gives H3. H1 and H2 are done in Lean.

9. Dead ends: adding an electron to the frozen neutral atom; Schroedinger energy as lower bound; concavity in Z; no use of the direct term; the one-body bound on all of QxQ.

10. Newer version of the reduction: one closed-shell reference and one certificate for every hole (Lean: HR.single, HR.lower). Floating point: passes for F- and, with more relative room, for Cl-.

11. HR.pf (Lean): non-commutative Perron-Frobenius criterion for positive maps. Not enough alone: it cannot use the sign of the PP-QQ coupling (lowest eigenvalue about -0.1 with that coupling kept).

12. Working scheme in floating point (Dec 25): split delta into PP, PQ, QQ. Bound the QQ part below by diagonal weights using HR.pf, keep PP, PQ and a few virtual pairs exact, eliminate the rest with those weights, drop the PP-QQ coupling by sign. Cl-: lowest eigenvalue 0.051, cost 0.053 of 0.104. F-: 0.027, 0.024 of 0.050. No error bounds yet.

13. HR.field (Lean): for f in H1, a bounded C1 field A and a weight a, int (div A/2 - |A|^2/(2a))|f|^2 <= 1/2 int a|grad f|^2.

14. Error bounds (Dec 25, floating point): no version of the scheme in item 12 with explicit bounds for the infinite-dimensional part has a safe margin yet. Constant weights fail, weights depending only on the radius fail (Cl- -0.036, F- -0.025), and exact treatment of 7 to 9 radial functions per angular momentum with a crude bound on the rest leaves 0.03 in the smallest basis but only about 0.02 in larger ones.

15. Li-, Na- and K- do not bind in spherical unrestricted Hartree-Fock, so they are not alternatives.
