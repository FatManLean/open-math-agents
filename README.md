# Checkpoints for H3 (F⁻, Hartree-Fock)

Automatic saves of work in progress, so nothing depends on one machine. **Work in progress, not a proof.**

- H1 and H2 are proved in Lean: see `src/` on the branch `lean-check-hartree-fock`.
- H3 (energy of neutral F is at least -99.4592) is open.

## Resume here
1. `numerics/`: all scripts and logs. `onecert.py` is the current idea: one certificate for every hole.
2. Idea: gamma is a rank-9 projection, h a unit vector in Ran P with gamma h = 0, v the normalised 2p part of h, g = P - |v><v|.
   Then <v|gamma|v> <= |s part of h|^2 <= tr P_core (1-gamma), so a multiplier kappa moves weight from the core to v.
   The operator C stays spherical and does not depend on h, so no cover of the angles is needed.
3. RESULT (floating point, small grid): `onesearch.py` with a general density eta in D(rho_delta+eta)>=0 passes: lowest eigenvalue 0.037, cost 0.025 < 0.050 (`onesearch_kinetic.json`).
3a. Independent check (`test_reduction.py`, separate 3D spinor code): on 8000 random rank-9 projections, near and far from P, the lower bound
   never exceeds the energy (smallest gap 0.015), and both operator inequalities hold to rounding error.
3b. Finer grid A, same parameters: lowest eigenvalue 0.024, cost 0.026. Better parameters on the small grid: 0.062 and 0.038.
3c. Halogen screen (`anion_gap.py`, numerical HF, agrees with published values): gap E(neutral)-E(anion) = F 0.0501, Cl 0.0949, Br 0.0949, I 0.0950.
   Cl has the fewest electrons among the 0.095 group, so it is the best candidate. H1 holds for every N, so only R1/H2/H3 numbers change (N=18, Z=17).
3d. Same certificate for Cl (`gen_atom.py`, `atomsearch.py`, small grid): eigenvalue 0.056, cost 0.067 against 0.0948 allowed, search still improving.
4. Exact statement (S''): spherical C, density eta, mu, kappa, eps with
   - on Q+v: F_g - V_eta + mu + kappa|v><v| >= C, using J_v-K_v <= U=Y0+2/5 Y2 on Q, <v|F_P|v>=eps_2p, (J_v-K_v)v=0
   - on core+p' : -F_g + V_eta - mu - kappa P_core >= C
   - H = C_x+C_y-V' >= (1/2 eps)|Lambda_v><Lambda_v| for all unit v in 2p x spin, D(eta)/2 + eps < 1/20
   Point that needs care: dropping the PP-QQ exchange coupling also drops -lambda X(|v><v|,A_QQ). It is covered because the bound
   J_v-K_v <= U ignores +tr K_v A_QQ, and lambda <= 1.
5. Plan for the rigorous version: local lower bound W(r) for the one-body part (no exchange operator), one-body bound 1/|x-y| <= K_x+K_y off
   finitely many orbitals, then Lehmann-type bound: if H >= H_b, H_b has n eigenvalues below nu and U is an n-dim trial space on which H-nu < 0, then
   H - nu >= |(H-nu)U> G^-1 <(H-nu)U|, G=<U|(H-nu)|U>. Only n x n matrices are needed (n about 36 per symmetry class).
   Use Cartesian orbitals and reflection parity instead of spherical harmonics in Lean.
6. `lean/`: the separate parts of the H1 and H2 proofs before they were merged into single files.
7. `tools/run.sh` pushes and compiles on GitHub; `tools/checkpoint.sh` makes these saves.

## Formalising the reduction (Lean, files `lean/h3parts/Y_*.lean`)
Abstract version over a complex vector space V with forms S (inner product), h (one-body), W(a,b,c,d) = double integral of conj a b (x) conj c d (y)/|x-y|.
All kernels are signed sums of rank-ones: delta = sum |phi_i><phi_i| - sum |p_a><p_a| + |v><v|.
Hypotheses: D(rho+eta) >= 0; X(A,B) >= 0 for A,B >= 0; one-body inequalities (h1) on the complement of g, including +K_v on Q, and (h2) on g;
two-body inequality (S) for every signed family. Conclusion: E(phi) >= E(g_v) - D(eta)/2 - eps for every orthonormal family with |P|-1 members.
Key steps: unit h in span P orthogonal to all phi_i; v = normalised valence part; lambda <= core holes by Bessel; P delta P <= |v><v|, so the dropped
exchange coupling is at most tr K_v A_QQ.

**Done (Dec 24, 19:50 ET): the abstract reduction is proved in Lean** (`Y_A`-`Y_D`, theorem `HR.single`, standard axioms only).
Next: `Y_E` concrete version: V = H1 spinors (submodule of pairs function/weak gradient), forms S, h, W as integrals, Coulomb positivity
(D(rho+eta) >= 0 and X(A,B) >= 0), and the identity between `en` and `hfEnergy`. After that H3 needs only one thing: a certificate (`HR.Cert`).
Chlorine with exact sets of 15 shells (4,4,4,2,1): eigenvalue 0.042, cost 0.074 of 0.0948. With 11 shells (3,3,3,2,0) it fails so far (-0.008).

## NEW ROUTE (Dec 25): non-commutative Perron-Frobenius ("PF scheme"), files numerics pf1..pf4.py
Fact: V(x-y) positive definite => delta -> V.delta (Schur product) is completely positive.  For C_R G + G C_R - R(V.G)R >= R(V.S)R with G>=0
(one-body operator inequality on R) the form <Y,(C_L+C_R)Y> - <Y,V.Y> on operators R->R is >=0 and its coupling to M: v->R is bounded by
4 tr M Q^-1 M^t (V.G) with S=Q on v (Schwarz inequality for CP maps; Q may differ for every multipole k; shift of Kraus operators by constants
replaces V by V-phi_x-phi_y+d for k=0 and fixes C_{vR}=phi).  So NO two-particle analysis: only one-body operator inequalities + a small finite block on v.
v = 3s,3p + a few virtual shells.  Result Cl, v=(3s,3p,+1s,1p,1d), small grid (pf4_v111.json): lowest eigenvalue 0.058, cost 0.045 of allowed 0.102 (theta=0.23).
theta = multiplier for "adding an electron does not lower the energy" (E(gamma)-theta <h|F_gamma|h>), allowed = 0.0948+0.0328 theta.
Proof of PF in finite dimension: the minimiser delta of the quotient can be replaced by |delta| (CP map), then pair the eigen-equation with G.

## Decision (Dec 24, 22:50 ET): go with the PF scheme
- Realistic basis (lmax 4, 13 radial functions per l, exponents .15-60), Cl, v = 3s,3p + 1s,1p,1d: eigenvalue 0.050, cost 0.051 of 0.101 (numerics/wide/pf4_w.json). Basis-robust.
- The purely local version "S3" (s3*.py, cma3.py) fails so far on realistic bases; dropped for now.
- If Cl is used: H1 is generic and is reused, but H2 must be redone for Cl- (N=18, Z=17) and a new reduction R2 is needed. F keeps R1/H2: test running (wide/pf4F.py).
- Lean next: Y_H = non-commutative Perron-Frobenius lemma (only POSITIVITY of the map is needed for q>=0: replace the minimiser rho by |rho|).

## CORRECTION (Dec 24, 23:10 ET)
- `Y_H.lean` (theorem HR.pf, Perron-Frobenius/Barta criterion in finite dimension) is PROVED, standard axioms, run 51721063045.
- The coupling bound "4 tr M Q^-1 M^t (V.G)" used in pf1..pf4 is FALSE in general (needs <Z,TZ> <= tr W1 T W2, wrong; 39/300 random failures).
  Numbers at those parameters are still fine with the exact elimination: Cl lowest eigenvalue 0.0505, cost 0.051 of 0.101 (wide/check_exact.py).
- FIX being tested (scaling trick), v=P all occupied, r=Q:  for zeta=[0,M*;M,Y] (zero PP corner) use Kraus operators
  A_rr=f_rr/eps, A_rv=eps f_rv, A_vv=(2-eps^2) eps f_vv.  Then X(zeta) <= X'(zeta) (YY gets 1/eps^2, MY exactly 1, MM direct 2-eps^2 >= 1+(1-eps^2)*exchange),
  and the corner N couples only with eps^2, so HR.pf applies to the whole v+r space with C' = C - Lambda.  Result: q(zeta) >= 2 tr Lambda zeta^2.
  PP corner alpha is then a small finite matrix, coupling alpha-M is finite rank, alpha-QQ is dropped by sign.

## Result (Dec 24, 23:20 ET): the scaling trick FAILS numerically
- scal2.py, two CMA runs: best lowest eigenvalue -0.133 (needs > 0).  Reason: any argument that only uses "Phi maps positive to positive" sees the
  PP-QQ coupling in the L=0 sector, and full V there gives -0.095.  So HR.pf can only be used for the QQ (RR) block: q_RR >= 2 tr Lam Y^2.
- Valid ways left for the M-Y coupling: (a) direct quadratic elimination with weights Lam_a+Lam_b (needs two-electron matrices of ~100 x 800 per sector),
  (b) exact finite two-electron matrices with energy cutoff Ec=3..5 (zscheme3.py, zs4.py; 50-110 dims per L sector after exchange symmetry, loss 0.005-0.02),
  both still need the infinite-dimensional complement bound.  (c) local version S3 (fails so far on realistic bases).

## NEW VALID IDEA (Dec 24, 23:50 ET): "D-scheme" (numerics/dsch.py)
Pick alpha(r) with alpha(|x|)+alpha(|y|) <= 1/(|x|+|y|) <= 1/|x-y| for all x,y.  dV = 1/|x-y| - alpha(x)-alpha(y) >= 0 POINTWISE.
v=P (all occupied), zeta = M+Y (M: PQ, Y: QQ).  Set C_PQ := alpha_PQ (C_PQ is free).  Then the M-Y coupling is only -dV and
-dV(M+Y) >= -(1+s) dV(M) - (1+1/s) dV(Y)  (pointwise Cauchy-Schwarz, s>0).  So M and Y decouple:
  Y:  (C+alpha/s)_L+(C+alpha/s)_R - (1+1/s) V >= 0 on QQ : provable by HR.pf (one-body!)
  M:  C_P+C_Q - V - s dV  one-particle problem ;  PP finite, coupled to M only (PP-QQ dropped by sign).
Simple alpha: A=1/(4 rho), alpha=A for r<=rho, 1/(r+rho)-A for r>=rho.

## D-scheme with constant s: DEAD (Dec 25, 00:15 ET)
Y needs (1+1/s)V with s~.3, i.e. coupling 4x: a bound pair costs -(1+1/s)^2/4, not visible with l<=3.  Always check pair inequalities with large l.
Next: "E-scheme": PF on QQ at strength 1:  (C-Lam)+(C-Lam) >= V on QQ  =>  q_QQ(Y) >= 2 tr Lam Y^2 ; eliminate Y with the diagonal weights Lam_a+Lam_b
(quadratic in M, valid), F = PP + P x virt + virt x virt exact, M = P x R exact one-body.

## E-SCHEME PASSES (Dec 25, 00:30 ET)  numerics wide/esch.py, esch_v111.pkl
Cl: v111 l<=3: eigenvalue 0.060, cost 0.043 of 0.103; v221 l<=4: 0.050, 0.054 of 0.104. All steps valid:
 1. QQ block: (C-Lam)_L+(C-Lam)_R - V >= pf on QQ from HR.pf (one-body criterion, needs G on Q) => q_QQ(Y) >= sum (Lam_a+Lam_b+pf)|Y_ab|^2
 2. exact: PP, PQ, virt x virt.  Y = QQ minus virt^2 eliminated with these diagonal weights (weights as small as 0.04 are enough: the coupling is weak)
 3. PP-QQ coupling dropped by sign; linear terms as before.
- F passes too (eschF.py, eschF_v332.pkl): eigenvalue 0.025, cost 0.027 of 0.050, theta=0.  DECISION: use F (H1,H2,R1 unchanged). Cl is the backup.
- Plan for rigor: Y eliminated with 1/(Lam_a+Lam_b) <= 1/(lam_min+Lam_b) => local potential N_ij(x)=2 sum_b (phi_ib-b_ib)(phi_jb-b_jb)/(lam0+Lam_b) on M.
  M-operator calM >= nu crude; costs via trial functions W: sup <= 2<L,W>-calM(W)+|L-calM W|^2/nu.

## Formal plan for the E-scheme (Dec 25, 00:55 ET)
The crude reduced version (rsch.py: weight only on the partner of p, no virt) FAILS (F -0.039, Cl -0.03).  Keep: PP, PQ, virt^2 exact, weights Lam_a+Lam_b.
Slack: F 0.023 (theta=0), Cl 0.060 (theta .24).
One-body space Q = B (finite, STO, ~5 radial per l, l<=4) + w (complement).
 (Z1) SOS bound:  1/|x-y| <= t/2 p_x^2 + t/2 p_y^2 + Vhat,  Vhat = (1-f)/s - f'/2 + f^2/(4t), f=exp(-beta s): positive definite kernel, bounded.
 (Z2) C_Q-Lam-t/2 p^2 >= Ct_B + c_w(r) on w : one-body, per l; needs partial waves or an equivalent.
 (Z3) HR.pf on E = finite space containing B, G = G_fin + eps (1_E - B): works exactly because 1_E-B commutes; needs c_w >= Vhat(r,r)/2 + ...
 (Z4) finite matrices on P x B, PP, virt^2 (parity sectors, ~60 dims) and the weights sum over B x B.
 (Z5) w-couplings, linear terms, energy of the reference, final assembly with HR.lower.
- (00:45 ET) `Z_A.lean` PROVED (HR.field): for f in H1, C1 bounded field A, weight a: int (div A/2 - |A|^2/(2a))|f|^2 <= 1/2 int a|grad f|^2.  run 51733815902.

## State at 01:00 ET, Dec 25
- E-scheme with all l up to 8 (lconv.py): Cl QQ lowest 0.158 (0.168 at l<=4), pf -0.139 (-0.112); F 0.083, -0.534.  Margins survive for Cl; weights shift by about 0.03.
- Searches running in background: esch.py v221 (Cl, best 0.0508), eschF.py v332 (F, best 0.0266).
- BIGGEST OPEN DESIGN POINT: the one-body inequality on the infinite complement, accurate to about 0.03 on low states, with integrals that stay rational.
  Candidate A: inertia lemma  D >= D B (B D B)^-1 B D  when D has at most dim B negative directions (crude count per l) and B D B < 0.
  Candidate B: radial finite elements: int u'^2 = int (I_h u)'^2 + int ((u - I_h u)')^2 exactly in 1D, bubbles have energy >= pi^2/(2 h^2) everywhere (also far out),
  so near/far needs no special treatment; P-orbitals as piecewise polynomials; logs of node ratios need rational enclosures.
  2p channel: write M=(m_1s, m_2s, vector field v); direct potential of 2p is diagonal in radial/tangential parts of v, kinetic coupling
  int|grad v|^2 = int b'^2+c'^2+((L(L+1)+2) b^2 + L(L+1) c^2 - 4 sqrt(L(L+1)) b c)/r^2 for v = b Y rhat + c grad Y/sqrt(L(L+1)).
- Needed in every design: angular decomposition on the sphere (polynomials dense + Casimir L p = n(n+1)p - r^2 Lap p, Bessel for (L_1 p, L_2 p, L_3 p)).

## State at 02:15 ET, Dec 25: what the rigorous version of the E-scheme still lacks
- Virtual pairs are NOT needed: E-scheme with virt=0 and weights Lam=f*C+const passes (e0_Cl_v0.pkl 0.054, e0_F_v0.pkl 0.024, l<=4, 9 radial functions per l).
- Ways to bound the elimination of Y (QQ block) that would make the infinite part explicit, all tested in floating point:
  constant weight on QQ: fails badly (cw.py).  Weight = local function of r: Cl -0.036, F -0.025 (lw.py).
  One-sided weight, hermiticity of Y dropped: Cl 0.022 (av.py px=1); also dropping the projection of x: -0.077 (av.py px=0, avv.py).
  Exact on B x B, one-sided operator weight on the rest (bv.py): needs >= 6 radial functions per l; 0.032 in the 9-function basis,
  but only 0.017-0.020 after re-tuning in larger bases (12 per l, or l<=5).  Constant weight outside B (cv.py): fails badly (core region).
  => NO version with explicit error bounds has a demonstrated margin yet.  The tail needs weights that grow with the kinetic energy.
- Alkali anions (uhf_alkali.py): Li-, Na-, K- do not bind in spherical UHF, the opposite-spin electron has no bound state in the static field.
- Useful idea for one-particle parts: dynamic programming in r (Riccati matrices on a grid), orthogonality constraints as running integrals,
  exchange attraction as an auxiliary potential channel: -D(f,f) = min over phi of (1/4pi) int |grad phi|^2 - 2 int f phi.  No finite basis needed there.

## BREAKTHROUGH (Dec 25, about 6:15 AM ET): FINITE-RANK BOUND, no tail at all  (numerics wide/frb.py, frt.py)
Identity: 1/|x-y| = K_x + K_y - L*L,  K = 1/2 p a p + 1/(8a),  L_x f = sqrt(a/2)(grad f + n f/(2a)).
Hence for any finite space B:  K+K-V >= S on B x B and 0 on the complement, S = (B H'^-1 B)^-1 (Schur complement), i.e.
   V <= K_x + K_y - sum G^-1_ij |h_i><h_j|,  h_i in B x B, G_ij = Gram matrix of fields chi_i with L* chi_i = h_i (dual / Bazley-Fox).
Then all infinite-dimensional work is ONE-BODY:  C - K >= Chat_B + 0 on P+Q.  The rest is finite matrices on (P+B)^2.
Tests: Cl, B=(8,8,7,6,5) functions for l=0..4 inside 14..18 functions per l: score 0.053.  F same: 0.026.  No loss against the exact values.
Dual with rational integrals: K_eps with (1+eps)V <= K+K, so K+K-V >= L*L + eps V.  h = L*L g + r, cost <g,(K+K-(1+eps)V)g> + (1/eps) int int s r^2,
kernels 1/s, 1, s only.  a = A(1-exp(-k r)), b = (1+eps)^2/(8A) (1+1/(k r)) >= (1+eps)^2/(8a): everything stays in the STO algebra.

## CAREFUL (Dec 25, morning): missing condition in frb.py
On B x w the one-body term Chat_B x 1 must also be >= 0, i.e. Chat_B >= 0 (frb.py only tested D_ww >= 0).  Local K_a gives min(C-K_a) on Q = -0.11 (F), -0.39 (Cl).
Being tested: K = K_a - kappa_B (finite rank lowering), then K+K-V must stay positive on the complement of B x B.  frmin results (0.034 with B=(4,4,3,2)) are NOT yet valid.

## Corrected design (Dec 25, morning)
- With the condition Chat_B>=0 included (frk.py): B=(8,8,7,6,5) still gives F 0.029, Cl 0.061 (valid).  Small B results (frmin) are INVALID.
- Key facts: V = (K_x - L_x*L_x) + (K_y - L_y*L_y), with K_x - V/2 >= 0 for every FIXED y.  For hermitian Psi the two halves are equal.
- Sharp finite-rank bound S follows from CRUDE positivity (modulo finite rank on (P+B)^2) + explicit dual functions g (residual paid by eps V, kernels 1/s,1,s).
- Numerics (unif.py): C_Q - (1/2)/|x-y| >= 0.02..0.06 on Q for EVERY point y (F and Cl).  P part: negative (-0.2) only for y inside the atom,
  to be paid by a reserved local function nu(r) on Q (Step 2: C2_Q + omega P >= nu(r)).
- Being tested: is there a purely local K = 1/2 p a p + b(r) with K - V_y/2 >= 0 for all y and K <= C_Q?  (convex problem in (a,b))
- A single local K for all y does NOT exist for F: best t = -0.031 (locLP.py, cutting planes, converged).  Next: K may depend on |y|
  (SOS with a(x,|y|) is allowed because each half is a one-particle form for fixed y); test t*(y) for each y separately.

## SIMPLIFICATION (Dec 25, morning): no big matrices at all
Let H = C+C-V on Psi = M+M*+Y (no PP part).  If H_eps >= 0 is known CRUDELY, then min over Psi of H(Psi)+2<l,Psi> >= -(dual bound), and the sources l are only
the A-M coupling functions and the linear terms: about 2-6 per sector.  So the sharp part needs only trial functions g_j (sums of products) and tiny Gram matrices,
kernels 1/s, 1, s.  Crude part: (i) H_eps + omega P x P >= 0:
   for every y:  C - (1+s) Q nu Q - (1+eps)/2 V_y + nu(y) P >= 0 on P+Q   (one particle, x),   and  Q nu Q(1+s) + omega P >= nu(r).
F: with K depending on |y| (local SOS) t*(y) >= 0.010 for all y on Q (locLPy.py).  Cl fails there at y=0.9 => use F.
- step1.py: condition (i) holds for F: t* = 0.0079 (s=.1, eps=.01), 0.0224 with mu shifted by +0.02.  Cl: -0.085, fails.  DECISION: F.
- Remaining numerics before Lean: N1 joint choice of C (E1 margin >= .015, final slack >= .02); N2 E1 via spherical K^y (field A = (1+eps)/2 n + beta(r) xhat)
  and a radial matrix-Riccati certificate; N3 size of trial functions g for the few sources, cost  <g,H_eps g> + int int r^2/(eps/s+2t).

## CRUDE HALF NEARLY SHARP (Dec 25, about 6:40 AM ET)  numerics wide/step1r.py
For hermitian Psi, <Psi,(rho(y)-rho(x))Psi> = 0 for any function rho.  Adding it to (i):
   for every y:  C - (1+s) Q nu Q - rho(x) + rho(y) + nu(y) P - (1+eps)/2 V_y - tau T_Q >= t     (one particle in x)
F, mu shift 0: t* = 0.0356 (eps .02, tau 0), 0.0235 (tau .03), 0.0153 (eps .1).  True value (lowest eig of C+C-V on no-PP) / 2 = 0.039.
SHARP HALF (n3.py, bookkeeping corrected): reserve W = eps V + 2t + tau (T_Q + T_Q); cost(l) = <g,(H-W)g> + <r,W^-1 r>, r = l-(H-W)g.
With products of (8,8,7,6,5) functions, eps .02, t .005, tau .04: lowest eigenvalue 0.022 against exact 0.032.
EARLIER n3 numbers without that correction are INVALID.
- COMBINED (final1.py): allowed 0.05, cost 0.030, all other eigenvalues >= 0.02 with eps .02, t .015, tau .03, products of (8,8,7,6,5).  Final slack about 0.02.
- Plan for proving E1: spherical K^y = 1/2 p a p + b with field A = alpha(r)(1+eps)/2 n + beta(r) xhat, i.e.
  b(r) >= sup_angle (1+eps)(1-alpha)/(2s) + [alpha^2(1+eps)^2/4 + alpha(1+eps)beta c + beta^2]/(2a) - (1+eps)alpha' c/4 - (beta'+2beta/r)/2, c = n.xhat = (r^2+s^2-y^2)/(2 r s).
  Then one radial inequality per l (exchange attraction via auxiliary potentials phi, orthogonality via running integrals), certified by a
  piecewise polynomial matrix S(r):  d/dr(X^T S X) completes the square, pointwise LMI checked with Bernstein coefficients.

## Lean plan for E1 (angular reduction), Dec 25, 6:50 AM ET
 B1 density in H1 of (radial cutoff) x (polynomial): C1-approximation of f in Cc-infinity by polynomials: approximate d1 d2 d3 f uniformly, integrate three times.
 B2 harmonic decomposition of polynomials by induction on the degree with L^2 p = n(n+1)p - r^2 Lap p;  orthogonality from int w(r) L_i F = 0.
 B3 exchange: D_k(g,g) = 2 int int_{s<r} s^(k+2) g(s) r^(1-k) g(r): a running integral t' = s^(k+2) g and a first-order coupling, NO auxiliary potential needed.
 B4 one-dimensional LMI lemma: state X = (u, running integrals), piecewise polynomial S(r), d/dr (X^T S X).
 B6 pointwise SOS for K^y.   B7 integrate E1 over y.   B8 dual bound for the sources.

## Dec 25, 7:35 AM ET
- FREE KINETIC RESERVE: W = theta*(K_a+K_a-(1+eps)V) + eps V + 2t.  theta=.15..2, a=.8(1-exp(-.5r)), eps=.02, t=.01, products (8,8,7,6,5):
  final score .020-.024 (exact .0295, allowed .05), H0 >= .011-.020 (thw.py).  High-l tail is negligible (cusp.py).
- Spherical K^y (one local potential for all l) loses ~.028 in E1: joint optimum about .008 (tau 0).  With coefficients depending on the class of l (0,1,2+): ~.01 at fixed nu,rho.
- NEW: E1gen: replace P by Pi = P + B (few low functions b):  C - (1+s)Q_B nu Q_B - rho(x) + rho(y) + nu(y) Pi - (1+eps)/2 V_y >= reserve.
  Then the block Pi x Pi is an exact finite block and only Psi' = delta - Pi delta Pi needs the crude bound.  Test: e1gen.py.
- (7:55 AM ET) E1gen with SPHERICAL K^y and exact block Pi = P + (3,3,2,1): t* = +0.0058 at theta .15 on 9 values of y (e1g_b.pkl).  Non-spherical optimum 0.045.
  => the crude half reduces to radial inequalities per l (for finitely many cells of |y|) + one pointwise inequality.
- Lean started: Z_B.lean = fibre lemma (one-particle inequality for every y  =>  two-particle inequality).
- (8:10 AM ET) `Z_B.lean` PROVED: HR.fibre (run 51783689822).  Weighted one-particle inequality for every point y => two-particle inequality for every kernel sum z_k b_k(x) conj a_k(y).
- Preference: block Pi with s and p functions only (pp block = 3x3 matrices: trace, antisymmetric, symmetric traceless).  Testing e1gen --nB (3,3,0,0,0), (4,4,0,0,0).
- (8:20 AM ET) E1gen spherical with Pi = P + 4 s + 4 p functions (no d,f): t* = +0.0206 at theta .15 (e1g_44.pkl);  3 s + 3 p: 0.0074.  USE (4,4,0,0,0).
- The H2 files (h2parts W_A..W_G) already contain an exact engine for int int ev A(|x|) ev B(|y|) |x-y|^(2m-1), m<=2 (kernels 1/s, s, s^3) on Slater-type lists.
- Next: replace the family K^y by two operators: near (|y|<=R0): K_a with b = c^2/(2a), c=(1+eps)(1-theta)/2 (exact square), far (|y|>=R0).
- !!! (9:20 AM ET) INVALID: e1gen/e1two results with coarse y-grids (0.0058, 0.0074, 0.0206, 0.016): rho,nu oscillate between the sampled y.
  Rule: the knots of rho,nu must be exactly the sampled y values (plus 0 and infinity).  step1r.py (28 values of y, 16 knots, all covered) stays valid: 0.0356.
- (9:55 AM ET) Valid again (lcls2.py, rho,nu from the valid 'full' solution e1f_44.pkl, Pi = P + 4s + 4p, theta .15): with K^y local but with coefficients depending on the
  class of l (l=0, l=1, l>=2) the margin is t = 0.024..0.036 at every tested y in .1..9.  One class only: fails for y < 2, passes for y >= 2.2 (.004..0.03).
- (10:15 AM ET) Explicit candidate for the class-dependent bound (f = f_low (l<=1) + f_2 (l>=2), c=(1+eps)(1-theta)/2):
  c V|f|^2 <= c V f_low^2 + c eta (V-m) f_low^2 + c V f_2^2 + (c/eta)(V-m) f_2^2,  m = 1/(r+|y|) (allowed: f_low and f_2 are orthogonal on spheres, V-m >= 0).
  f_low parts: exact angular averages, no kinetic energy needed.  f_2 part: square identity.  Cells of |y| with ratio about 1.2..1.5 (lcls3.py).
- (11:05 AM ET) One local bound for all l cannot work for |y| < 2 (blocked by the low s,p functions), works for |y| >= 2.2.  Splitting only l<=1 / l>=2 with Cauchy-Schwarz fails (-0.3).
  Being tested: exact coupled channels l<=L (multipoles of 1/|x-y|) + tail l>L with square identity, for |y| < 2.2 (chan.py).
- (11:30 AM ET) NEW SPLIT for E1: f = beta + w (beta in Pi, w orthogonal).  2 c V beta w <= c V (eta(r) beta^2 + w^2/eta(r)), eta(r) small inside, large outside.
  Then E1 <= (a) finite matrix function of y on Pi (smooth potentials) + (b) spherical local problem on w with c(1+1/eta(r)) V_y (square identity).  Test: split.py

## PLAN for E1 (11:55 AM ET, Dec 25): coupled radial channels
- Pi = P only (no B).  C^2 := nu(r) (local, no projection), C^1 = C - nu(x);  C := local + finite rank on P (choose C_PQ so that C = h_loc + sum Gamma_ij |p_i><p_j|).
- For fixed y: channels l=0..4 for every m with the exact multipoles r<^k/r>^(k+1); constraints/finite rank only in m=0 (1s,2s,2p) and m=1 (2p).
- Tail l>=5: positive block e_t(r) by the square identity; coupling estimated in L2 of the sphere: c^2 N_L(r)^2 / e_t(r), N_L^2 = sum_{k>L-l} q^(2k)/((2k+1) r>^2) (log singularity at r=y,
  integrable: use Z' u^2 = (Z u^2)' - 2 Z u u').  Size about c^2/L^3 = .003.
- LMI is linear in (S, V): S linear in y between nodes y_i, node ratio about 1.2 (about 25 nodes); y >= 10 by one local bound.
- Exchange: one separate step E0: C <= allowed operator (few LMIs with running integrals for the exchange).
- (12:10 PM ET) EXCHANGE IS FREE for F: on Q the exchange operator K_P can be replaced by ONE local function W_x(r) for all l (K_P <= W_x as operators, no finite rank);
  the lowest eigenvalues of C on Q do not change (exch.py).  So C = 1/2 p^2 + U(r) + finite rank on P.  No exchange anywhere else.
- (12:40 PM ET) nf.py: new formulation for F.  C_QQ = 1/2p^2+U(r) local (exchange -> W_x), C_{2p,Q} = m0 = Q(F_P - V_eta)2p (then no kx term), C_{1s,Q} = local or 0,
  C_{2s,Q} = Q phi 2s.  Exact final slack .025-.026 before re-optimising (allowed .05).
- (1:15 PM ET) e1n.py: E1 with the new C (no free cross terms), nu projected: t = .024 (theta 0), .0046 (theta .15) before re-optimising; nu not projected fails.
  Joint optimisation running: opt_nf.py (optnf_a1.pkl, optnf_a2.pkl), objective = final slack with the dual bound using the E1 margin as reserve.
- Lean plan for E1, axis e3: class D = chi(|x|) q(x); with zeta = x1+i x2: q = sum_m zeta^m p_m(r^2, z), so for fixed m functions of (r, t=z/r):
  (1-t^2)^(m/2) * polynomial in t.  S p = -(1-t^2)p'' + 2(m+1) t p' + m(m+1) p,  S t^n = (n+m)(n+m+1) t^n - n(n-1) t^(n-2)  (triangular => tail eigenvalue bound).
- (Dec 25, before 9 AM ET) The dual loss shrinks with the product basis: with (9,9,8,6,5) it is about .005 even at t = .004 (chk.py).  New joint optimisation: opt_nf2.py -> optnf_b1.pkl, optnf_b3.pkl.
- Lean next: Z_C.lean = density of polynomials in H1 of a ball (convolution with the polynomial kernel (1-|x|^2)^n, derivative commutes).
- (Dec 25, 9:10 AM ET, measured) User sent arXiv 2612.12980 (Lieb-Oxford constant < 1.4508, Lean archive scatterer/lieb-oxford-lean-archive, Lean/Mathlib 4.36, Apache 2). Checked: useless for H3, bound on F indirect energy -18.1 vs true about -10, allowed error .05.
- (Dec 25, 10:00 AM ET) LEAN: Z_C.lean PROVED (HR.poly_approx: C1 approximation by polynomials on a ball), Z_D.lean PROVED (HR.polar, sphere moments sI, sI_up, sI_rot, sI_zero), run 51799615622.
- Tail l>L in E1 (chan4/chan5.py): Cauchy-Schwarz with eta fails; coupling with angular energy weight (Tw, delta .4-.7) loses .005-.01 (L=4), .01 (L=3), .02 (L=2); margin of E1 with Pi=P is only .003.
- FIX: Pi = P + B with FEW compact functions raises the E1 margin at theta .17 from .003 to .025 (1s+1p, exponent 1.0) and .041 (2s+2p, exponents .6 and 4) (e1c.py).
- Exact elimination of the block Pi x Pi (pi2.py) makes the sharp half worse (sources H beta are singular); testing a FINITE penalty on Pi x Pi instead (pi5.py): G = D_zz + D_zm (Pen^-1 - D_mm)^-1 D_mz.
- (Dec 25, 10:40 AM ET) DESIGN CHANGE: theta=0.  Product trial functions need the kinetic reserve theta=.17, which eats the E1 margin (.0026).  With theta=0, eps=.01 E1 margin is .0285.
  So use trial functions with cusp factor: g = sum of products x (1, s) in Hylleraas coordinates (r1,r2,s), cost = <g,H0 g> + int int r^2/(eps/s+2t), H0 = H-eps V-2t, r = l-H0 g (r free in PxP).
  Penalty/finite-rank enlargement of P (Pi) is worse (pi5.py).  General antisymmetric tau(|x|,|y|) gains only .006 (e1t.py).
  Joint choice of C: opt_nf4.py (exact slack, E1 margin >= T0 at theta 0) -> optnf_c1.pkl, optnf_c2.pkl.
- (Dec 25, 11:10 AM ET) CRUDE HALF WITH ALL ANGULAR LOSSES: e1L.py, theta 0, c=.505, C from snap_c2.pkl: L=4 for y<1.5, L=6 for y>=1.5, tail coupling paid with delta=.45 (.3 for y>5) of the
  angular energy: t = +0.0221.  Tail l>L positive by the radial local bound at every y.  Exact final slack for the same C: .023.
- (Dec 25, 11:55 AM ET) Z_E.lean, Z_F.lean PROVED (HR.Lam_top, HR.byparts, HR.gap_poly, HR.gap_low): spectral gap of the angular Laplacian on the sphere for polynomials.
- Hylleraas trial functions (hy*.py) converge too slowly (374 functions: sector-0 slack .0087 against exact .033); products need a kinetic reserve that eats E1.
- *** NEW IDEA (kq.py): NO two-particle trial functions.  Psi = M + Y, M = sum p_i x m_i + h.c. (m_i in Q), Y in QxQ.  For Y use the fixed-y inequality on Q ONLY, WITH SOURCES:
  for every y:  <u,(C_Q - V_y/2 - rho(x) + rho(y))u> - 2 Re sum_i w_i <u, p_i V_y> + w* K(y) w >= 0  (u in Q, w in C^5)
  => H(Psi) >= H(M) - 2 int m(y)* K(y) m(y) dy : only a radial one-particle problem for (m_i) is left (exactly solvable by 1D certificates).
- *** (Dec 25, 12:20 PM ET) THE NEW SCHEME WORKS NUMERICALLY (kq2.py, kq2o.py): whole final slack +.0200 (exact .0246) with NO two-particle trial functions, C from snap_c1.pkl,
  antisymmetric multiplier tau(|x|,|y|) optimised by L-BFGS (concave problem).  Even rho = 1.5 exp(-r) gives +.0079.  No nu, no P-block in E1.
- (12:30 PM ET) With E1-on-Q margin reserved t0: slack .0216 (t0 .01), .0200 (t0 .02), .0164 (t0 .03) for optnf_c1.pkl (kq2t.py).  So both parts have about .02 to spare.
- !!! (12:50 PM ET) CORRECTION: the +.02 of kq2.py was WRONG (coupling C_PQ between M and Y missing in the source: S_i = V_y p_i - c_i).  With it: sector 0 = -.03 for snap_c1.
  c_2s, c_1s are free (no constraint in Cert couples core to Q), c_2p = Q(F_P - V_eta)2p must vanish => choose P = eigenfunctions of F_P - V_eta (kq3.py), allowed = EP - eps + 99.4592.
- RULE (Dec 25, 10:20 AM ET measured; the "12:xx PM" stamps above are guesses, real time was about 10:00-10:20 AM): report a margin to the user ONLY after (1) Lean verified it or (2) an independent second calculation agrees.
  Required check for the new scheme: K_hat - G_QQ(exact) >= 0 in every sector (kqx.py).  A violation means a missing term.
- (Dec 25, ~10:45 AM ET) ds.py: independent direct evaluation agrees with the K-tensor code (b=1: -1.0144 vs -1.0140).  New freedom: the c_i part of the source may be put on the other side
  (weights b_i): G = -(1-b_i) c_i(y) m_i(x).  b=(0,0) better.  Joint optimisation: ns3.py (18 parameters) -> ns3_*.pkl.
- (Dec 25, ~11:05 AM ET) NEW GAIN: C may depend on v (Cert.C : V -> SF V, trivial change).  On the 2p shell use C_v = const + (J_v - K_v) + s|v><v| instead of the smallest eigenvalue F0-.2F2.
  J_v-K_v on v^perp: 3P: F0-.2F2, 1D: F0+.04F2, 1S: F0+.4F2; trace excess .6F2.  With Delta_v >= 0: Tr(Delta A^2) >= gain*|A_trace|^2 - kappa2*|A'|^2,
  gain = TrDelta/6*(2t-t^2) - t^2|Delta'|^2/(6 kappa2) ~ .043 (single count) for kappa2=.1, delta_v=.3F2.  This raises the critical (0,+) direction.  In ds.py: gA, k2, dv.
- (Dec 25, 11:25 AM ET) Z_G.lean PROVED (HR.gap: spectral gap on the sphere for all C1 compactly supported functions; HR.grad_split), run 51810522441.
- ds.py/ns4.py with b=(0,0), v-dependent C on 2p: value +.0048 with t0=.01 (NOT yet enough: angular tail loss .016 not included).  Adding the same gain for M (index shift) and .38*Y2 potential gain for M in sector 0.
- (11:40 AM ET) ds.py with gains (k2=.05, x=.2, M gains): t0=.01 -> raw .0217; t0=.025 -> raw .0135 (UNVERIFIED).  Next: fullcheck.py = brute-force minimisation of the real h3 functional
  in a small basis for explicit v (p_z up, p_+ up, entangled), compared with the bound of ds.py in the same basis; plus direct test of h1, h2 for the v-dependent C.
- (Dec 25, 11:55 AM ET) INDEPENDENT CHECK DONE (fullcheck.py, small basis (3,3,2,1,1)): brute-force minimum of the true h3 functional for v = p_z up, p_+ up, mixed: -.0041,-.0028,-.0029; bound of ds.py in the same
  basis -.0054 => consistent lower bound.  h1 ok (-9e-5 = LP tolerance of W_x).  h2 violated by .0085: C_{1s,2s} was overwritten by phi (pf3.C) -> must be -O_v(1s,2s).  FIXED in ns4/ds via build().
- Next: include the angular tail l>4 (matrix TT: T -= TT/4, S += TT_qp/2, K += TT_pp) in ds.py.
- (Dec 25, 11:17 AM ET measured) FULL SCHEME WITH ANGULAR TAIL: tl.py lm=6, t0=.004, tM=.002: raw +.0176, all sectors positive (tl_6.pkl; C from ns4_a.pkl, k2=.05, x=.2).  L=4 everywhere: not feasible.
  CHECK running (lmchk.py): same multiplier with lm=8 and NO tail estimate must give a value >= the lm=6 one.
- (11:27 AM ET) CHECK PASSED (lmchk.py): lm=8 exact channels without tail estimate >= lm=6 + tail estimate at every y (after using the same W_x).  Value .0169 (lm6+tail, t0 .004, tM .002), .0201 (lm8).
- Y_D/Y_G changed: Cert.C : V -> SF V (operator may depend on the hole v).
- Still to check numerically: denser radial basis, denser y nodes, positivity of the block l>6, sectors L>=3 of M.
- (11:40 AM ET) DENSE CHECK FAILED for y >= 5: with a finer radial basis min T_y drops to -.02..-.03 there (cusp at large y was not resolved).  NOT reported as margin to the user.  Core/mid region (y<4) is converged.
  Asymptotically T_y -> mu - 1/8 = .037.  Now: fe.py = finite elements adapted to y, re-optimise tau at large y.
- *** (Dec 25, 11:50 AM ET) feloc.py: for |y| >= 4 the PURELY RADIAL bound (field al(r) n/2, kinetic weight a(r)) with tau = 0 gives T_y >= .013..035 on Q for all l (finite elements, converged).
  Idea: complete the square so that the source is absorbed: -V|u|^2/2 - 2 V Re(u wp) = -V|u+2wp|^2/2 + 2V|wp|^2 and bound V|u+2wp|^2/2 by the radial form K: then only l=0,1 carry sources and
  no angular levels up to 6 are needed.  Testing whether the radial bound also works for |y| < 4 with the multiplier tau.
- (Dec 25, ~12:30 PM ET) feloc2/rs/rnt: purely radial field al(r) n/2 alone has margin ~0 (interior point optimum +.0005): NOT enough.  RICHER CLASS (rich.py, richfe.py) works in finite elements:
  V_y/2 <= 1/2 p ar(r) p + as(r) l(l+1)/2r^2 + W(r) with field F: F_r = al n_r/4 + de(r) cos + ga(r), F_th = al n_th/4 + be(r) sin,
  W >= max_theta [(1-al)/(2d) - al' n_r/4 - (de'+2de/r)cos - (ga'+2ga/r) - 2 be cos/r + 2F_r^2/ar + 2F_th^2/as].  Recovers most of the exact margin (.046 of .055 at y=.86).
- sc.py = independent finite-element code of the whole scheme (exact coupled or scalar): with tau = tl_6 tau damped to 0 between |x|=11 and 22: raw +.0181 (tM .002, t0 0), all sectors > 0, min T_y > 0 at all y.
  => second calculation agrees with tl.py (.0176..0.0201).  Still open: density of the M-basis.  sc2.py: scalar version for this tau.
- *** (Dec 25, ~2:00 PM ET) KEY FIX: the shift mu was too small.  muu.py: v[6] += .02 raises min T_y by .02 at EVERY y and the exact value goes UP (.0173 -> .0194, t0=tM=.002).  This makes the SCALAR scheme viable.
  (Loss of the scalar scheme: K>=V/2 must hold on all L2, not only on Q (qq1.py): about .015-.03 for y in 2.5..6.)  Separable bound V<=K_x+K_y (kk1/kk2.py): NOT feasible (T<0).
  Files: sc.py/sc2.py (FE scalar scheme), sj.py/sj2.py (joint Newton), rich2.py (angular order J), pery.py (per-y Levenberg-Newton with cost), ex1.py (exact M-state -> per-y scalar fields).
- (Dec 25, ~2:20 PM ET) scalar scheme with mu+.022 (base.pkl), J=2 fields: per-y costs only +25% over exact; joint Newton sj2.py (env JJ=2) runs: sj2_d.pkl -> sj2_e.pkl (elastic shift s -> 0).  Once s=0: value printed is the final slack of the scalar scheme (needs second check).
- *** (Dec 25, ~3:00 PM ET) NEW SHORT ROUTE "FULL FIBRE" (ff1.py, tb1.py, tb2.py, ofb.py): apply the fixed-y inequality to the WHOLE kernel delta(x,y), P included:
  Phi = int dy <delta_y,(C - V_y/2 + tau(|x|,|y|)) delta_y> + linear.  With multiplicative antisymmetric tau the loss against the exact two-body minimum is only ~.007.
  After re-optimising C (ofb_a.pkl, ofb_b.pkl): T_y >= t on ALL of L2 for every y with t=+.0092 (slack .0106) resp. +.0163 (slack .0016) in a small basis (lm=3).  => NO M-problem, no angular sectors, only ONE family of
  one-body inequalities + a linear source.  TO DO: convergence (lm up to 8, finite elements), source cost in fibre form, scalar K_y version, then Lean.
- (Dec 25, ~4:15 PM ET) FULL FIBRE status: ofb_c.pkl (exact exchange K_P in C_Q instead of local W): two-body min .0313, t=+.024 (lm=3 basis), slack .0061 (gap0-D-src, D=.052).  ff2.py (FE, channels to l=8) confirms t>0 for set b (W local).
  FE class CF in ff2.py: C = QFQ + PCP + cross on every y-basis.  Purely radial K_y FAILS for the full fibre (first-order s-p coupling), so: LOW CHANNELS l<=L EXACT + local Schur bound for l>L:
    -V/2: low-low exact multipoles; cross terms v_h exactly, gap_h=(1-a-a2)h(h+1)/2r^2+U+tau-al^2/(8a)-(1-al)^2/(8a2); optional whole-u field al(r) n/4 with weight a(r); tail-tail by field a2 (rl2.py, rl3.py).
    y<=2: L=4 loses only .002-.005 (al=0,a=0).  y=4..8: needs joint re-optimisation of tau (tail gap >0) -> jf.py.
- LEAN PLAN (new): per y an LQR/Riccati certificate: state x=(u_0..u_L, s_i=int p_i u, 1), Sigma(r) symmetric, linear matrix inequality in Sigma on (r,y) cells, linear interpolation in y; angular part by HR.gap with general L;
  multipoles of 1/|x-y| by the substitution t=|x-y| (polynomial integrals).
- *** (Dec 25, ~4:50 PM ET) jf.py (joint Newton, converged): FULL FIBRE with channels l<=4 exact + local tail bound, finite elements at 27 distances, exact K_P: t = +.0078 at ALL y (set c, slack gap0-D-src=.0061).  Output jf_c.pkl (x=tau, Z=(a,al,a2) knots per y).
- (Dec 25, ~5:35 PM ET) jf_c2.pkl (n=6 elements, l<=5): t=+.0088 at all 27 y; CHECKED with other elements (n=7,8: min .007) and with the exact coupled operator (l<=6, elements (5,2)): >= .0126.  Positivity part confirmed by a 2nd calculation.
  Linear term (src1.py): cost in fibre form .034 with "x in Q, y in P" weights, budget gap0-D=.0174 (two-body optimum .0118) => next: jg.py = joint optimisation of tau, fields, source weights w(x,y) and C.
- *** (Dec 25, ~6:00 PM ET) jg.py / wd.py: COMPLETE new scheme (positivity T_y>=.002 at all 27 y  AND linear term): value = gap0 - D - cost.  jg_c.pkl: ~0; after optimising the C-parameters inside the full scheme (wd.py): wd_c.pkl +.0020 and rising
  (wd_d.pkl continues, log wd_d.txt).  Needs second check when done (other elements n=8, more y-nodes for the y-integral, m=1,2 sectors with tail).
- *** (Dec 25, 6:50 PM ET) LEAN: Z_H (HR.fibreS: fibre lemma with linear term), Z_I (HR.single2: certificate WITHOUT xpq / K_v), Z_J (HR.lower2, HR.h3_of_points) PROVED and pushed.
  => H3 follows from: Cert2 data (hO,hOh,hVe,hC,hκ,hD,h1,h2) + pointwise inequality `pt` for every y, tau, u + reference energy.
- wd_d.pkl: value +.0040 (T0=.002, exact K_P, l<=5) -- one program only.
- IDEAS to widen: for fixed P everything is a CONCAVE maximisation in (tau, fields, mu, eta, C_1sQ, C_2sQ, source weights) => put mu, eta, C_iQ as extra global variables into the joint Newton; only P outer.
  Exchange in Lean: C contains exact K_P; per y use a convex combination of a few verified local bounds W^(j) >= K_P.
- !!! (Dec 25, 3:52 PM ET measured) clock stamps in the notes above from noon on were guesses and up to 3 hours fast. Always run date.
- *** (Dec 25, 4:25 PM ET measured) gw.py/gwo.py: joint concave optimisation with ALL linear freedom (tau, fields, mu, eta with 10 combinations, C_1sQ and C_2sQ with 10 functions each, source weights) at fixed P: value +.0118 (was +.0040), T0=.002, L=5.
  gwo_a.pkl.  Next: P orbitals (gwp.py), second check with other elements/y-nodes, then use the room to simplify (small L, constant tail gap, local exchange).
- (Dec 25, 5:00 PM ET measured) SECOND CHECK of gwo_a.pkl (chk2.py): other elements (n=8): value +.0122, min T_y >= .0014 (t=0), y-integral by three rules agrees (.0178). P-orbital optimisation gives little (gradient ~.01 per unit) -> skipped.
  Now simplifying the scheme with this room: smaller L, constant tail gap (L+1)(L+2), local exchange.
- (Dec 25, 5:55 PM ET) Z_K.lean: uR,dR, HR.ip_deriv, HR.kin_polar, HR.pot_polar, HR.polarR PROVED; bessel_sph being fixed.
- Simplification tests: PHI=loc (C_iQ := local operator) is NOT possible (value -.18).  EXCH=loc (one local W_x) works: value +.0025 and rising.  Next: LMAX=4, CGAP=1, FIXAL=1.
  In phase 1 the weight of t must be large (WT=30), otherwise it stops where d value/dt=-1.
- ANGULAR TAIL in Lean: l=0: |r-y| log singularity of sum_h v_h^2/const gap => need either al(y)=1 (bounded residual) or gaps h(h+1) for h<=H plus small remainder.
- (Dec 25, 6:10 PM ET) VERIFICATION DESIGN (Riccati integrator, computed by the Lean kernel, almost no data):
  per y: states X=(w_l=r u_l, s_k=int r q_k w, 1); cost on [r,inf) >= X^T Sigma(r) X; Sigma' = -[M + (Sigma A + A^T Sigma) - (2/kappa) Sigma_{.w} Sigma_{w.}] + delta I backward from R; exact finite-rank terms and exact
  exchange (extra states s_k^-=int_0^r r'^k p u) come for free; LMI is linear in Sigma so linear interpolation in y is allowed; Sigma piecewise quadratic in r (trapezoid) => second order errors only.
  Tail h>L: gap_h; remainder of the multipole sum is harmless if al(y)=1 (bounded residual) -> testing FIXAL=1 CGAP=1.
- *** (Dec 25, 6:20 PM ET) ric.py: Riccati prototype WORKS: at y=.9 and 3.7 Sigma stays finite down to r=.002 (T_y>=0 : third independent method), N=30..35 states, 1500 RK4 steps < 1 s, cost of the linear term <= FE cost.
  For the kernel version use t=r/y (kink of V at t=1 for all y), parameter eta=1/y, Hermite cubic Sigma, defect bounded cell by cell.
- (Dec 25, 6:20 PM ET) Z_L.lean PROVED: HR.dens (C1 compactly supported functions dense in H1).  FIXAL=1 variant: optimiser stuck, dropped.
- NEW TAIL IDEA: since the Riccati certificate is cheap in the number of channels take L=8 exact and bound the rest crudely: P_{>L}(V Y_l) only sees multipoles k>L-l:
  ||P_{>L}(V/2 Y_l)|| <= e_l = 1/2 sqrt(2l+1) sqrt(sum_{k>L-l} w_k^2/(2k+1)), E_l = e_l^2/(theta_l gap), gap = (1-a2)(L+1)(L+2)/2r^2 + U + tau - 1/(8 a2).  Log singularity at r=y handled by its antiderivative in Sigma.  Test: ric2.py
- *** (Dec 25, 6:20 PM ET) ric3.py/t13.py: NO FIELD AT ALL is needed for y<=6.4 if L=13..16 channels are exact and the tail is the crude bound with r-dependent weights theta_l ~ e_l/sqrt(b_l), b_l=.01+.1 l(l+1)/2r^2:
  t_max = .010(y=2.6) .0009(3.1) .0064 .0048 .0059 .0037(6.4) with the old tau.  y>6.4: field al=1 outside a core radius (testing).
- *** (Dec 25, 6:32 PM ET) SCHEME S* (all tests with ric3.py, SCH=1, EXL=2, nst=1200): no field for y<=5.3, L=13 exact channels, exchange exact for l<=2 (Riccati states), for l>=3 closed form
  K_l <= sum (2a+1) c_lka 2/(k+1/2) r p_a(r)^2, crude tail.  t_max>0 at all y<=5.3 with the OLD tau (.002-.044).  y>5: field al=S((r-r1)/w), a=a0 S^m, L=12: >0 up to y=20.
- OPERATOR IN CLOSED FORM: C = h+J_P-K_P-U-V_eta+mu + sum_i(|p_i><g_i|+h.c.) + b_ij|p_i><p_j| ;  2p: g=U p (forced by h1), 1s,2s: g_i free.
  h1 <=> J_v<=U, K_v>=0, kappa>=b+<p|U|p>.   h2 = finite matrix on P.
- NEXT: fin.py = clean implementation with explicit functions (Slater-type P with exponents in Z/4, eta density, g_1s, g_2s, smooth tau) -> final certificate data -> Lean.
- (Dec 25, 7:10 PM ET) KERNEL SPEED (CI, decide +kernel): Int list mult-add ~5e3-1e4 per s (LDL n=12: .12 s, n=25: 1 s); big-number ops (6400 bit mul+add+mod) >5e3 per s.  => certificates must use PACKED arithmetic
  (matrix of polynomials = one Nat by Kronecker substitution, product = one Nat.mul, smallness check by Nat.land mask).  Plan: Sigma(t,y) polynomial on cells (t=r/y), computed by the kernel by Taylor recursion (rounding irrelevant), only the
  defect polynomial must be small (Gershgorin) -> ~600 cells.
- Explicit scheme running: fy.py (scheme S*, Slater orbitals sto.py, eta/chi Slater functions), optimiser fyo.py -> fyo_a.pkl/.txt.
- Lean simplification ideas: |m|>=2 crude scalar bound; y>30: V_y/2 constant on r<25 (no channels); small L with explicit harmonics if the margin allows.
- (Dec 25, 8:05 PM ET) Tried: P exact / Q purely radial field (qr.py): FAILS (t_max -.11 at y=2.15).  Provable local Schur bound for K_P (wc.py): far too large (LP bound uses orthogonality to P).
- *** EXCHANGE IDEA FOR LEAN (Dec 25, 8:05 PM ET): -D(p_a u,p_a u) = inf_Phi [ (1/4pi) int|grad Phi|^2 - 2 int p_a u Phi ]  =>  T_y >= 0 follows from a purely LOCAL form in the vector (u,Phi_1s,Phi_2s,Phi_2p[3]) :
  every exchange term becomes an extra channel function chi_{a,k} with its own kinetic energy (k(k+1)/r^2); tail: K_l <= sum_a 4 pi p_a^2 r^2/(k(k+1)).  No multipole expansion of 1/|x-x'| in two variables needed.
- fy.py: setfield(par) with 6 parameters (r1,wd,a0,am,r3,w3); tf.py tunes the outer field; tm.py prints t_max per distance.  fyo_c = current run (from fyo_b.pkl.p1).
- CI: no run is created for pushes after 7:03 PM (commits d70905d, 94934fe).  Z_M.lean (Riccati lemma) waits for its first compile; wip/order is temporarily "Z_M", full order in /home/claude/order.full
- *** (Dec 25, 8:30 PM ET) Explicit scheme S* started from a WRONG translation before (loader error: mu/shift mixed up).  Correct chain: ldq.py(loadq, env OLDN=1) -> ws1.py -> ws2.py -> ws2.pkl (gwo_a solution in the explicit basis; already t_max >= -.006 for y<5,
  retuned outer field makes y=28,20,15.5,5.3 feasible).  C_iQ needs 14 functions r^m e^{-zr} per orbital (W.cb).
- tau and Omega now in 18 exponentials e^{-z r} (env SM=1, PSI in fy.py; conv.py converts): t_max stays >= -.036 before re-optimisation.  Running: SM=1 fyo.py ws2s.pkl fyo_e.pkl (log fyo_e.txt).
- certificate geometry: outer field al = S((t-t1)/(t2-t1)) with t=r/y, constants per y-cell (fields may jump in y).
- *** (Dec 25, 8:38 PM ET) CLOSED FORM reached: fy.py `explicit()` builds C = h+J-K-U-V_eta+mu + sum(|p_i><g_i|+h.c.) + b_ij|p_i><p_j| from pure functions (Slater P, g_2p = U p, g_1s,g_2s = 12 functions r^m e^{-zr} (W.cb), eta Slater shells, tau/Omega 18 exponentials).
  t_max per distance unchanged (>= -.006 except y=4.4,5.3 from the tau conversion).  Running: SM=1 fyo.py ws7.pkl fyo_f.pkl (log fyo_f.txt).
- *** (Dec 25, 8:53 PM ET) TWO INDEPENDENT METHODS AGREE: rx.py (Riccati from plain numbers, r0=2e-5) and fy.py (finite elements, now with exact orbitals and exact exchange integrals: explicit(), kacc()) give the same lowest shift at y=2.15 for L=0,1,2,13 (.0912/.0491/.0278/.0127 both).
  The operator definition is therefore settled.  dat.py: solution -> plain-number data; H includes -V_eta everywhere; g_1s,g_2s pure functions r^m e^{-zr}; g_2p = U p.
  Running: SM=1 MU1=4e-6 fyo.py fyo_g0.pkl fyo_h.pkl (log fyo_h.txt).
- *** (Dec 25, 9:05 PM ET) CELL COUNT (cell.py): Riccati solution on cells t=r/y with ratio 1.22 and y-cells of +-5% is a polynomial of degree (8,4) up to relative 1e-5: about 47 x 40 = 1900 cells per sector, matrices 27 x 27.  Packed kernel check ~ .3-.5 s per cell => feasible.
  Reserve delta*I on ALL states (also s- and exchange states).
- Exchange for Lean: EXL=1 (exact only for l=0,1) with K_l <= sum (2a+1)C3(l,k,a)(2k+1)/(k(k+1)) p_a^2 for l>=2 costs only .003 (rx.CRU=1).
- Lean drafts pushed but NOT compiled (CI down since 7:34 PM ET): Z_M.lean (Riccati lemma), Z_N.lean (packed polynomials, mask check).
- *** (Dec 25, 9:18 PM ET) Phase 1 of the closed-form scheme DONE: T_y >= .002 at all 27 distances (fyo_h.pkl, SM=1, L=13/12, crude tail, exact K for l<=2).  Phase 2 (cost) running, first value -.022, rising.
- Regions still to be covered analytically: y<~1e-3 (Hardy: |V_y-V_0| <= 4 y * kinetic, one y-independent certificate), y>300 or drop slow exponentials (z>=1/8) and one certificate for large y.
- Z_O.lean: Legendre polynomials (rec, ode, orth, nrm, M_eq = multipole integrals), draft, not compiled.
- *** (Dec 25, 9:37 PM ET) VALUE POSITIVE in the closed-form scheme: fyo_h_final.pkl +.0076 (T0=.002).  SECOND PROGRAM cost.py/cost2.py (sources from their 3D definition, Riccati) gives total cost .02036 against .01987 (FE) => value +.0067; gap0 (.074258) and D/2 (.047175) agree to 6 digits.
  Differences: (a) y<.13: cost larger in the 2nd program because the old 1s orbital had no nuclear cusp (residual r^0 term) -> FIXED: new SB=[(1,11),(2,2.25),(2,3.5),(2,9),(2,10)] with exact cusp condition; (b) y>=20: RK4 unstable for R=59 (use R=45).
  Running: fyo.py fyo_h.pkl fyo_i.pkl with the new orbitals.
- *** (Dec 25, 9:44 PM ET) FINAL SCHEME F now in both programs (fy.py env EXLF=1,CRUF=1 defaults; rx.py defaults): exchange exact only for l=0,1, K_l <= sum (2a+1)C3(l,k,a)(2k+1)/(k(k+1)) p_a^2 for l>=2, new cusp orbitals, distances extended to y=45,80,160,320 (L=4).
  conv2.py re-fits tau (frozen beyond 30).  Running: SM=1 fyo.py fyo_i2.pkl fyo_j.pkl (log fyo_j.txt).
- *** (Dec 25, 10:05 PM ET) Outer field improved: fieldf() with 8 parameters (r1,wd,a0,am,r3,w3,r4,w4): al switches ON before y and OFF again at r=1.4y..2.6y; tau faded out at large arguments (conv5.py).  All y>=5 (also 45..320) now have slack.  Running: SM=1 fyo.py fyo_i5_.3.pkl fyo_k.pkl (log fyo_k.txt).
- |m|>=3: scalar bound (m3.py) fails slightly for 4.6<y<15 => take m=3 exact as well (no P, no exchange states), |m|>=4 scalar.
- Lean drafts pushed, not compiled: Z_M,Z_N,Z_O,Z_P,Z_Q (Z_Q: angular Laplacian of (x0+ix1)^m q(x2)).  CI produced no run since 7:03 PM ET.  live.lean-lang.org opens in the cloud browser but its server never starts there.
- *** (Dec 25, 10:09 PM ET) CERTIFICATE FORMAT TESTED (cell2.py): Sigma as polynomial of degree (8,4) on cells (t ratio 1.22, y +-5%) satisfies the Riccati inequality with defect <= 1.2e-5/r^2 on the w-block (margin T0=.002; near the nucleus reserve 2e-5/r^2).
  Exception: the two cells touching t=1, where the tail term has a log singularity.  FIX: for |t-1|<.02 bound the coupling low-high by 2|int K f_A f_H| <= int K (theta |f_A|^2 + |f_H|^2/theta) (no K^2, no log), elsewhere artanh(t).
- sup bound |Y_lm|^2 <= (2l+1)/4pi: addition theorem via La_p(sum |Y|^2)=0 => constant.  Full explicit family Jx/Yx in Z_S.lean (draft).
- (Dec 25, 11:04 PM ET) LOCAL LEAN: building Lean 4.33.1 from source in /home/claude/src/lean4/build/release (make -j3 stage1 > mk2.log; clang, USE_GMP=OFF, libuv in /home/claude/src/uv, export PKG_CONFIG_PATH=/home/claude/src/uv/lib/pkgconfig).  Then build the needed part of Mathlib in /home/claude/ml.
- KERNEL PLAN (cost model): per cell and sector everything inside the kernel with packed numbers: matrix product by one multiplication (Kronecker (i,k,j)), transposition by "spread" = one multiplication + one and; RHS ~ 130 big ops ~ 10 ms; ~160 RHS to generate Sigma + verification ~ 2 s per cell-sector; ~2250 cells x ~2.2 sector equivalents => ~3 h kernel time in several files.
  Alternative: generate Sigma by an elaborator and store literals (~85 kB per cell-sector).
- fyo_l.pkl = current solution of the final scheme F (value +.0049 with T0=.002 at 31 distances, one program); second check (cost.py) still to do for it.
- *** (Dec 25, 11:17 PM ET) SCHEME F CONFIRMED BY THE SECOND PROGRAM: fyo_l.pkl/datl.pkl: gap0 .073505, D/2 .048518 (both), cost FE .01985, independent .01899 => value +.0051 (FE), +.0060 (independent), with T0=.002 kept in reserve; T_y >= .002 for m=0,1,2,3 at all 31 distances (big.py).
- *** (Dec 25, 11:23 PM ET) TAIL SIMPLIFIED (rx.SPH=1, t43.py): no 3D field for the high part.  For every sphere radius r: 1/2 int K|f|^2 <= min( nq f/(2|r-s|), a/2 ad f/r^2 + (1/(2a)+1/r) nq f ), K=1/|r w - s e|.
  Proof: field grad_S d, d=|r w-s e|: |grad_S d|<=r, Lap_S d >= r^2 K - 2r.  With L+2 (15 resp. 14 channels) t_max >= .0025 at all distances.  => everything about the tail is POINTWISE in r (no u_H in H1 needed).
- *** (Dec 25, 11:58 PM ET) Lean drafts now Z_M..Z_Z, V_A..V_G (none compiled yet): V_B sph_pot = potential on a sphere with ALL sectors, V_C ex_s / V_F ex_p = exchange on a sphere (fields Phi), Z_Z en_le = field energy <= 4 pi x Coulomb energy, V_G kin_ball = radial kinetic energy.
  PROVABLE exchange bound (CRUF=2 in fy.py, rx.CRU=2): l=0,1 exact fields; s orbitals p^2/6 for l>=2; 2p: .9 p^2 for l=2, .5 p^2 for l>=3.  PROVABLE tail = sphere tail (SPHF=1 / rx.SPH=1), L=14 for 5.5<y<40, 8 beyond.
  Re-optimisation with exactly these bounds: SM=1 SPHF=1 CRUF=2 MU1=4e-6 fyo.py fyo_l.pkl fyo_m.pkl 40000 (log fyo_m.txt).
  ALL sectors m=0..L are done by the matrix certificate (no scalar bound for |m|>=4).
- FAST LOCAL MATHLIB: /home/claude/ml/lakefile.lean has debug.byAsSorry=true (proofs skipped => PROVISIONAL checks only); final check needs the real Mathlib (CI or a second full build).  proofwidgets lakefile patched (no npm), js placeholders.  Needed modules: /home/claude/mb/tops.txt without Mathlib.Tactic (3042 modules).
- *** (Dec 26, 12:23 AM ET) FE program was too PESSIMISTIC by ~.0025 (coarse quadrature of the log-singular penalty near r=y).  Fixed: env ACCQ=1 (product integration).  Now FE and Riccati agree to 1e-4 with the provable bounds (y=2.15 .0027/.0027, 5.3 .0022/.0023, 9.5 .0027/.0027).
  Restarted: ACCQ=1 SM=1 SPHF=1 CRUF=2 MU1=4e-6 fyo.py fyo_l.pkl fyo_m.pkl 40000.  cz.py (third program, exchange as fields) agrees without field (y<=3.7), still wrong with the outer field (y>=5.3) -> debug.
- *** (Dec 26, 12:48 AM ET) LOCAL LEAN WORKS: /home/claude/src/lean4/build/release/stage1/bin (lean, lake).  Mathlib part building: cd /home/claude/ml; lake build $(grep -v '^Mathlib.Tactic$' /home/claude/mb/tops.txt) > /home/claude/mb/ml.log.  Our files: /home/claude/lw (sync.sh copies, lb.py NAMES compiles in order, logs *.log).
- cz.py = third program = PROVABLE form (exchange as fields, control = r d/dr, x'=x/r+control; terminal chi block (k+1)/r); agrees with rx.py at all 6 tested distances.  g_i must be orthogonalised against P (cz.orth) => all |Sigma| <= 55.
- cc.py = cell test of the provable form: t ratio 1.22, y +-5%, degree (8,4), extra cells near t=1 (ratio 2.5 down to |t-1|=.002, then sph_pot1 with theta): Gershgorin margins positive with reserves dw=1e-3, dh=2e-5/r^2, dchi=1e-4/r^2, ds=1e-3(e^-r+.1/(1+r)^2); outer field needs cell edges at its knots.
- Certificates: Sigma generated by meta code (or in the kernel), check = exact ring operations on packed integers + mask with per-slot thresholds.
