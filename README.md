# Checkpoints for H3 (F⁻, Hartree-Fock)

Automatic saves of work in progress, so nothing depends on one machine. **Work in progress, not a proof.**

- H1 and H2 are proved in Lean: see `src/` on the branch `lean-check-hartree-fock`.
- H3 (energy of neutral F is at least -99.4592) is open.

## Resume here
1. `numerics/`: all scripts and logs. `onecert.py` is the current idea: one certificate for every hole.
2. Idea: gamma is a rank-9 projection, h a unit vector in Ran P with gamma h = 0, v the normalised 2p part of h, g = P - |v><v|.
   Then <v|gamma|v> <= |s part of h|^2 <= tr P_core (1-gamma), so a multiplier kappa moves weight from the core to v.
   The operator C stays spherical and does not depend on h, so no cover of the angles is needed.
3. First test (grid A, 42 shells, t=0.133, mu=0.209, kx=0.3): lowest eigenvalues L=0: -0.023, L=1: +0.073, L=2: +0.128. L=0 must become positive.
4. `lean/`: the separate parts of the H1 and H2 proofs before they were merged into single files.
5. `tools/run.sh` pushes and compiles on GitHub; `tools/checkpoint.sh` makes these saves.
