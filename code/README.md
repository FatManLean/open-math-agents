verify_certificate.py   exact-fraction check of the two energies (standard library only, under 1 s)
xcheck.py               grid-code check of the same energies
opt.py, cert.py         find and round the Slater orbitals, evaluate exactly; writes cert.pkl
scan2.py                condition (S') over the mixing angles: python3 scan2.py "[0,.1]" "[0]" .15 .2 5900
scan_Sprime.jsonl       the 24 points in the write-up's table
conv2.py, conv2x.py     convergence of (S'): python3 conv2x.py B "[(0,.128,.208,0.)]"
scan.py, scan_S.jsonl   the same for the original condition (S)
conv.py                 basis convergence and higher sectors: python3 conv.py A   (or B, C)
val.py                  independent check of the energy identity and operator bounds with the 3D code
rad.py, shorlib.py, s3lib.py, s4lib.py, s5lib.py, s7lib.py, s7.py   radial two-particle machinery
hf.py                   general spinor Hartree-Fock for atoms
t2.py                   anion table: python3 t2.py C N O F Si P S Cl
t3.py, t4.py, t6.py, t8.py   nine-electron reference states; val.py and one another load parts of them
Needs numpy, scipy, sympy. Everything except verify_certificate.py is floating point, not a proof.
