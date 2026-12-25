/-! kernel speed test -/
namespace B
def dot : List Int → List Int → Int → Int
  | a :: as, b :: bs, acc => dot as bs (acc + a * b)
  | _, _, acc => acc
def test (n : Nat) (a b : List Int) : Nat → Int → Int
  | 0, acc => acc
  | k + 1, acc => test n a b k (acc + dot a b 0 / 1024)
def va : List Int := (List.range 20).map fun i => ((i * 7919 + 13) % 1009 : Nat) * 1000003 - 500000000
def vb : List Int := (List.range 20).map fun i => ((i * 104729 + 13) % 997 : Nat) * 1000033 - 400000000
-- natural numbers
def dotN : List Nat → List Nat → Nat → Nat
  | a :: as, b :: bs, acc => dotN as bs (acc + a * b)
  | _, _, acc => acc
def testN (a b : List Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => testN a b k (acc + dotN a b 0 / 1024)
def na : List Nat := (List.range 20).map fun i => ((i * 7919 + 13) % 1009) * 1000003
def nb : List Nat := (List.range 20).map fun i => ((i * 104729 + 13) % 997) * 1000033
-- one big number operation per step
def big (x : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => big x k ((acc * 1000003 + x) % 2 ^ 6400)
end B
