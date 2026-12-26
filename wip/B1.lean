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
namespace B
def rep (f : Nat → Bool) : Nat → Nat → Bool
  | 0, i => f i
  | k + 1, i => rep f k (2 * i) && rep f k (2 * i + 1)
/-- naive elimination of a symmetric matrix given by rows (Int, rounding 2^40) -/
def sub1 (c : Int) : List Int → List Int → List Int
  | a :: as, b :: bs => (a - c * b / 1099511627776) :: sub1 c as bs
  | _, _ => []
def elim (p : Int) (row : List Int) : List (List Int) → List (List Int)
  | [] => []
  | (a :: as) :: rs => sub1 (a * 1099511627776 / p) as row :: elim p row rs
  | [] :: rs => [] :: elim p row rs
def ldl : Nat → List (List Int) → Bool
  | 0, _ => true
  | n + 1, (p :: row) :: rs => decide (0 < p) && ldl n (elim p row rs)
  | _ + 1, _ => true
def mat (n s : Nat) : List (List Int) := (List.range n).map fun i => (List.range n).map fun j => if i = j then ((40 + s) * 1099511627776 : Int) else ((((i + j) * 7919 + s) % 1009 : Nat) : Int) * 1000000003
end B
