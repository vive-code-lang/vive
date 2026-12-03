-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Peeling.Writes

/-! A short-trip loop compares two word cells. The hot entry uses
    their distance to select the first peeled copy or the ordinary
    loop. At each cloned label we associate an interval for the
    remaining distance. -/
namespace Vive.C.Scalar.Peeling

structure Trip where
  index : Place
  limit : Place
  deriving Repr, DecidableEq

structure Band where
  counter : Trip
  low : Int
  high : Int
  deriving Repr, DecidableEq

def Band.next (b : Band) : Band := ⟨b.counter,b.low-1,b.high-1⟩
def Band.first (c : Trip) : Band := ⟨c,1,2⟩
def Band.second (c : Trip) : Band := ⟨c,1,1⟩

def operand (p : Place) := Expr.load (.outer p)

def Trip.test (c : Trip) := Expr.binary .lt (operand c.index) (operand c.limit)
def Trip.long (c : Trip) :=
  Expr.binary .gt (.binary .sub (operand c.limit) (operand c.index)) (.literal .u64 2)

def goto_ (l : String) : Fragment := ⟨[],[],l⟩

def Trip.check (c : Trip) (yes no : String) : Fragment :=
  ⟨[],[.branch c.test yes],no⟩

def Trip.gate (c : Trip) (ordinary short done : String) : Fragment :=
  ⟨[],[.branch (.unary .logicalNot c.test) done,.branch c.long ordinary],short⟩

def Trip.bump (c : Trip) (next : String) : Fragment :=
  ⟨[],[.assign (.outer c.index) (.binary .add (operand c.index) (.literal .u64 1))],next⟩

abbrev WordCell (w : Worker) (p : Place) := (w.vars[w.address p]?).map Variable.ty = some .u64

abbrev Trip.Valid (c : Trip) (w : Worker) :=
  WordCell w c.index ∧ WordCell w c.limit ∧ w.address c.index ≠ w.address c.limit

abbrev Trip.Stays (c : Trip) (addr : Address) (b : Block) :=
  Stable addr (addr c.index) b ∧ Stable addr (addr c.limit) b

end Vive.C.Scalar.Peeling
