-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Count
import Vive.C.Scalar.Execution

/-! A pretest with a positive stride and zero phase admits the first
failing lap, if its position still fits in an unsigned word. -/
namespace Vive.C.Scalar.Ordered.Forward

def cmp (inclusive : Bool) : Core.IR.Cmp := if inclusive then .le else .lt
def maximum : UInt64 := 0xffffffffffffffff

/-- The zero-based last admitted lap, when the first comparison succeeds. -/
def index (inclusive : Bool) (start limit step : UInt64) :=
  (if inclusive then limit-start else limit-start-1) / step

/-- The largest number of complete increments before the counter wraps. -/
def capacity (start step : UInt64) := (maximum-start) / step

def count? (inclusive : Bool) (start limit step : UInt64) : Option UInt64 :=
  if (cmp inclusive).eval start limit then
    let last := index inclusive start limit step
    if last < capacity start step then some (last+1) else none
  else some 0

def active (inclusive : Bool) (start limit : Expr) := Expr.binary (if inclusive then .le else .lt) start limit
def word (w : UInt64) := Expr.literal .u64 w.toNat

def quotient (inclusive : Bool) (start limit step : Expr) :=
  let gap := Expr.binary .sub limit start
  Expr.binary .div (if inclusive then gap else .binary .sub gap (.literal .int 1)) step

def capacityExpr (start step : Expr) :=
  Expr.binary .div (.binary .sub (word maximum) start) step

def reject (inclusive : Bool) (start limit step : Expr) :=
  Expr.andAlso (active inclusive start limit)
    (.binary .ge (quotient inclusive start limit step) (capacityExpr start step))

def term (inclusive : Bool) (start limit step : Expr) :=
  Expr.cond (active inclusive start limit)
    (.binary .add (quotient inclusive start limit step) (.literal .int 1)) (.literal .int 0)

def actions (inclusive : Bool) (start limit : Expr) (step : UInt64) (dst : Object) (fallback : String) :=
  [Action.branch (reject inclusive start limit (word step)) fallback,
   Action.assign dst (term inclusive start limit (word step))]

end Vive.C.Scalar.Ordered.Forward
