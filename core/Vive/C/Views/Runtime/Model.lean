-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Header
import Vive.C.Views.Ranges

/-! Execute the range helpers on a flat target where size_t and
    uintptr_t are unsigned 64-bit words. A pointer is observed through
    its integer address, null test and equality. An open writes both
    fields of its caller's temporary. The other helpers inspect only
    the supplied values. -/
namespace Vive.C.Views.Runtime
open Scalar (Expr Place Number truth)
open Core.ByteRanges (View)

abbrev Bindings := List (Place × Number)
def lookup (b : Bindings) : Scalar.Lookup
  | .outer p => (b.lookup p).map fun n => ⟨n.ty,some n.val,true⟩
  | _ => none

def number (x : UInt64) : Number := ⟨.u64,x.toNat⟩
def variables (xs : List (String × UInt64)) : Bindings := xs.map fun (name,x) => (.name name,number x)
def inputs (a : View) := variables [("data",a.base),("len",a.size)]
def pair (a b : View) := variables [("a",a.base),("n",a.size),("b",b.base),("m",b.size)]
def endpoint (field : String) := Place.field (.deref (.name "range")) field

abbrev Bounds := UInt64 × UInt64
def endpoints (a b : Bounds) : Bindings :=
  [(.field (.name "a") "first",number a.1),(.field (.name "a") "last",number a.2),
   (.field (.name "b") "first",number b.1),(.field (.name "b") "last",number b.2)]

inductive Body where
  | ret (v : Expr)
  | bind (place : Place) (ty : Scalar.Header.Formal) (v : Expr) (more : Body)
  | branch (test : Expr) (yes no : Body)
  deriving DecidableEq, Repr

def Body.eval (h : Scalar.Helpers) (env : Bindings) : Body → Option (Bool × Bindings)
  | .ret v => do return ((← v.eval (lookup env) h).val != 0,env)
  | .bind place ty v more => do
    let value ← v.eval (lookup env) h
    more.eval h ((place,ty.assign value)::env)
  | .branch test yes no => do
    if (← test.eval (lookup env) h).val != 0 then yes.eval h env else no.eval h env

structure Library where
  valid : Body
  overlap : Body
  open_ : Body
  cached : Body
  deriving DecidableEq, Repr

def Library.opened (l : Library) (h : Scalar.Helpers) (a : View) : Option (Bool × Bounds) := do
  let (ok,env) ← l.open_.eval h (inputs a)
  let lo ← env.lookup (endpoint "first")
  let hi ← env.lookup (endpoint "last")
  return (ok,lo.val.toNat.toUInt64,hi.val.toNat.toUInt64)

def Library.pair (l : Library) (h : Scalar.Helpers) (a b : View) : Option Bool := do
  let (_,x) ← l.opened h a
  let (_,y) ← l.opened h b
  return (← l.cached.eval h (endpoints x y)).1

def Library.link (l : Library) (h : Scalar.Helpers) : Views.Helpers where
  valid a := ((l.valid.eval h (inputs a)).map Prod.fst).getD false
  overlap a b := ((l.overlap.eval h (Runtime.pair a b)).map Prod.fst).getD false
  open_ a := ((l.opened h a).map Prod.fst).getD false
  cached a b := (l.pair h a b).getD false

end Vive.C.Views.Runtime
