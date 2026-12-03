-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Guard
import Vive.C.Views.Runtime.Model

/-! Execute the two boolean helper functions as parsed C. The offset
helper writes to a local of the count helper. The selected switch arm
runs into the shared function tail. A write through the final pointer
is observable independently of the boolean result. -/
namespace Vive.C.Scalar.Ordered.Runtime
open Vive.C.Views.Runtime (Bindings Body number)
open Vive.Core.IR (WordRelation)

structure Library where
  offset : Body
  arms : List (WordRelation × Body)
  deriving Repr

def output (name : String) := Place.deref (.name name)

def resultWord (ctx : Bindings) (name : String) :=
  (ctx.lookup (output name)).map fun v => v.val.toNat.toUInt64

def offsetArgs (base : UInt64) (negative : Bool) (delta : UInt64) : Bindings :=
  [(.name "base",number base),(.name "negative",truth negative),(.name "offset",number delta)]

def displacement (start : UInt64) (p : CountParams) : Bindings := offsetArgs start p.negativePhase p.phase

def room (negative : Bool) (base : UInt64) := if negative then base else Forward.maximum-base

def shift? (base : UInt64) (negative : Bool) (delta : UInt64) : Option UInt64 :=
  if room negative base < delta then none else some (if negative then base-delta else base+delta)

def inputs (start limit first : UInt64) (p : CountParams) : Bindings :=
  [(.name "k",number 0),(.name "first",number first),(.name "start",number start),
   (.name "limit",number limit),(.name "step",number p.step),(.name "down",truth p.down),
   (.name "post",truth p.post),(.name "phase",number p.phase),(.name "negative_phase",truth p.negativePhase)]

structure Outcome where
  admitted : Bool
  value : Option UInt64
  deriving Repr, DecidableEq

def Outcome.fromCount (n : Option UInt64) : Outcome := ⟨n.isSome,n⟩

def Outcome.resume (addr : Address) (dst : Object) (fallback : String) (k : Continuation) (s : State)
    (o : Outcome) : Option Exit := do
  let s ← match o.value with
    | none => some s
    | some n => s.write addr dst n.toNat
  if o.admitted then k s else some ⟨fallback,s.store⟩

def Body.result (name : String) (ctx : Bindings) (b : Body) : Option Outcome := do
  let (admitted,env) ← b.eval .specified ctx
  return ⟨admitted,resultWord env name⟩

def Library.call (l : Library) (start limit : UInt64) (p : CountParams) : Option Outcome := do
  let moved ← Body.result "value" (displacement start p) l.offset
  if !moved.admitted then return ⟨false,none⟩
  let first ← moved.value
  let arm ← l.arms.lookup p.relation
  Body.result "count" (inputs start limit first p) arm

end Vive.C.Scalar.Ordered.Runtime
