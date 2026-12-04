-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Storage.Value
import Vive.C.Storage.Syntax

/-!
# Accesses within a full C expression

Subexpressions without a sequencing rule may be evaluated in either
order. Record byte ranges read or written, and require the unsequenced
operands to be independent whenever either writes. A library call
with an opaque effect is evaluated in isolation from other accesses.
-/
namespace Vive.C.Storage

inductive Result where
  | lvalue (place : Location)
  | rvalue (value : Value)

structure Context (α : Type) where
  types : Types
  variable_ : α → String → Option Result
  load : α → Location → Option Value
  store : α → Location → Value → Option α
  invoke : α → String → Arguments → List Value → Option (Value × α)

structure Access where
  base : Base
  pos : Nat
  size : Nat
  write : Bool

def Location.access (ts : Types) (l : Location) (write : Bool) : Option Access := do
  return ⟨l.addr.base,l.addr.pos,← ts.size l.ty,write⟩

def Access.together (x y : Access) : Bool :=
  (!x.write && !y.write) || x.base != y.base || x.pos+x.size ≤ y.pos || y.pos+y.size ≤ x.pos

structure Trace where
  history : List Access := []
  library : Bool := false

def Trace.join (a b : Trace) : Trace := ⟨a.history++b.history,a.library || b.library⟩

def Trace.empty (t : Trace) := !t.library && t.history.isEmpty

def Trace.allows (a b : Trace) :=
  (!a.library || b.empty) && (!b.library || a.empty) &&
    a.history.all (fun r => b.history.all (Access.together r))

abbrev Code (α β : Type) := StateT (α × Trace) Option β

def Code.runOne (x : Code α β) (w : α) : Option (β × α) := do
  let (v,t,_) ← x (w,{})
  return (v,t)

def unsequenced (x : Code α β) (y : Code α γ) : Code α (β × γ) := fun (s,past) => do
  let (u,t,rx) ← x (s,{})
  let (v,w,ry) ← y (t,{})
  guard (rx.allows ry)
  return ((u,v),w,past.join (rx.join ry))

def Result.place : Result → Option Location
  | .lvalue l => some l
  | .rvalue _ => none

def Code.place (m : Code α Result) : Code α Location := do liftM (← m).place

def Context.read (ctx : Context α) (l : Location) : Code α Value := fun (s,t) => do
  let x ← ctx.load s l
  let r ← l.access ctx.types false
  return (x,s,{t with history := r::t.history})

def Context.val (ctx : Context α) (m : Code α Result) : Code α Value := do
  match ← m with
  | .lvalue l =>
    match l.ty with
    | .array elem _ => return .pointer {l with ty := elem}
    | _ => ctx.read l
  | .rvalue x => pure x

def Context.write (ctx : Context α) (l : Location) (x : Value) (assignment : Bool) : Code α Unit := fun (s,t) => do
  let r ← l.access ctx.types true
  if assignment then guard (t.history.all (fun a => !a.write || r.together a))
  let w ← ctx.store s l x
  return ((),w,{t with history := r::t.history})

def Context.call (ctx : Context α) (name : String) (raw : Arguments) (args : List Value) : Code α Value := fun (s,t) => do
  let (x,s) ← ctx.invoke s name raw args
  return (x,s,{t with library := true})

theorem no_conflict (allowed : Trace.allows a b) (left : x ∈ a.history) (right : y ∈ b.history)
    (writes : x.write ∨ y.write) (same : x.base = y.base) :
    x.pos+x.size ≤ y.pos ∨ y.pos+y.size ≤ x.pos := by
  have all := (Bool.and_eq_true_iff.mp allowed).2
  have xy := List.all_eq_true.mp (List.all_eq_true.mp all x left) y right
  rcases writes with w | w <;> simpa [Access.together,w,same] using xy

end Vive.C.Storage
