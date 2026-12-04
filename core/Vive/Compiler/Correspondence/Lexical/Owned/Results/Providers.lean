-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Header

/-!
# Contracts of opaque suppliers

The declared physical formals identify live word slots and
reference targets on each exit. If the source also needs a
nominal carrier, its prototype and checked provider plan
locate the selected payload in the public reply. A lexical
helper implemented by an opaque adapter supplies its promised
result in the lanes following its parameters.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)

inductive Assumption where
  | arbitrary
  | carriers
  | signatures
  deriving Repr, DecidableEq

private def holdsWord (at_ : Place) : Core.Ty → Option (Format Place)
  | .word => some (Format.only at_ (.word .word))
  | .ref .word => some (Format.only (.deref at_) (.word .word))
  | _ => none

def carrierSlots (fs : Array Surface.Provider.Formal) (ok : Bool) : Profile Place :=
  fs.toList.zipIdx.filterMap fun (p,i) =>
    if (if ok then p.ok else p.err) then holdsWord (.slot i) p.ty else none

def payload (types : Surface.TypeEnv) (rs : List Core.Record) (ty : Surface.Ty) (i : Nat) :=
  (Schema.read types rs ty).toOption.map (·.render .slot i)

def suppliedPayload (types : Surface.TypeEnv) (rs : List Core.Record) (ty : Surface.Ty)
    (plan : Surface.Provider.CallPlan) (ok : Bool) : Profile Place := Id.run do
  if let some stored := plan.stored then
    if ok && Marked.physical types ty then return (payload types rs ty stored.slot).toList
    return []
  let .result good bad := ty | return []
  let role := if ok then good else bad
  if !Marked.physical types role then return []
  let [index] := (plan.edge ok).outputs.toList | return []
  return (payload types rs role index).toList

private def replyRule (positive negative : Profile Place) : Contract :=
  ⟨[], fun b => if b then positive else negative⟩

private def lent (types : Surface.TypeEnv) (rs : List Core.Record) (sig : Surface.FunctionType)
    (index : Nat → Nat) : Profile Place := Id.run do
  let mut held := []
  let mut offset := 0
  for ((_,ty),j) in sig.params.zipIdx do
    let mode := sig.modes[j]?.getD .value
    if Marked.physical types ty && (mode == .view || mode == .edit) then
      if let .ok layout := Schema.read types rs ty then
        held := layout.render (argument types mode ty) (index offset) :: held
    offset := offset + ((Marked.Body.arity types ty).toOption.getD 0)
  return held

private def raw (rs : List Core.Record) (c : Expression.Source) (typed : Bool) (key : String) :
    Option (String × Contract) := do
  let (target,plan,fn) ← (Marked.provider c key).toOption
  let profile := fun b => carrierSlots plan.formals b ++
    (if typed then suppliedPayload c.types rs fn.result plan b ++ lent c.types rs fn (plan.inputs[·]!) else [])
  return (target,replyRule (profile true) (profile false))

private def helper (rs : List Core.Record) (c : Expression.Source) (key target : String) :
    Option (String × Contract) := do
  let fn ← c.types.signatures[key]?
  let widths ← fn.params.toList.mapM fun (_,ty) => (Marked.Body.arity c.types ty).toOption
  let output ← payload c.types rs fn.result widths.sum
  let grants := lent c.types rs fn id
  return (target,replyRule (output :: grants) grants)

def prototypes (rs : List Core.Record) (c : Expression.Source) (typed : Bool) :=
  let physical := c.providers.toList.filterMap (fun (n,_) => raw rs c typed n)
  if typed then (c.names.toList.filterMap fun (n,target) => helper rs c n target) ++ physical else physical

def table (p : Exact.Program) (names : List String) (typed : Bool) :=
  Std.HashMap.ofList (names.flatMap fun key => (p.source key).elim [] (prototypes p.records · typed))

def lookup (indexed : Std.HashMap String Contract) (key : String) := indexed.getD key empty

def expected (mode : Assumption) (p : Exact.Program) (names : List String) : Rules :=
  match mode with
  | .arbitrary => unrestricted
  | .carriers | .signatures =>
    lookup (table p names (mode == .signatures))

end Vive.Compiler.Correspondence.Lexical.Owned.Results
