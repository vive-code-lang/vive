-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Public.Grouped
import Vive.C.Objects.Public.Parser
import Vive.C.Floating.Adapter
import Vive.Analysis.Membership

/-! Parse a complete public byte-view wrapper, binding the actual pointer
    and size to their descriptor, the descriptor to its worker position
    and each output local to the corresponding result. -/
namespace Vive.C.Views

namespace Public
open Scalar (Tokens)

/-- The closing IEEE pragma is a translation-unit boundary. The
    preceding entry is the final function definition in that scope. -/
def lastDefinition (texts : List String) : Option String :=
  match texts.reverse with
  | "VV_IEEE_STRICT_END" :: tail => tail.head?
  | rest => rest.head?

theorem member (h : lastDefinition texts = some text) : text ∈ texts := by
  apply List.mem_reverse.mp
  unfold lastDefinition at h
  cases eq : texts.reverse with
  | nil => simp [eq] at h
  | cons a tail =>
    rw [eq] at h
    by_cases end_ : a = "VV_IEEE_STRICT_END"
    · rw [end_] at h
      cases tail <;> simp_all
    · simp [end_] at h
      simp [h]

structure Wrapper where
  name : String
  target : String
  inputs : List Mode
  outputs : List Kind
  resultType : Option String
  tests : List Test
  grouped : Option Grouped
  status : Scalar.StatusTest
  strict : Bool
  errors : Option (List (Option Nat)) := none
  bounds : List (Nat × Objects.Test) := []
  deriving Repr, DecidableEq

def Wrapper.permits (w : Wrapper) (control : Bool) := control || !w.strict

@[simp] theorem Wrapper.permits_true (w : Wrapper) : w.permits true := rfl

def Wrapper.byValue (w : Wrapper) := w.resultType.isSome
def Wrapper.regions (w : Wrapper) := Views.regions (w.inputs.map Mode.kind) (if w.byValue then 0 else w.outputs.length)
def Wrapper.modes (w : Wrapper) := w.inputs ++ w.outputs.map (fun k => ⟨k,true⟩)

namespace Parser

private def locals (names descriptors : List String) : List Input → Tokens → Option (List String × List String × Tokens)
  | [],ts => some (names.reverse,descriptors.reverse,ts)
  | .scalar name::is,ts | .flag name::is,ts => locals (name::names) descriptors is ts
  | .view edit ptr count::is,
    .name ty :: .name id :: .symbol "=" :: .symbol "{" :: .name p :: .symbol "," ::
    .name n :: .symbol "}" :: .symbol ";" :: rest => do
    guard (ty == descriptor edit && Scalar.Lexer.identifier id && p == ptr && n == count)
    locals (id::names) (id::descriptors) is rest
  | _,_ => none

private def reserved := Guards.helpers ++ ["vv_bytes","vv_mutbytes","vv_addr_range","uint64_t","uint8_t","size_t"]

private def distinct (sig : Signature) (target : String) (descriptors tmp cached : List String) :=
  let args := sig.inputs.flatMap Input.names
  let ptr := if sig.result.isSome then [] else sig.outputs.map Scalar.Variable.name
  allDistinct (sig.name :: target :: args ++ ptr ++ descriptors ++ tmp ++ cached ++ reserved)

private def editedActual (edited : String → Bool) (a : Scalar.Actual) : Option Scalar.Actual := do
  match a.place with
  | .deref (.name name) =>
    guard (edited name && !a.pointer)
    return ⟨.name name,false⟩
  | .name name =>
    unless edited name do return a
    guard (!a.pointer)
    return ⟨.name name,true⟩
  | _ => none

def workerCall (sig : Signature) (cached : List String) (ts : Tokens) (edits : List String) :
    Option (Scalar.Parser.Tuple.Call × Tokens) := do
  let (inputs,descriptors,ts) ← locals [] [] sig.inputs ts
  let (call,ts) ← Scalar.Parser.Tuple.caller ts
  let actuals ← if edits.isEmpty then pure call.actuals else
    Analysis.withMembers call.actuals.length edits fun edited => call.actuals.mapM (editedActual edited)
  let call := {call with actuals}
  guard (distinct sig call.target descriptors (call.staged.map Scalar.Variable.name) cached)
  guard (call.supplied inputs)
  return (call,ts)

def finish (sig : Signature) (strict : Bool) (grouped : Option Grouped)
    (cached : List String) (tests : List Test) (ts : Tokens) (edits : List String := []) : Option Wrapper := do
  let (call,ts) ← workerCall sig cached ts edits
  let out := call.staged
  guard (out.length == sig.outputs.length)
  let outputs ← out.mapM fun v =>
    if v.ty == .u64 then some Kind.word else if v.ty == .boolean then some .flag else none
  let (errors,ts) ← Scalar.Parser.Tuple.failure sig.result sig.inputs.length out ts
  guard (Scalar.Parser.Tuple.publication sig.result sig.outputs out ts)
  let modes := (sig.inputs.map Input.kind).zipWith Mode.mk (call.actuals.map Scalar.Actual.pointer)
  return ⟨sig.name,call.target,modes,outputs,sig.result.map (·.tag),tests,grouped,call.status,strict,errors,[]⟩

private def formal : Input → Objects.Public.Formal
  | .flag id => ⟨.number .flag,id,none⟩
  | .scalar id => ⟨.number (.integer Core.IntDomain.word.rep),id,none⟩
  | .view edit ptr n => ⟨.span edit "uint8_t" 1 1,ptr,some n⟩

def parse (text : String) : Option Wrapper := do
  let (sig,ts) ← declaration text
  let args := sig.inputs.flatMap Input.names ++ sig.outputs.map Scalar.Variable.name
  let (strict,ts) ← Floating.Parser.admission sig.result sig.name args ts
  let bound := Objects.Public.Parser.bound (sig.inputs.map formal)
  let (prior,ts) := Scalar.Parser.refusals bound ts
  let decline := Scalar.Parser.Tuple.decline sig.result
  let (grouped,cached,tests,ts) := tests sig decline ts
  let (after,ts) := Scalar.Parser.refusals bound ts
  let w ← finish sig strict grouped cached tests ts
  return {w with bounds := prior ++ after}

end Parser
end Public
end Vive.C.Views
