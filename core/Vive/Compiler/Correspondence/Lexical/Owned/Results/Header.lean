-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Schema
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Program

/-!
# The lexical declaration supplies both sides of the contract

The payload starts after the parameter lanes. Its layout belongs
to the original source type environment and the stored record
declarations. A checked result applies its schema at precisely
that position. An input profile can use each parameter’s own
declared type.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)

structure Header (records : List Core.Record) (src : Expression.Source) where
  frame : Marked.Body.Interface
  found : Marked.Body.interface src = .ok frame
  schema : Schema
  result : Schema.read src.types records src.fn.result = .ok schema

def header (records : List Core.Record) (src : Expression.Source) : Core.Result (Header records src) :=
  match a : Marked.Body.interface src with
  | .error why => .error why
  | .ok frame =>
    match b : Schema.read src.types records src.fn.result with
    | .error why => .error why
    | .ok schema => .ok ⟨frame,a,schema,b⟩

def argument (types : Surface.TypeEnv) (mode : Surface.ParamMode) (ty : Surface.Ty) (i : Nat) : Place :=
  if Marked.physical types ty && mode == .view then .deref (.slot i) else .slot i

def Header.parameter {src : Expression.Source} (_ : Header rs src) (field : Marked.Body.Parameter) :=
  (Schema.read src.types rs field.ty).toOption.map (·.render (argument src.types field.mode field.ty) field.slot)

def hostParam (fields : HostValues.Catalog) (field : Marked.Body.Parameter) : Option (Format Place) :=
  match field.ty with
  | .host _ | .hostSlice _ => some (Format.only (.slot field.slot) (.host fields (HostValues.surface field.ty)))
  | _ => none

def Header.input (head : Header rs src) : Profile Place :=
  head.frame.params.filterMap head.parameter ++ head.frame.params.filterMap (hostParam (HostValues.catalog src.types))

def Header.grants (head : Header rs src) : Profile Place :=
  (Exact.loans src head.frame).filterMap head.parameter

def Header.spec (head : Header rs src) (typed : Bool) : Contract :=
  let grants := if typed then head.grants else []
  ⟨if typed then head.input else [], fun ok => if ok then head.schema.render .slot head.frame.ports.tag :: grants else grants⟩

def empty : Contract := ⟨[],fun _ => []⟩
def unrestricted : Rules := fun _ => empty

theorem unconstrained : Supplied p supply unrestricted owner := by
  intro name args m h bit out n k _ _ _
  simp [Rules.after,unrestricted,empty,Agrees,Profile.holds]

def Verified (p : Exact.Program) (name : String) (spec : Contract) (providers : Rules) :=
  ∀ {σ} {supply : Supply σ} {args m h b out n k owner}, Supplied p supply providers owner →
    Agrees spec.input owner args → Exact.Produces p supply name args m h b out n k → Agrees (spec.output b) owner out

structure Certificate (p : Exact.Program) (name : String) (providers : Rules := unrestricted) where
  src : Expression.Source
  source : p.source name = some src
  header : Header p.records src
  typed : Bool
  valid : Verified p name (header.spec typed) providers

namespace Certificate
variable (proof : Certificate p name providers)

def inputs (owner : Nominal) := Agrees (proof.header.spec proof.typed).input owner

def accepts (owner : Nominal) (out : Slots) := proof.header.schema.accepts owner out .slot proof.header.frame.ports.tag

theorem result (ok : proof.inputs owner args) (given : Supplied p supply providers owner)
    (run : Exact.Produces p supply name args m h true out n k) : proof.accepts owner out :=
  proof.valid given ok run _ (List.Mem.head _)

theorem words (ok : proof.inputs owner args) (given : Supplied p supply providers owner)
    (run : Exact.Produces p supply name args m h true out n k)
    (free : Marked.physical proof.src.types proof.src.fn.result = false)
    (ordinary : proof.src.types.isResource proof.src.fn.result = false)
    (ann : Lexical.Shape.read proof.src.types proof.src.fn.result = .ok shape) :
    ∃ ws, readAt .slot out proof.header.frame.ports.tag shape.width = ws.map wrapped ∧ shape.contains ws := by
  have payload := proof.result ok given run
  have same : proof.header.schema = Schema.copy shape :=
    Except.ok.inj (proof.header.result.symm.trans (Schema.read_copy free ordinary ann))
  unfold accepts at payload
  rw [same] at payload
  exact (Schema.copied _).mp payload

end Certificate

end Vive.Compiler.Correspondence.Lexical.Owned.Results
