-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Tree
import Vive.Core.IR.ValueType
import Vive.Surface.Frame.ConstructorShape

namespace Vive.Surface.Host
open Core (Ty)

inductive Step where
  | field (site : Site) (record member : String) (ty : Ty)
  | index (site : Site) (position : Expr) (ty : Ty)
  | length (site : Site)
  deriving Inhabited, Repr

def Step.type : Step → Ty
  | .field _ _ _ ty | .index _ _ ty => ty
  | .length _ => .word

/-- A temporary accessor result can carry type arguments omitted by the host layout. -/
def Step.spelling (step : Step) (calls : Frame.Callables) (shapes : Frame.RecordShapes)
    (parent : Option String) : String :=
  let written := if !calls.erasesArguments then none else match step with
    | .field _ record member _ => shapes.hostField? record member
    | .index .. => (parent.bind shapes.indexed?).map Prod.snd
    | .length _ => none
  written.getD (calls.hostStorage step.type)

structure Path where
  root : Token
  steps : Array Step
  type : Ty
  deriving Inhabited, Repr

def aggregate (ty : Ty) : Bool := ty matches .host (.record _) | .host (.slice _)

private inductive Pending where
  | done
  | field (key : Token) (next : Pending)
  | index (site : Site) (position : Expr) (next : Pending)

def resolve (lookupField : String → String → Except String Ty) (locals : String → Option Ty)
    (expr : Expr) : Except String (Option Path) :=
  walk .done expr
where
  advance (p : Path) : Pending → Except String (Option Path)
    | .done => .ok (some p)
    | .index site i rest => do
      let .host (.slice e) := p.type | throw "host indexing requires a checked slice"
      let elem := Ty.host e.type
      advance {p with type := elem, steps := p.steps.push (.index site i elem)} rest
    | .field name rest => do
      match p.type with
      | .host (.slice _) =>
        unless name.text == "len" do throw "host slice only exposes len"
        advance {p with type := .word, steps := p.steps.push (.length name.toSite)} rest
      | .host (.record record) =>
        let ty ← lookupField record name.text
        advance {p with type := ty, steps := p.steps.push (.field name.toSite record name.text ty)} rest
      | _ => throw "host path intermediates require a checked host record"

  walk (steps : Pending) : Expr → Except String (Option Path)
    | .name t => do
      let some ty := if t.isColumn then none else locals t.text | return none
      unless aggregate ty do return none
      advance ⟨t,#[],ty⟩ steps
    | .field base name => walk (.field name steps) base
    | .index base site i => walk (.index site i steps) base
    | _ => pure none

end Vive.Surface.Host
