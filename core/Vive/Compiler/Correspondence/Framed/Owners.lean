-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Programs

/-! S-FRAME-001. Record fields become places in declaration order.
    On ordinary completion only edited records are reassembled. A
    propagated refusal reassembles consumed and edited records up
    to the currently installed handler. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Site)
open Surface.Frame (OpenRecord)

private def pattern (words : Phrase) (fields : List String) : Core.Result (List (Option String)) := do
  match words with
  | [] => return fields.map fun _ => none
  | k :: rest =>
    unless k.val.text == "as" do throw "expected a field binding pattern"
    let named ← forwarded (rest.map fun p => Surface.Frame.symbolText p.val) fields id
    unless named.length == fields.length do throw "field binding count"
    return named.map some

private def binding (slot? : Option String) (ty : String) : Read String := do
  let some key := slot? | temporary ty
  let slot ← name key
  if (← get).types.contains slot then return slot
  introduce key ty

private def fields (place : String) (words : Phrase) : Read (List String) := do
  let some ty ← typeOf place | throw "expected a record place"
  let fields ← liftM ((← read).source.environment.shapes.fields ty)
  let labels ← liftM (pattern words (fields.map Prod.fst))
  (fields.zip labels).mapM fun ((field, fieldTy), label) => do
    let slot ← binding label fieldTy
    modify fun s =>
      let projections := s.scope.names.projections.insert (place ++ "." ++ field) slot
      {s with scope := {s.scope with names := {s.scope.names with projections}}}
    return slot

def Scope.enter (s : Scope) (r : OpenRecord) : Scope :=
  {s with opened := r :: s.opened, rescue := s.rescue.enter r}

def Scope.install (s : Scope) (target : String) : Scope :=
  {s with rescue := Rescue.install target}

theorem install_boundary (s : Scope) (handler : String) :
    Boundary (s.install handler).opened s.opened.length (s.install handler).rescue.records :=
  .install s.opened

theorem enter_boundary {s : Scope} (b : Boundary s.opened depth s.rescue.records) (r : OpenRecord) :
    Boundary (s.enter r).opened depth (s.enter r).rescue.records :=
  .enter r b

def openRecord (site : Site) (header : Phrase) (body : Read Unit) : Read Unit := nested do
  let kind :: token :: words := header | throw "expected a record place"
  let consume := kind.val.text == "move"
  unless consume || kind.val.text == "edit" do throw "expected edit or move"
  let key := Surface.Frame.symbolText token.val
  let root ← name key
  request root (if consume then .take else .edit)
  let parts ← fields key words
  let owner := OpenRecord.mk root parts consume
  effect site "unpack" (root :: parts)
  modify fun s => {s with scope := s.scope.enter owner}
  body
  if !consume then pack site owner

/-- Closing a lexical block reinstates its original restoration
    boundary and leaves every emitted action in the surrounding plan. -/
theorem nested_scope (body : Read α) (ctx : Context) (outer : Environment)
    (run : ((nested body).run ctx).run outer = .ok (a, out)) :
    out.scope = outer.scope ∧
      ∃ child, (body.run ctx).run outer.inside = .ok (a, child) ∧
        out.program = child.program ∧ out.pending = child.pending := by
  change ((body.run ctx).run outer.inside >>= fun p => Except.ok (p.1, {p.2 with scope := outer.scope})) = .ok (a, out) at run
  obtain ⟨⟨x, child⟩, got, eq⟩ := Core.Result.bind_ok run
  cases eq
  exact ⟨rfl, child, got, rfl, rfl⟩

end Vive.Compiler.Correspondence.Framed
