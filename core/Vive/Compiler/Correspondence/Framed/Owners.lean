-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Programs

/-! S-FRAME-001. Open product ancestors in path order. Only a
    successful case adds its inverse to the cleanup stack. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Site)
open Surface.Frame (Close)

private def pattern (calls : Surface.Frame.Callables) (labels : Option (List Surface.Token))
    (fields : List String) : Core.Result (List (Option String)) := do
  let some names := labels | return fields.map fun _ => none
  let named ← fieldNames calls names fields
  unless named.length == fields.length do throw "field binding count"
  return named

private def binding (slot? : Option String) (ty : String) : Read String := do
  let some key := slot? | temporary ty
  unless (← get).hasPlace key do return ← introduce key ty
  let slot ← name key
  if (← get).types.contains slot then return slot
  introduce key ty

private def openFields (place : String) (pick : Opening) : Read Context := do
  let some ty := (← get).types[place]? | throw "expected an aggregate place"
  let shapes := (← read).source.environment.shapes
  let fields ← liftM (shapes.fields ty pick.tag)
  let ctx ← read
  let labels ← liftM (pattern ctx.calls pick.labels (fields.map Prod.fst))
  if !pick.consume && ctx.calls.hasDisposer ty then
    -- Keep the finalizable owner intact. A named field also replaces
    -- any existing destination in earlier local workers' captures.
    let mut workers := ctx.localCalls
    for ((field,t),label) in fields.zip labels do
      let some key := label | continue
      let path : Surface.NamedPlace := {root := place,fields := [pick.site.token field],ty := t}
      let s ← get
      let old := s.scope.names.place key
      if s.hasPlace key && s.types.contains old then
        effect pick.site "clear" [old]
        for (name,alias) in s.scope.fieldNames do
          if alias.root == old then
            let target := {alias with root := path.root,fields := path.fields ++ alias.fields}
            modify fun st => {st with scope := st.scope.bindPlace name target}
        workers := workers.map fun _ fn =>
          {fn with actuals := fn.actuals.map fun (n,mode) =>
            (if n == old then path.spelling else n,mode)}
      modify fun st => {st with scope := st.scope.bindPlace key path}
    return {ctx with localCalls := workers}
  let parts ← (fields.zip labels).mapM fun ((field, fieldTy), label) => do
    let slot ← binding label fieldTy
    modify fun s =>
      let projections := s.scope.names.projections.insert (place ++ "." ++ field) slot
      {s with scope := {s.scope with names := {s.scope.names with projections}}}
    return slot
  match pick.tag with
  | none =>
    effect pick.site "unpack" (place :: parts)
    register pick.site ("pack" :: place :: parts) (!pick.consume)
  | some tag =>
    let tag := SourceSlots.operandName tag
    effect pick.site "case" (place :: tag :: parts) .propagate
    register pick.site ("inject" :: place :: tag :: parts) (!pick.consume)
  modify fun s => {s with scope.openings := s.scope.openings.insert place (pick.site.line,pick.consume)}
  return ctx

def Scope.install (s : Scope) (target : String) : Scope :=
  {s with rescue := Rescue.install target}

theorem install_boundary (s : Scope) (handler : String) :
    Boundary (s.install handler).closing (markOf s.closing) (s.install handler).rescue.closing :=
  .install s.closing

theorem enter_boundary {s : Scope} (b : Boundary s.closing keep s.rescue.closing)
    (step : Close) (fresh : step.id ≠ keep) :
    Boundary (s.enter step).closing keep (s.enter step).rescue.closing :=
  .enter step fresh b

def openRecord (header : Phrase) (body : Read Unit) : Read Unit := scopedBody do
  let pick ← liftM (header.read (← syntaxContext) Opening.parse)
  let root :: rest := (← name pick.path).splitOn "." | throw "expected an aggregate place"
  request root (if pick.consume && rest.isEmpty then .take else .edit)
  let mut place := root
  for field in rest do
    discard <| openFields place {site := pick.site,consume := false,path := place}
    let some next := (← get).scope.names.projections[place ++ "." ++ field]? | throw "unknown product field"
    place := next
  let context ← openFields place pick
  withReader (fun _ => context) body

/-- Closing a lexical block reinstates its original restoration
    boundary and leaves every emitted action in the surrounding plan. -/
theorem nested_scope (body : Read α) (ctx : Context) (outer : Environment)
    (run : ((nested body).run ctx).run outer = .ok (a, out)) :
    out.scope = outer.scope ∧
      ∃ child, (body.run ctx).run outer.inside = .ok (a, child) ∧
        out.program = child.program ∧ out.pending = child.pending := by
  change ((body.run ctx).run outer.inside >>= fun p =>
    Except.ok (p.1, {p.2 with scope := outer.scope, editor? := p.2.resumeEditor outer.editor?})) = .ok (a, out) at run
  obtain ⟨⟨x, child⟩, got, eq⟩ := Core.Result.bind_ok run
  cases eq
  exact ⟨rfl, child, got, rfl, rfl⟩

end Vive.Compiler.Correspondence.Framed
