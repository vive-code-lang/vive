-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Slices
import Vive.Core.Typing
import Vive.Core.Reference.FrameOccupancy.Composition

namespace Vive.Compiler.Correspondence.Frame
open Core Reference
open Reference.FrameOccupancy

structure Source where
  signature : Vive.Source.Signature
  body : Surface.Frame.Body
  types : Surface.Frame.TypeNames := {}
  params : List String := []
  inst : List Ty := []
  resolve : String → Option String := some
  declaration : Vive.Source.Declaration := default
  expansion : Option Surface.Frame.Expansion := none
  environment : Vive.Source.FrameInterface := {}
  defaults : Surface.Frame.PlaceTypes := {}
  layouts : List Vive.Source.Module := []
  literals : Std.HashMap String Vive.Source.Declaration := {}
  byteFields : List ByteFields := []
  slice? : Option Slices.Projection := none
  imports : List Vive.Std.Library := []
  /-- A lifted worker replays the lexical body in its enclosing scope. -/
  enclosing : Option (Vive.Source.Declaration × Vive.Source.Signature) := none
  /-- Private continuation syntax after role and exit elaboration. -/
  operation? : Option Surface.Operations.Unit := none

def Source.deadlockFree (s : Source) :=
  (s.slice?.map (·.worker.deadlockFree)).getD <|
    ((s.declaration.words.drop 2).dropWhile (· == "cold")).head? == some "deadlock_free"

deriving instance DecidableEq for ChildWindow

def Source.windows (s : Source) :=
  (s.slice?.map (·.worker.childWindows)).getD []

def Source.readonly (s : Source) :=
  (s.slice?.map (·.worker.requiredReadOnly)).getD s.signature.requiredReadOnly

def Source.capabilities (s : Source) :=
  s.slice?.elim (Frontend.parseCapabilities s.imports s.signature) (fun p => pure p.worker.capabilities)

/-- Named groups are lexical declarations. Expand only their schemas,
    preserving hidden field names, nominal positions, and both states. -/
def Source.expand (s : Source) (origin : String) (lines : Array Vive.Source.Line) :
    Result Vive.Source.Declaration := do
  let decl := {s.declaration with body := lines}
  let decl := s.expansion.elim decl (Vive.Source.locateDeclaration · decl)
  if s.layouts.isEmpty then return decl
  let modules ← Frontend.Layouts.resolve ({file := some origin,declarations := #[decl]} :: s.layouts)
  let some d := modules.head!.declarations[0]? | throw "missing framed layout"
  return d

/-- The source and the checked entrance and exits use the same positions.
    Keep the named origin and the resolved exact root for the return proof. -/
structure Port where
  name : String
  ty : Ty
  entry : Bool
  yes : Bool
  no : Bool
  value : Bool
  roots : Option (LoanOrigin String)
  exact : Option Nat
  brand : Option IR.FieldIdentity
  deriving DecidableEq

def Port.live (port : Port) (ok : Bool) := if ok then port.yes else port.no

private def port (d : Proc) (s : Slot) : Port :=
  let name := (s.binding.map FormalBinding.name).getD s.name
  ⟨name,s.ty,s.live,d.liveOnExit true s,d.liveOnExit false s,d.valueInputs.contains name,s.origins,
    s.exactRoot?.bind (fun n => (Check.slotIndex d n).toOption),s.brand⟩

def Source.slot (s : Source) (name ty : String) (live : Bool) : Result Slot := do
  let raw := s.types.resolve ty
  let parts := raw.splitOn "@"
  let origins ← match parts.tail with
    | [] => pure none
    | [field] => match field.splitOn "&" with
      | [a,b] => pure (some (.product a b))
      | [_] =>
        let first :: more := field.splitOn "|" | throw "missing loan origin"
        pure (some (.choices first more ()))
      | _ => throw "unsupported loan product"
    | _ => throw "unsupported loan declaration"
  let scope ← s.environment.calls.aliasScope.elim (pure {}) (·.get)
  let t ← Core.TypeScope.resolve scope s.params parts.head!
  return {name,ty := t.subst (s.params.zip s.inst),live,origins}

def Source.ports (s : Source) : Result (List Port) := do
  if let some projection := s.slice? then
    let d := projection.specialize s.inst
    return d.args.map (port d)
  let sig := s.signature
  let formals := sig.formals
  if sig.entry.any (· matches .group _) then throw "missing frame layout"
  let names := formals.map (·.name)
  let retains := fun (f : Vive.Source.Formal) (e : Vive.Source.Exit) =>
    f.byValue || (e.inheritEntry && f.live) || e.fields.any fun field =>
      (field.splitOn ":").head? == some f.name && !(field.endsWith ":vacant")
  let decl := {s with inst := []}
  let args ← formals.mapM fun f => decl.slot f.name ((f.type <|> sig.resultType f.name).getD "word") f.live
  let args := Frontend.Header.resultOrigins sig args
  let sub := s.params.zip s.inst
  return formals.zipWith (fun f a =>
    ⟨f.name,a.ty.subst sub,f.live,retains f sig.ok,retains f sig.err,f.byValue,a.origins,
      a.exactRoot?.bind (fun n => names.idxOf? n),f.brand⟩) args

structure Contract (s : Source) (q : CheckedProc) where
  authored : List Port
  parsed : s.ports = .ok authored
  same : authored = q.decl.args.map (port q.decl)
  readonly : s.readonly = q.decl.requiredReadOnly
  grants : s.capabilities.toOption = some q.decl.capabilities
  protocol : s.deadlockFree = q.decl.deadlockFree
  children : s.windows = q.decl.childWindows

def contract (s : Source) (q : CheckedProc) : Result (Contract s q) :=
  match parsed : s.ports with
  | .error e => .error e
  | .ok ps =>
    if same : ps = q.decl.args.map (port q.decl) ∧ s.readonly = q.decl.requiredReadOnly ∧
        s.capabilities.toOption = some q.decl.capabilities ∧
        s.deadlockFree = q.decl.deadlockFree ∧ s.windows = q.decl.childWindows then
      .ok ⟨ps,parsed,same.1,same.2.1,same.2.2.1,same.2.2.2.1,same.2.2.2.2⟩
    else .error "source and checked parameter types, exit ownership, loan roots or capabilities differ"

theorem Contract.returned {i : Nat} {f : Port} (cert : Contract s q)
    (actual : Composition.Returned q.decl args ok slots)
    (field : cert.authored[i]? = some f) :
    slots[i]?.join.isSome = f.live ok ∧
    (∀ t, f.ty = .ref t → f.entry = true → f.roots = none → f.live ok = true → slots[i]?.join = args[i]?.join) ∧
    (∀ t j, f.ty = .ref t → f.exact = some j → f.live ok = true → Composition.Anchored q.decl args j →
      ∃ parent child, args[j]?.join = some parent ∧ slots[i]?.join = some (.reference child) ∧
        Composition.Projection parent (.reference child)) := by
  rw [cert.same,List.getElem?_map] at field
  simp only [Option.map_eq_some'] at field
  obtain ⟨slot,get,rfl⟩ := field
  have live : (port q.decl slot).live ok = q.decl.liveOnExit ok slot := by cases ok <;> rfl
  rw [live]
  refine ⟨actual.present i slot get,?_,?_⟩
  · intro t ty owned noRoot held
    exact actual.preserved i slot t get ty noRoot owned held
  · intro t j ty root held
    change (slot.exactRoot?.bind _) = some j at root
    cases borrow : slot.exactRoot? <;> simp [borrow] at root
    rename_i n
    exact actual.origin i slot t n j get ty borrow (by cases h : Check.slotIndex q.decl n <;> simp_all [Except.toOption]) held

/-- Even when a host effect has no Reference semantics, an abstract
    return in the typed graph satisfies the author's declared exit. -/
theorem Contract.checkedExit (cert : Contract s q) (typed : Typing.WellTyped p root notes)
    (path : Typing.Reached p root notes q pc) (fetch : q.code[pc]? = some (.ret ok))
    (field : cert.authored[i]? = some f) :
    ∃ state : Typing.Point, notes.point q.decl.name pc = some state ∧
      Typing.Returns (Typing.env p q.decl notes.plan) state.frame ok ∧
      Typing.Holds state.frame i (f.live ok) ∧
      ∃ slot : Slot, q.decl.args[i]? = some slot ∧ slot.ty = f.ty ∧ slot.origins = f.roots := by
  obtain ⟨state,atPC,done⟩ := Typing.checked_return (Typing.check_iff.mpr typed) path fetch
  rw [cert.same,List.getElem?_map] at field
  simp only [Option.map_eq_some'] at field
  obtain ⟨slot,get,rfl⟩ := field
  have inside := (List.getElem?_eq_some_iff.mp get).1
  have atSlot : q.decl.slots[i]? = some slot := by
    simpa only [Proc.slots,List.getElem?_append_left inside] using get
  have holds := done (slot,i) (by
    apply List.mem_zipIdx_iff_getElem?.mpr
    simpa [Typing.env] using atSlot)
  simp only [Typing.env,inside,↓reduceIte] at holds
  refine ⟨state,atPC,done,?_,slot,get,rfl,rfl⟩
  cases ok <;> exact holds.1

end Vive.Compiler.Correspondence.Frame
