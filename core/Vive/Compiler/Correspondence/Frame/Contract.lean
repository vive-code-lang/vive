-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Header
import Vive.Frontend.Layouts
import Vive.Source.FrameInterface
import Vive.Source.Signature.Labels
import Vive.Surface.Frame.Observations
import Vive.Surface.Frame.Body
import Vive.Core.ByteFields
import Vive.Core.Check.Operands
import Vive.Core.IR.Program
import Vive.Compiler.Correspondence.ProviderEquality
import Vive.Compiler.Correspondence.Slices

/-! Recover a frame's lexical call targets and declared ports before
    reading a body or comparing a Reference return. -/
namespace Vive.Compiler.Correspondence.Frame
open Core

/-- All readers of the source graph share one index. Its keys and field
    order come from the retained frame declarations. -/
structure Schemas where
  modules : List Vive.Source.Module := []
  index : Thunk (Result FrameSyntax.Index) := Thunk.mk fun _ => FrameSyntax.index <$> Frontend.Layouts.frames modules
  exact : index.get = (FrameSyntax.index <$> Frontend.Layouts.frames modules) := by rfl

def Schemas.scope (schemas : Schemas) (file : String) : Result Frontend.Layouts.Scope := do
  let names := ((schemas.modules.find? (·.file == some file)).map (·.frameNames)).getD []
  return {toIndex := ← schemas.index.get, names := .ofList names}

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
  /-- Final record identities are available when interpreting ports and
      instructions. Elaboration keeps protected names until then. -/
  declaredTypes : Option (Thunk (Result TypeScope)) := environment.calls.aliasScope.map (·.resolved)
  defaults : Surface.Frame.PlaceTypes := {}
  inheritedProgress : Bool := false
  layouts : Schemas := {}
  literals : Std.HashMap String Vive.Source.Declaration := {}
  byteFields : List ByteFields := []
  slice? : Option Slices.Projection := none
  imports : List Vive.Std.Library := []
  /-- A lifted worker replays the lexical body in its enclosing scope. -/
  enclosing : Option (Vive.Source.Declaration × Vive.Source.Signature) := none

/-- Derive physical operands from the written signature before reading
    its body. The declaration retains the labels used by callers. -/
def Source.operandNames (s : Source) : Source :=
  {s with signature := s.signature.relabel Vive.SourceSlots.operandName
          body := {s.body with logical := s.body.logical.operandNames}}

/-- Use the type tuple selected by the closed call graph. -/
def Source.specialize (s : Source) (args : List Ty) : Source :=
  {s with inst := args}

def Source.typeArguments (s : Source) (ts : List String) : Result (List Ty) := do
  let scope ← s.declaredTypes.elim (pure {}) (·.get)
  let types ← ts.mapM (scope.resolve s.params)
  return types.map (·.subst (s.params.zip s.inst))

def Source.invocation (s : Source) (target : String) : Result (String × List Ty) := do
  let (n,ts) ← Surface.Frame.qualifiedApplication (s.types.call target)
  let some callee := s.resolve n | throw s!"unknown lexical callee '{n}'"
  return (callee,← s.typeArguments ts)

def Source.resolveCounts (s : Source) (counts : Array Surface.Frame.CountLoop) : Result (Array Surface.Frame.CountLoop) :=
  counts.mapM fun loop => do
    let some (offsets,payload) := loop.tables | return loop
    let tables := ((← s.invocation offsets).1,(← s.invocation payload).1)
    return {loop with tables := some tables}

def Source.deadlockFree (s : Source) :=
  s.inheritedProgress || (s.slice?.map (·.worker.deadlockFree)).getD
    (((s.declaration.words.drop 2).dropWhile (· == "cold")).head? == some "deadlock_free")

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
  if s.layouts.modules.isEmpty then return decl
  -- Recover the written header first. Render body cuts using the expanded roles.
  let decl := if lines.isEmpty then decl else
    {decl with sourceSlots := s.signature.protectedSlots.map Prod.swap ++ decl.sourceSlots}
  let scope ← s.layouts.scope origin
  let d ← Frontend.Layouts.expandDeclaration scope origin decl
  unless d.procedure.any Frontend.Layouts.needsType do return d
  -- The retained schemas have no procedure bodies. Infer from this declaration.
  let facts := Frontend.Layouts.collectFacts [{file := some origin, declarations := #[d]}]
  return Frontend.Layouts.annotate facts origin d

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

def Port.ofSlot (d : Proc) (s : Slot) : Port :=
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
  let scope ← s.declaredTypes.elim (pure {}) (·.get)
  let t ← Core.TypeScope.resolve scope s.params parts.head!
  return {name,ty := t.subst (s.params.zip s.inst),live,origins}

def Source.ports (s : Source) : Result (List Port) := do
  if let some projection := s.slice? then
    let d := projection.specialize s.inst
    return d.args.map (Port.ofSlot d)
  -- A lifted editor inherits lexical layouts and retains its written frame.
  let sig ← if s.signature.entry.any (· matches .group _) then do
      if s.layouts.modules.isEmpty then throw "missing frame layout"
      let decl ← s.expand (s.declaration.header.file.getD "") #[]
      let some p := decl.procedure | throw "missing frame layout"
      pure p.frame
    else pure s.signature
  let sig := if sig.protectedSlots.isEmpty then sig else sig.relabel Vive.SourceSlots.operandName
  let formals := sig.formals
  let names := formals.map (·.name)
  let decl := {s with inst := []}
  let args ← sig.withTypes fun typeOf => formals.mapM fun f => decl.slot f.name ((typeOf f).getD "word") f.live
  let args := Frontend.Header.resultOrigins sig args
  let sub := s.params.zip s.inst
  return sig.ok.withLive fun yes => sig.err.withLive fun no =>
    formals.zipWith (fun f a =>
      ⟨f.name,a.ty.subst sub,f.live,yes f,no f,f.byValue,a.origins,
        a.exactRoot?.bind (fun n => names.idxOf? n),f.brand⟩) args

structure Contract (s : Source) (q : CheckedProc) where
  authored : List Port
  parsed : s.ports = .ok authored
  same : authored = q.decl.args.map (Port.ofSlot q.decl)
  readonly : s.readonly = q.decl.requiredReadOnly
  grants : s.capabilities.toOption = some q.decl.capabilities
  protocol : s.deadlockFree = q.decl.deadlockFree
  children : s.windows = q.decl.childWindows

def contract (s : Source) (q : CheckedProc) : Result (Contract s q) :=
  match parsed : s.ports with
  | .error e => .error e
  | .ok ps =>
    if same : ps = q.decl.args.map (Port.ofSlot q.decl) ∧ s.readonly = q.decl.requiredReadOnly ∧
        s.capabilities.toOption = some q.decl.capabilities ∧
        s.deadlockFree = q.decl.deadlockFree ∧ s.windows = q.decl.childWindows then
      .ok ⟨ps,parsed,same.1,same.2.1,same.2.2.1,same.2.2.2.1,same.2.2.2.2⟩
    else .error "source and checked parameter types, exit ownership, loan roots or capabilities differ"

end Vive.Compiler.Correspondence.Frame
