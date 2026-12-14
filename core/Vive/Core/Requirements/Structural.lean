-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Lookup
import Vive.Core.IR.Slot
import Vive.Core.DeferredIndex
import Vive.Analysis.Reachable.Fold

namespace Vive.Core

/-- A structural permission either finishes here, follows a store's element,
    or collects obligations from the fields of a nominal specialization. -/
inductive ParamStep where
  | done (params : List String := [])
  | element (ty : Ty)
  | fields (members : List Field)

abbrev ParamStep.expand : Option ParamStep → Except String (List Ty)
  | none => .error ""
  | some (.done _) => .ok []
  | some (.element e) => .ok [e]
  | some (.fields fs) => .ok (fs.map Field.ty)

abbrev ParamStep.names : Option ParamStep → List String
  | some (.done ps) => ps
  | _ => []

def ParamStep.children (step : Ty → Option ParamStep) (t : Ty) := ParamStep.expand (step t)

def ParamStep.parameters (step : Ty → Option ParamStep) (t : Ty) := ParamStep.names (step t)

/-- Visit each reachable specialization once, in field order. Keep one
    compiled traversal for all structural permission queries. -/
@[noinline] def ParamStep.collect (step : Ty → Option ParamStep) (t : Ty) : Option (List String) :=
  (Analysis.Reachable.collectFromRoots [t] step expand names).toOption.map List.eraseDups

/-- Answer leaf queries without building a worklist. -/
@[macro_inline] def Ty.collectParams (step : Ty → Option ParamStep) (t : Ty) : Option (List String) :=
  match step t with
  | none => none
  | some (.done ps) => some ps
  | _ => ParamStep.collect step t

/-- Transferring a value gives one worker custody. Sharing gives several
    workers read access to the same reachable representation. -/
inductive ThreadAccess where
  | transfer | share
  deriving BEq

def ThreadAccess.stepWith (access : ThreadAccess) (lookup : String → Option Record) : Ty → Option ParamStep
  | .boolean | .word | .octet | .integer _ | .fp _ => some (.done [])
  | .destinations t | .destination t => if access == .transfer then some (.element t) else none
  | .owner => if access == .transfer then some (.done []) else none
  | .var name => some (.done [name])
  | .array _ t | .cell t | .buf t | .slots t => some (.element t)
  | .named name args => do
    let r ← lookup name
    let explicit := match access with
      | .transfer => r.mobile
      | .share => r.derives.contains .share
    guard <| (explicit || (!r.isPrivate && !r.isResource)) &&
      !r.isHostOwned && !r.isHostView && r.vtable.isEmpty &&
      r.anchor.isNone && r.pairedFields.isNone && (access == .transfer || r.allocator.isNone)
    return .fields (r.fieldsAt args)
  | _ => none

@[inline] def ThreadAccess.step (access : ThreadAccess) (rs : List Record) :=
  access.stepWith (findDecl? rs Record.name)

/-- The payloads that a nominal declaration permits the caller to use. -/
@[macro_inline] def ParamStep.value (fields : String → List Ty → Option (List Field)) : Ty → Option ParamStep
  | .boolean | .word | .octet | .integer _ | .fp _ | .host _ => some (.done [])
  | .var n => some (.done [n])
  | .array _ e => some (.element e)
  | .named name args => ParamStep.fields <$> fields name args
  | _ => none

@[macro_inline] def Ty.useFields (t : Ty) (fields : String → List Ty → Option (List Field)) :=
  t.collectParams (ParamStep.value fields)

@[macro_inline] def ValueUse.step (use : ValueUse) (lookup : String → Option Record) : Ty → Option ParamStep :=
  if use == .share then ThreadAccess.share.stepWith lookup else
  ParamStep.value fun name args => do
    let r ← lookup name
    guard (r.derives.contains use && !r.isResource && !r.isHostOwned &&
      r.anchor.isNone && r.pairedFields.isNone)
    return r.fieldsAt args

@[macro_inline] def Ty.useParams (records : List Record) (use : ValueUse) (t : Ty) :=
  t.collectParams (use.step (findDecl? records Record.name))

/-- Disposing a polymorphic value requires disposal of the parameters it
    contains. A declared resource has no implicit disposer. -/
def Ty.dropStepWith (record? : String → Option Record) : Ty → Option ParamStep
    | .host _ | .boolean | .word | .octet | .integer _ | .fp _ | .owner | .span | .bytes | .mutbytes | .packedBytes .. | .view .. | .ref _ | .slice _ => some (.done [])
    | .var n => some (.done [n])
    | .destination _ | .destinations _ => none
    | .array _ e | .arrayPrefix _ e | .cell e | .buf e | .slots e | .compact e => some (.element e)
    | .named name args => do
      let r ← record? name
      if r.isResource then none else if r.isHostOwned then do
        discard r.hostBinding
        return .done []
      else return .fields (r.fieldsAt args)

@[inline] def Ty.dropStep (rs : List Record) := Ty.dropStepWith (findDecl? rs Record.name)

def Ty.dropParams (rs : List Record) (ty : Ty) := ty.collectParams (Ty.dropStep rs)

def Ty.hostOwnedBinding (rs : List Record) : Ty → Option HostOwnedBinding
  | .named name [] => (rs.find? (·.name == name)).bind (·.hostBinding)
  | _ => none

/-- Store descriptors do not embed their element payload in the descriptor. -/
def Ty.inlineFields (rs : List Record) : Ty → Option ParamStep
  | .array _ e | .arrayPrefix _ e => some (.element e)
  | .named name args =>
    match rs.find? (·.name == name) with
    | some r => if r.isHostOwned then none else some (.fields (r.fieldsAt args))
    | none => some (.done [])
  | _ => some (.done [])

def Ty.embedsHostOwned (rs : List Record) (t : Ty) : Bool :=
  (!t.isScalar && (rs.findM? (m := Id) (·.isHostOwned)).isSome) &&
    (t.collectParams (Ty.inlineFields rs)).isNone

def Slot.canForget (s : Slot) : Bool :=
  s.derivedForget.isSome || (s.ty.useParams [] .forget).isSome

abbrev TypeQuery {α : Type} (inspect : Ty → α) := {get : Ty → α // get = inspect}

abbrev TypeQuery.nominals {α : Type} (_rs : List Record) (inspect : Ty → α) : TypeQuery inspect :=
  ⟨inspect,rfl⟩

/-- Evaluate a selected key once. Misses still use the defining query. -/
@[inline] def TypeQuery.memo {α β : Type} (rows : List β) (key : β → Ty)
    (select : Ty → Bool) (inspect : Ty → α) : TypeQuery inspect :=
  let cell := fun t => {x // x = inspect t}
  let idx := deferredIndex fun _ => rows.foldl (init := ({} : Std.DHashMap Ty fun t => Thunk (cell t))) fun acc row =>
    let t := key row
    if select t then acc.insert t (Thunk.mk fun _ => ⟨inspect t,rfl⟩) else acc
  let get := fun (t : Ty) =>
    match (if select t then idx.get.get? t else none) with
    | some e => e.get
    | none => (⟨inspect t,rfl⟩ : cell t)
  ⟨fun t => (get t).val,funext fun t => (get t).property⟩

private def TypeQuery.indexed {α : Type} (rs : List Record) (inspect : Ty → α) : TypeQuery inspect :=
  memo rs (fun r => .named r.name []) (· matches .named _ []) inspect

@[csimp] private theorem TypeQuery.nominals_eq : @TypeQuery.nominals = @TypeQuery.indexed := by
  funext α rs query
  exact Subtype.ext (indexed rs query).property.symm

abbrev ForgetQuery (rs : List Record) := TypeQuery (Ty.useParams rs .forget)

def Slot.resolveUses (records : List Record) (s : Slot) (forget : ForgetQuery records := ⟨_,rfl⟩) : Slot :=
  {s with derivedForget := if s.ty matches .named .. | .array .. then forget.val s.ty else none}

end Vive.Core
