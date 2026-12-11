-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Interface
import Vive.Analysis.Unseen
import Vive.Core.Result

/-! Follow forwarding declarations to their public targets while
    preserving the defining owner of each parameter and result type. -/
namespace Vive.Surface.Package

/-- Keep the familiar package-qualified spelling when it selects the
    intended owner here. A collision uses its full registry origin. -/
def reexportQualifier (s : Scope) (here owner : Interface) : String :=
  if (s.binding? here owner.qualifiedName).toOption.any (·.origin == owner.origin) then owner.qualifiedName
  else owner.origin

def reexportName (scope : Scope) (source from_ : Interface) (n : Token) : Result Token := do
  if let some (owner,label) := scope.builtin? from_ n.text then
    return {n with text := builtinSpelling source owner label}
  let (owner,d) ← scope.type from_ n.text
  if owner.origin == source.origin then return {n with text := d.name.text}
  return {n with text := reexportQualifier scope source owner ++ "." ++ d.name.text}

def reexported (scope : Scope) (source from_ : Interface) (t : TypeRef) : Result TypeRef := do
  let reference := reexportName scope source from_
  match t with
  | .named n => return .named (← reference n)
  | .result ok err => return .result (← reference ok) (← reference err)
  | .host _ => return t

structure ExportState where
  signatures : Std.HashMap String Member := {}
  active : Std.HashSet String := {}

structure ForwardTarget where
  owner : Interface
  callee : String
  bindings : Array (Token × Expr)

def forwardTarget (scope : Scope) (m : Interface) (name : String) (d : Decl) : Result ForwardTarget := do
  let .function {body := .forwarding t bindings,..} := d.value | throw "invalid forwarding declaration"
  let some (qualifier,callee) := qualified t.text | throw s!"{m.path}:{t.line}: forwarding requires an imported public function"
  let some targetName := m.imports[qualifier]? | throw s!"{m.path}:{t.line}: qualification requires an import of {qualifier}"
  let owner ← scope.module? targetName
  owner.checkVisibility callee (m.procedureSite name).1 t.toSite true
  return ⟨owner,callee,bindings⟩

def forwardMember (scope : Scope) (m : Interface) (d : Decl) (route : ForwardTarget) (target : Member) : Result Member := do
  let bound := Std.HashSet.ofList (route.bindings.toList.map (·.1.text))
  let mut params := #[]
  for p in target.params do
    unless bound.contains p.name.text do
      params := params.push {p with type := some (← reexported scope m route.owner p.type.get!)}
  return {name := d.name,public := true,params,result := ← reexported scope m route.owner target.result,
          effects := target.effects,exits := #[]}

private def owners (s : Scope) := default :: s.modules.toList.map Prod.snd

private theorem imported_owner {s : Scope} (run : s.module? n = .ok m) : m ∈ owners s := by
  unfold Scope.module? at run
  split at run <;> try contradiction
  rename_i key _
  cases Except.ok.inj run
  rw [Std.HashMap.getElem!_eq_getD_default,Std.HashMap.getD_eq_getD_getElem?]
  cases hit : s.modules[key]? with
  | none => exact .head _
  | some module => exact .tail _ (List.mem_map.mpr ⟨(key,module),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hit,rfl⟩)

private theorem target_owner (run : forwardTarget scope m n d = .ok r) : r.owner ∈ owners scope := by
  unfold forwardTarget at run
  repeat' first
    | (cases Except.ok.inj run; apply imported_owner; assumption)
    | obtain ⟨_,_,run⟩ := Vive.Core.Result.bind_ok run
    | split at run
    | contradiction

private def candidates (s : Scope) := (owners s).flatMap fun m => m.forwards.keys.map (memberName m.package m.name)

open Classical in
private noncomputable def remaining (s : Scope) (m : Interface) (seen : Std.HashSet String) :=
  (if m ∈ owners s then 0 else 1, (Analysis.unseen (candidates s) seen).length)

private theorem smaller (here : m.forwards[name]? = some d) (fresh : ¬seen.contains (memberName m.package m.name name))
    (path : forwardTarget scope m name d = .ok r) :
    Prod.Lex (· < ·) (· < ·) (remaining scope r.owner (seen.insert (memberName m.package m.name name)))
      (remaining scope m seen) := by
  unfold remaining
  rw [if_pos (target_owner path)]
  by_cases owner : m ∈ owners scope
  · rw [if_pos owner]
    have claimed : name ∈ m.forwards.keys := by
      simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,here]
    have key : memberName m.package m.name name ∈ candidates scope :=
      List.mem_flatMap.mpr ⟨m,owner,List.mem_map.mpr ⟨name,claimed,rfl⟩⟩
    exact .right _ (Analysis.unseen_insert_lt key fresh)
  · rw [if_neg owner]
    exact .left _ _ (by decide)

/-- Each import enters the finite module table with one more alias active.
    Completed signatures are shared by later requests. -/
def forwarded (scope : Scope) (m : Interface) (name : String) :
    StateT ExportState (Except String) Member := fun st => do
  if let some f := m.members[name]? then return (f,st)
  let key := memberName m.package m.name name
  if let some f := st.signatures[key]? then return (f,st)
  match here : m.forwards[name]? with
  | none => throw s!"{m.path}: unknown or private member {m.name}.{name}"
  | some d =>
    if busy : st.active.contains key then throw s!"{m.path}:{d.name.line}: cyclic forwarding declarations are unsupported"
    else
      match path : forwardTarget scope m name d with
      | .error e => throw e
      | .ok route =>
        have _decreases := smaller here busy path
        let (target,next) ← forwarded scope route.owner route.callee {st with active := st.active.insert key}
        let f ← forwardMember scope m d route target
        return (f,{next with active := next.active.erase key,signatures := next.signatures.insert key f})
termination_by st => remaining scope m st.active
decreasing_by exact _decreases

/-- Resolve each local forwarding against the original import scope,
    sharing the memo with later modules. -/
def closeMembers (s : Scope) (m : Interface) (state : ExportState) : Result (Interface × ExportState) := do
  let (members,next) ← m.forwards.foldM (fun (members,prior) name _ => do
    let (f,next) ← forwarded s m name prior
    return (members.insert name f,next)) (m.members,state)
  return ({m with members},next)

/-- A public forwarding has the same interface as its imported target, minus
    arguments supplied by the alias. Types keep their defining module's identity. -/
def closeExports (s : Scope) (modules : Array Interface) : Result (Scope × Array Interface) := do
  let mut result := s
  let mut closed := #[]
  let mut state : ExportState := {}
  for m in modules do
    let (m,next) ← closeMembers s m state
    state := next
    result := {result with modules := result.modules.insert m.origin m}
    closed := closed.push m
  return (result,closed)

end Vive.Surface.Package
