-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations.Map
import Vive.Source.FileNames
import Vive.Surface.Frame.CallScope.Methods
import Vive.Surface.Frame.CodeNames.Data
import Vive.Surface.Frame.Interface
import ViveProofs.CoreSyntax.Layouts.Order
import ViveProofs.CoreSyntax.Linked.Sites

/-! An explicit method selection does not depend on the receiver's
    inherent methods or on additional implementations. -/
namespace ViveProofs.CoreSyntax.Import.Methods
open Vive
open Surface.Frame (Callables Codes FileScope TableKind TableScope ModuleSite TypeNames interfaceTarget? qualifiedMember?)
open Source (FileNames)
open Source.Targets (name bound)

/-- A matching link-name prefix alone cannot redirect a call. -/
theorem unrelated_namespace (s : Callables) (q f : String)
    (ordinary : s.memberTarget? (s.nominals.call f) = none)
    (other : ∀ c, s.own[q ++ name (s.nominals.call f)]? = some c → c.qualifier ≠ q) :
    s.resolveTarget q f = .ok (s.nominals.call f) := by
  have miss : (s.own[q ++ name (s.nominals.call f)]?).any (·.qualifier == q) = false := by
    cases h : s.own[q ++ name (s.nominals.call f)]? with
    | none => rfl
    | some c => simp [other c h]
  simp only [Callables.resolveTarget,Callables.namespaceTarget,ordinary,miss,Bool.false_eq_true,↓reduceIte]
  repeat first | rfl | split

/-- A selected name stays bound when the caller gains a namespace sibling. -/
theorem selected_worker (s : Callables) (q f : String) (scope : FileScope)
    (ordinary : s.memberTarget? (s.nominals.call f) = none)
    (home : s.fileScope = some scope)
    (selected : scope.selections.contains (name (s.nominals.call f))) :
    s.resolveTarget q f = .ok (s.nominals.call f) := by
  simp only [Callables.resolveTarget,Callables.namespaceTarget,ordinary,home,Option.any_some,selected,Bool.or_true,
    Bool.false_eq_true,↓reduceIte]
  repeat first | rfl | split

/-- A named table retains its target and bound offsets. -/
theorem indexed_worker {s : Callables} {root : Surface.Token} {key label : String} {kind : TableKind}
    (codes : Codes) (known : String → Option TableKind) (field? : Option String)
    (ordinary : root.isColumn = false)
    (path : field?.elim root.text (fun f => root.text ++ "." ++ f) = label)
    (symbol : (((s.scopeAt? root.toSite).map (·.tables) <|> s.fileScope.map (·.tables)).bind
      (·[label]?)) = some key)
    (worker : s.tables.workers[key]? = some kind) :
    let item : Surface.Frame.TableRead := {target := {root with text := bound key},kind}
    s.indexedTable? codes known root field? false = .ok (some {item with kind := kind.mapOffsets bound}) := by
  cases field? <;> simp at path <;>
    simp [Callables.indexedTable?,TableScope.worker?,ordinary,path,symbol,worker,pure,Except.pure,bind,Except.bind]

/-- A column reads its parent's worker despite a dotted scalar alias. -/
theorem indexed_column {s : Callables} {root : Surface.Token} {parent field : String} {kind : TableKind}
    (codes : Codes) (known : String → Option TableKind) (ns : FileScope)
    (caller : s.scopeAt? root.toSite = none) (selected : root.isColumn = true)
    (scope : s.fileScope = some ns) (owner : ns.tables[root.text]? = some parent)
    (worker : s.tables.workers[parent ++ "." ++ field]? = some kind) :
    let item : Surface.Frame.TableRead := {target := {root with text := bound (parent ++ "." ++ field)},kind}
    s.indexedTable? codes known root (some field) place = .ok (some item) := by
  simp [Callables.indexedTable?,TableScope.worker?,TableScope.readColumn,TableScope.field?,
    Surface.ColumnName.qualified,caller,selected,scope,owner,worker,pure,Except.pure,bind,Except.bind]

/-- Without a registered worker, the selected catalog supplies the column. -/
theorem catalog_worker {tables : TableScope} {cs : Codes} {root : Surface.Token}
    {read : Surface.Frame.TableRead}
    (external : tables.field? symbols root field = none)
    (lexical : cs.indexedTable? root field = .ok (some read)) :
    tables.readColumn symbols cs root field = .ok {read with target := {read.target with text := bound read.target.text}} := by
  simp [TableScope.readColumn,external,lexical,pure,Except.pure,bind,Except.bind]
  rfl

theorem issued_worker (s : Callables) (t : Surface.Token) (worker : Surface.Frame.Callable)
    (owner candidate : ModuleSite) (authored : s.owner? t.toSite = some owner) :
    (s.insertLocal t worker).issued (Surface.Frame.localWorkerKey t.text) candidate ↔
      owner.file = candidate.file ∧ owner.instance? = candidate.instance? := by
  simp [Callables.insertLocal,Callables.insert,Callables.issued,authored]

/-- Selecting a distinct worker is independent of a lexical binding. -/
theorem local_preserves_worker (s : Callables) (t : Surface.Token) (worker : Surface.Frame.Callable)
    (key : String) (different : key ≠ Surface.Frame.localWorkerKey t.text) :
    (s.insertLocal t worker).find? key = s.find? key := by
  simp [Callables.find?,Callables.insertLocal,Callables.insert,Std.HashMap.getElem?_insert,Ne.symm different]
  rfl

def Sibling (s : Callables) (owner : ModuleSite) (name : String) :=
  ∃ key c, s.firstTarget? name none = some (key,c) ∧ s.issued key owner

/-- An interface literal selects the whole sibling group or the issuing
    file's methods. An unrelated protocol in the caller cannot join it. -/
theorem issuer (s : Callables) (owner : ModuleSite) (name : String) (scope : s.scopeOf? owner = some ns) :
    let member := Callables.protocolMember? (s.protocolScope? name (some owner)) name
    (Sibling s owner name ∧ ∀ m, member m = some (name ++ "_" ++ m)) ∨
    (¬Sibling s owner name ∧ ∀ m, member m = ns.procedures[name ++ "_" ++ m]?.map bound) := by
  cases first : s.firstTarget? name none with
  | none => simp [Callables.protocolScope?,Callables.protocolMember?,Sibling,first,scope]
  | some pair =>
    obtain ⟨key,c⟩ := pair
    cases local_ : s.issued key owner <;>
      simp [Callables.protocolScope?,Callables.protocolMember?,Sibling,first,scope,local_]

/-- An accepted implementation or descriptor binds every declared sibling
    in order, including the exact method key from the selected scope. -/
theorem complete {s : Callables} {site : Source.Line} {protocol : String}
    (accepted : Surface.Frame.Interface.contract s site protocol = .ok group) :
    let scope? := s.protocolScope? protocol (s.owner? (.atPosition site.number site.column))
    ∃ key first, s.firstTarget? protocol scope? = some (key,first) ∧
      group.associated = first.typeParams.tail! ∧
      Layouts.Matches (fun m entry =>
        entry.1 = m ∧ Callables.protocolMember? scope? protocol m = some entry.2.1 ∧
        s.find? entry.2.1 = some entry.2.2) first.frame.member.get!.siblings group.methods := by
  unfold Surface.Frame.Interface.contract at accepted
  dsimp only at accepted ⊢
  split at accepted
  next key first found =>
    obtain ⟨methods,read,rest⟩ := Core.Result.bind_ok accepted
    cases rest
    refine ⟨key,first,found,rfl,Layouts.Matches.mapM ?_ read⟩
    intro m entry done_
    split at done_
    next target selected =>
      split at done_
      next c visible =>
        split at done_ <;> cases done_
        exact ⟨rfl,selected,visible⟩
      next => cases done_
    next => cases done_
  next => cases accepted

/-- Qualification requires a visible interface and an actual sibling.
    An unrelated procedure with the flattened spelling cannot qualify. -/
theorem visible_iff : interfaceTarget? groups spelling = some target ↔
    ∃ owner member args members, qualifiedMember? spelling = some (owner,member,args) ∧
      groups[owner]? = some members ∧ member ∈ members ∧ target = owner ++ "_" ++ member ++ args := by
  constructor
  · intro hit
    unfold interfaceTarget? at hit
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some.mp hit
    obtain ⟨⟨owner,member,args⟩,parse,hit⟩ := Option.bind_eq_some.mp hit
    obtain ⟨_,visible,key⟩ := Option.bind_eq_some.mp hit
    cases members : groups[owner]? with
    | none => simp [members,guard] at visible
    | some siblings =>
      refine ⟨owner,member,args,siblings,parse,members,?_,?_⟩
      · simpa [members,guard] using visible
      · exact (Option.some.inj key).symm
  · rintro ⟨owner,member,args,siblings,parse,group,member_,rfl⟩
    have filled : groups.isEmpty = false := by
      cases empty : groups.isEmpty
      · rfl
      exact False.elim (Std.HashMap.isEmpty_iff_forall_not_mem.mp empty owner
        (by simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,group]))
    simp [interfaceTarget?,filled,parse,group,member_,guard]

/-- Imports that preserve the one named group cannot change qualification. -/
theorem qualification (groups more : Source.Protocols)
    (same : ∀ g m ts, qualifiedMember? spelling = some (g,m,ts) → groups[g]? = more[g]?) :
    interfaceTarget? groups spelling = interfaceTarget? more spelling := by
  apply Option.ext
  intro target
  change interfaceTarget? groups spelling = some target ↔ interfaceTarget? more spelling = some target
  rw [visible_iff,visible_iff]
  constructor
  · rintro ⟨g,m,ts,ms,parse,h,rest⟩
    exact ⟨g,m,ts,ms,parse,(same _ _ _ parse).symm.trans h,rest⟩
  · rintro ⟨g,m,ts,ms,parse,h,rest⟩
    exact ⟨g,m,ts,ms,parse,(same _ _ _ parse).trans h,rest⟩

open Surface.Frame (Associations) in
/-- A type parameter cannot select an implementation for a nominal
    receiver with the same spelling. -/
theorem distinct_receiver (ordinary : Core.TypeExpr.nominalName? n = none) :
    Associations.receiverKey (.var n) ≠ Associations.receiverKey (.named n []) := by
  intro same
  have lengths := congrArg String.length same
  simp [Associations.receiverKey,Core.TypeExpr.nominalKey,Core.Ty.spell,ordinary] at lengths
  exact (by decide : Core.TypeExpr.parameterPrefix.length ≠ 0) lengths

/-- Protected and ordinary names of a receiver select the same method. -/
theorem fixed_receiver {s : Callables}
    (left : s.storageType? a = some first) (right : s.storageType? b = some second)
    (fixed : first.referent = .named key args) (known : second.referent = .named owner args')
    (protected_ : Core.TypeExpr.nominalName? key = some owner)
    (ordinary : Core.TypeExpr.nominalName? owner = none) :
    s.methodTarget? site a spelling = s.methodTarget? site b spelling := by
  simp [Callables.methodTarget?,Core.TypeExpr.nominalKey,left,right,fixed,known,protected_,ordinary]

/-- Type arguments are the only part of the application still to resolve. -/
def application (types : TypeNames) (spelling target : String) :=
  let stem := name spelling
  if stem == spelling then target else types.call (target ++ spelling.drop stem.length)

theorem selected {s : Callables} (hit : s.selectedMethod? (s.scopeAt? site) (name spelling) = some target) :
    s.methodTarget? site ty spelling = some (application s.nominals spelling target) := by
  simp only [Callables.methodTarget?,hit,application,Linked.TargetPositions.spelling]
  rfl

theorem caller {s : Callables} (local_ : s.scopeAt? site = none)
    (choice : s.methods[name spelling]? = some (n,line)) :
    s.methodTarget? site ty spelling =
      some (application s.nominals spelling ((s.memberTarget? n).getD n)) := by
  apply selected
  simp [local_,Callables.selectedMethod?,choice]

theorem template {s : Callables} {ns : FileNames} (scope : s.scopeAt? site = some (ns.definition choices))
    (choice : choices[name spelling]? = some (n,line)) :
    s.methodTarget? site ty spelling =
      some (application s.nominals spelling (bound (ns.symbol ((interfaceTarget? ns.protocols n).getD n)))) := by
  apply selected
  simp [scope,Callables.selectedMethod?,FileNames.definition,
    FileNames.methodBindings,Analysis.Associations.lookup_map,choice]

/-- The authored import name wins even if a fragment uses a private
    storage name. A missing export cannot enable a receiver call. -/
theorem qualified {s : Callables} {t : Surface.Token}
    (member : qualifiedMember? t.text = some (key,op,args))
    (parts : key.splitOn "." = root :: fields)
    (owned : s.scopeAt? t.toSite = some scope)
    (bound : scope.imports.contains ((t.privateSpelling? root).getD root)) :
    s.receiverTarget? (m := Except String) shapes t cursor typeOf indexedType = .ok none := by
  simp [Callables.receiverTarget?,Callables.receiverPath?,Callables.moduleQualifier,
    guard,member,parts,owned,bound] <;> rfl

/-- The same qualification prevents a nested call from writing to a local byte view. -/
theorem qualified_write {s : Callables} {t : Surface.Token}
    (parts : t.text.splitOn "." = [root,"write"])
    (owned : s.scopeAt? t.toSite = some scope)
    (bound : scope.imports.contains ((t.privateSpelling? root).getD root)) :
    s.byteWriter? (m := Except String) t place typeOf = .ok none := by
  by_cases writer : t.text.endsWith ".write"
  all_goals simp [Callables.byteWriter?,Callables.moduleQualifier,writer,parts,owned,bound] <;> rfl

end ViveProofs.CoreSyntax.Import.Methods
