-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Except
import ViveProofs.CoreSyntax.Types.Expression
import ViveProofs.CoreSyntax.Resolved.Annotation
import ViveProofs.Parser.Headers.Substitution
import ViveProofs.Parser.Headers.Defaults

/-! A reusable named signature carries the checked portion after
    the name and before the sentinel. It introduces no expression. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Site Token validName)
open Vive.Surface.Frame (PlaceTypes HeaderScope)
open Vive.Surface.Frame.Logical (Header Signatures signatureHeader readSignature readNamed)

def label (ts : Array Token) := (ts[1]?.getD ts.back!).operandName.unquoted
def validLabel (ts : Array Token) :=
  let raw := (ts[1]?.getD ts.back!).operandName
  validName raw.text || (raw.text.front == '`' && Vive.Identifier.valid (label ts).text true)
def parametersOf (ts : Array Token) := ts.extract 2 (ts.size-1)

def SignatureOnly (path : String) (defaults : PlaceTypes) (ts : Array Token) (h : Header)
    (typeName? : Option Vive.Surface.TypeLookup := none) :=
  ∃ t, Procedure false none {defaults} id
    {path,tokens := ts,typeName?} h t ∧ t.pos = t.tokens.size ∧ h.annotationError? = none

theorem readSignature_iff : readSignature path ts defaults types? = .ok h ↔ SignatureOnly path defaults ts h types? := by
  simp only [readSignature,SignatureOnly,except_bind_ok_iff,Prod.exists,finish_iff,parseHeader_iff]
  constructor
  · rintro ⟨a,t,read,result⟩
    by_cases last : t.pos = t.tokens.size
    · cases names : a.annotationError? <;> simp [last,names,Vive.Surface.failAt,pure,Except.pure,bind,Except.bind] at result
      subst a
      exact ⟨t,read,last,names⟩
    · simp [last,Vive.Surface.failAt,bind,Except.bind] at result
  · rintro ⟨t,read,last,names⟩
    exact ⟨h,t,read,by simp [last,names,pure,Except.pure,bind,Except.bind]⟩

abbrev QualifiedSlot (h : Header) (ty : String) :=
  let names : Vive.Surface.Frame.TypeNames := h.headers.defaults.nominals
  let raw := ty.takeWhile (· != '@')
  ∃ origins t, CoreSyntax.Resolved.Annotation ty raw origins ∧ CoreSyntax.Types.Form (names.resolve raw) t

private theorem qualifiedSlot (ok : h.typeError? name ty = none) : QualifiedSlot h ty := by
  unfold QualifiedSlot
  simp only [←CoreSyntax.Types.read_iff]
  rcases read : Vive.Frontend.Header.annotation name ty with reason | ⟨head,roots⟩
  · simp [Header.typeError?,read,Except.bind] at ok
  have well := CoreSyntax.Resolved.annotation_iff.mp read
  have raw : ty.takeWhile (· != '@') = head := by
    rw [Text.takeWhile]
    cases well with
    | plain source | choices source _ _ _ | pair source _ _ _ => exact source.initial.symm
  rw [raw]
  cases parsed : Vive.Core.TypeExpr.read _ with
  | ok t => exact ⟨roots,t,well,rfl⟩
  | error reason => simp [Header.typeError?,read,Except.bind,parsed] at ok

theorem SignatureOnly.qualified (source : SignatureOnly path defaults ts h types?)
    (member : Vive.Source.Field.slot f ∈ h.frame.entry)
    (typed : f.type = some ty) :
    QualifiedSlot h ty := by
  obtain ⟨_,_,_,valid⟩ := source
  have ok := List.findSome?_eq_none_iff.mp (Option.or_eq_none.mp valid).1 _ member
  exact qualifiedSlot (name := f.name) (by simpa [typed] using ok)

theorem SignatureOnly.qualifiedExit (source : SignatureOnly path defaults ts h types?)
    (physical : h.frame.logical = none)
    (mask : side ∈ [h.frame.ok,h.frame.err])
    (member : w ∈ side.fields)
    (slot : ¬Vive.Source.hasMarker w '%' ∧ ¬Vive.Source.hasMarker w '@')
    (typed : Vive.Source.annotation? w = some (name,ty)) :
    QualifiedSlot h ty := by
  obtain ⟨_,_,_,valid⟩ := source
  have masks := (Option.or_eq_none.mp valid).2
  simp only [physical,Option.isSome_none,Bool.false_eq_true,if_false] at masks
  have sideOK := List.findSome?_eq_none_iff.mp masks _ mask
  have ok := List.findSome?_eq_none_iff.mp sideOK _ member
  exact qualifiedSlot (name := name) (by simpa [typed,slot.1,slot.2] using ok)

theorem SignatureOnly.plain (read : SignatureOnly path defaults ts h types?) : h.expression = #[] := by
  obtain ⟨_,⟨_,_,_,body⟩,last,_⟩ := read
  have same := body.span.tokens
  cases body with
  | physical _ _ states => cases states; rfl
  | places _ _ slots =>
    obtain ⟨_,_,_,_,tail⟩ := slots
    cases tail with
    | end_ _ => rfl
    | expression _ =>
      simp only [advance] at last same
      simp [assembly,last,same]

def Named (scope : HeaderScope) (path : String) (ts expanded : Array Token) (h : Header)
    (types? : Option Vive.Surface.TypeLookup := none) :=
  Grouped scope.signatures scope.defaults ts expanded ∧
    validLabel expanded ∧ SignatureOnly path scope.defaults expanded h types?

theorem signatureHeader_iff : signatureHeader scope path ts = .ok out ↔
    Grouped scope.signatures scope.defaults ts out ∧ validLabel out := by
  unfold signatureHeader validLabel label
  rw [except_bind_ok_iff]
  constructor
  · rintro ⟨expanded,seen,body⟩
    dsimp only at body
    split at body
    · cases body; exact ⟨grouped_iff.mp seen,by assumption⟩
    · cases body
  · rintro ⟨seen,valid⟩
    exact ⟨out,grouped_iff.mpr seen,by simp [valid,bind,Except.bind,pure,Except.pure]⟩

theorem named_iff : readNamed scope path ts types? = .ok (expanded,h) ↔ Named scope path ts expanded h types? := by
  simp only [readNamed,except_bind_ok_iff,signatureHeader_iff,readSignature_iff,pure,Except.pure,
    Except.ok.injEq,Prod.mk.injEq,Named]
  simp [and_assoc,and_comm,and_left_comm]

theorem Named.unique (a : Named scope path ts xs x types?) (b : Named scope path ts ys y types?) :
    xs = ys ∧ x = y :=
  Prod.mk.inj (Except.ok.inj ((named_iff.mpr a).symm.trans (named_iff.mpr b)))

open Vive.Surface.Frame (PublishedInputs)
open Vive.Surface.Frame.Logical (publishInputs)
open Vive.Surface.Frame.Logical.InputGroup (eligible declared binders)

private theorem checkedInputs_iff : PublishedInputs.check ps = .ok inputs ↔ ps = inputs.val := by
  unfold PublishedInputs.check
  constructor
  · split
    · intro eq; exact congrArg Subtype.val (Except.ok.inj eq)
    · intro eq; cases eq
  · rintro rfl
    simp [inputs.property]

open Vive.Surface.Frame.Logical (publicKey publicGroup Parameter)

def Installed (s : HeaderScope) (name : Token) (sig : Array Token) (h : Header) (out : HeaderScope) :=
  if eligible sig then ∃ ps : PublishedInputs, declared h = ps.val ∧
    {s with signatures := s.signatures.insert name.text {tokens := binders sig ++ publicGroup name},
            defaults.groups.own := s.defaults.groups.own.insert (none,publicKey name.text) ps} = out
  else
    let names := h.frame.formals.map (·.name)
    {s with signatures := s.signatures.insert name.text {tokens := sig,defaults := s.defaults.toHeaderRoles,names}} = out

theorem installed_iff : Vive.Surface.Frame.Logical.HeaderScope.define s n sig h = .ok out ↔ Installed s n sig h out := by
  unfold Vive.Surface.Frame.Logical.HeaderScope.define Installed
  split <;> simp [Header.signature,except_bind_ok_iff,checkedInputs_iff,pure,Except.pure]

/-- A named declaration checks its entire contract and retains the
    inputs or the roles supplied under the declaration's defaults. -/
def ScopeUpdate (s : HeaderScope) (path : String) (ts : Array Token) (out : HeaderScope)
    (typeName? : Option Vive.Surface.TypeLookup := none) :=
  let i := if Direct.word ts 1 = some "<" then Vive.Surface.Frame.Logical.Direct.afterTypes ts 1 0 else 1
  if Direct.word ts i = some ":" ∨ Direct.word ts i = some "edit" ∧ Direct.word ts (i+1) = some ":" then
    ∃ d t, SignatureDefaults s.defaults {path,tokens := ts,typeName?} d t ∧ {s with defaults := d} = out
  else
    ∃ expanded h, Named s path ts expanded h typeName? ∧ ¬s.signatures.contains (label expanded).text ∧
      Installed s (label expanded) (parametersOf expanded) h out

theorem scope_iff : Vive.Surface.Frame.Logical.signatureScope s path ts types? = .ok out ↔ ScopeUpdate s path ts out types? := by
  unfold Vive.Surface.Frame.Logical.signatureScope Vive.Surface.Frame.Logical.isDefaults ScopeUpdate
  simp only [Bool.or_eq_true,Bool.and_eq_true,Direct.word_test]
  generalize (if Direct.word ts 1 = some "<" then Vive.Surface.Frame.Logical.Direct.afterTypes ts 1 0 else 1) = i
  split
  · simp [except_bind_ok_iff,Prod.exists,finish_iff,signature_defaults_iff,pure,Except.pure,Except.ok.injEq]
  · simp only [pure_bind,except_bind_ok_iff,Prod.exists,named_iff]
    refine exists_congr fun expanded => exists_congr fun h => and_congr_right fun _ => ?_
    unfold label parametersOf
    cases used : s.signatures.contains (expanded[1]?.getD expanded.back!).operandName.unquoted.text <;>
      simp [used,Vive.Surface.failAt,installed_iff,pure,Except.pure,bind,Except.bind]

/-- A prepared file installs the same closed contract its importers see.
    Without a prepared row the ordinary declaration rules still apply. -/
theorem published_scope (s : HeaderScope) (ts : Array Token)
    (pub : ts[0]?.any (·.text == "pub") = true) :
    Vive.Surface.Frame.Logical.scopedSignature s path ts types? = .ok out ↔
    let n := ts[2]!.operandName.unquoted
    match s.defaults.issuer?.bind (·.lookup? none (n.toSite.token (publicKey n.text))) with
    | none => ScopeUpdate s path (ts.eraseIdx! 0) out types?
    | some sig => ¬s.signatures.contains n.text ∧ {s with signatures := s.signatures.insert n.text sig} = out := by
  unfold Vive.Surface.Frame.Logical.scopedSignature
  generalize ts[2]!.operandName.unquoted = n
  cases selected : s.defaults.issuer?.bind (·.lookup? none (n.toSite.token (publicKey n.text))) <;>
    cases used : s.signatures.contains n.text <;>
    simp [pub,selected,used,except_bind_ok_iff,scope_iff,Vive.Surface.failAt,pure,Except.pure]

/-- The declaring scope resolves new inputs and preserves each input
    already bound by an earlier public declaration. -/
def Published (path : String) (ts : Array Token) (defaults : PlaceTypes) (resolve : String → String) (out : PublishedInputs)
    (typeName? : Option Vive.Surface.TypeLookup := none) :=
  eligible (parametersOf ts) ∧ ∃ h, SignatureOnly path defaults ts h typeName? ∧
    ((declared h).map fun p => if p.captured then p else
      {p with ty := resolve p.ty, captured := true, typeRole? := none, opening? := p.opening?.map (Vive.Surface.Frame.Logical.captureOpening typeName? resolve)}) = out.val

theorem publishInputs_iff : publishInputs path ts defaults resolve types? = .ok out ↔ Published path ts defaults resolve out types? := by
  unfold publishInputs Published parametersOf
  cases eligible (ts.extract 2 (ts.size - 1)) <;>
    simp [except_bind_ok_iff,readSignature_iff,checkedInputs_iff,Vive.Surface.failAt]

open Vive.Surface.Frame.Logical (SignatureTemplate signatureAt)
open Std (HashMap HashSet)

def role (d : Vive.Surface.Frame.HeaderRoles) (name : String) :=
  (d.lookup name, d.editInputs.contains name, d.inputOpenings[name]?)

/-- A whole signature supplies exactly the roles of its declared names.
    Any additional result still sees the surrounding declaration group. -/
theorem signature_role (sig : SignatureTemplate) (caller : PlaceTypes) (n : String) :
    role (sig.bind caller).toHeaderRoles n =
      if n ∈ sig.names ∧ (sig.defaults.lookup n).isSome then role sig.defaults n else role caller.toHeaderRoles n := by
  dsimp only [SignatureTemplate.bind]
  generalize sig.names = names
  induction names generalizing caller with
  | nil => simp
  | cons name names ih =>
    rw [List.foldl_cons,ih]
    dsimp only [Vive.Surface.Frame.Logical.bindRole]
    simp only [List.mem_cons]
    by_cases later : n ∈ names ∧ (sig.defaults.lookup n).isSome
    · simp [later.1,later.2]
    rw [if_neg later]
    by_cases same : n = name
    · subst name
      cases selected : sig.defaults.lookup n with
      | none => simp
      | some ty =>
        cases edit : sig.defaults.editInputs.contains n <;>
        cases opening : sig.defaults.inputOpenings[n]? <;>
          simpa [role,edit,opening,Vive.Surface.Frame.HeaderRoles.lookup,HashMap.getElem?_erase] using selected.symm
    · simp only [same,false_or,if_neg later]
      cases sig.defaults.lookup name with
      | none => rfl
      | some ty =>
        cases sig.defaults.editInputs.contains name <;>
        cases sig.defaults.inputOpenings[name]? <;>
          simp [role,Vive.Surface.Frame.HeaderRoles.lookup,HashMap.getElem?_erase,HashMap.getElem?_insert,
            HashSet.contains_insert,HashSet.contains_erase,Ne.symm same]

/-- Even a slot absent on both exits takes its declared width and access. -/
theorem slot_role (h : Header) (ts : Array Token) (defaults : Vive.Surface.Frame.HeaderRoles)
    (caller : PlaceTypes) (f : Vive.Source.Formal)
    (entry : .slot f ∈ h.frame.entry) (typed : (defaults.lookup f.name).isSome) :
    role ((h.signature ts defaults).bind caller).toHeaderRoles f.name = role defaults f.name := by
  have member : f.name ∈ (h.signature ts defaults).names :=
    List.mem_map.mpr ⟨f,List.mem_filterMap.mpr ⟨.slot f,entry,rfl⟩,rfl⟩
  exact (signature_role (h.signature ts defaults) caller f.name).trans (if_pos ⟨member,typed⟩)

/-- Expansion and slot binding use exactly the same declaration. -/
theorem selected_role (read : Replaced table caller ts i tokens (some (sig,trailing))) (defaults : PlaceTypes) :
    Vive.Surface.Frame.Logical.signatureFor? table caller (signatureAt ts (i+1)).1 = some sig ∧
    role (sig.bind defaults).toHeaderRoles n =
      if n ∈ sig.names ∧ (sig.defaults.lookup n).isSome then role sig.defaults n else role defaults.toHeaderRoles n :=
  ⟨read.selection.1,signature_role sig defaults n⟩

open Vive.Surface.Frame (InputScope)
open Vive.Surface.Frame.Logical (signatureFor?)

def sibling? (table : Signatures) (name : Token) :=
  table[name.text]?.bind fun s => s.tokens[0]?.map (·.toSite)

/-- In an ordinary scope an imported contract is selected by its visible path. -/
theorem imported_signature (table : Signatures) (defaults : PlaceTypes) (name : Token)
    (active : defaults.issuer? = some issuer) (ordinary : issuer.origin? name.toSite none = none)
    (absent : table[name.text]? = none) (found : issuer.lookup? none name = some sig) :
    signatureFor? table defaults name = some sig := by
  simp [signatureFor?,Id.run,active,ordinary,absent,found]

theorem local_signature (table : Signatures) (defaults : PlaceTypes) (name : Token)
    (local_ : table[name.text]? = some sig)
    (supplied : ∀ issuer ∈ defaults.issuer?, issuer.origin? name.toSite (sibling? table name) = none) :
    signatureFor? table defaults name = some sig := by
  cases at_ : defaults.issuer? with
  | none => simp [signatureFor?,Id.run,at_,local_]
  | some issuer =>
    have no := supplied issuer (by simp [at_])
    simp [sibling?,local_] at no
    simp [signatureFor?,Id.run,at_,local_,no]

/-- Provider selection includes absence. No caller declaration or
    imported group can supply a missing literal. -/
theorem issued_signature (table : Signatures) (defaults : PlaceTypes) (name : Token)
    (active : defaults.issuer? = some issuer) (owns : issuer.origin? name.toSite (sibling? table name) = some origin) :
    signatureFor? table defaults name = issuer.lookup? (some origin) name := by
  unfold sibling? at owns
  simp [signatureFor?,active,owns,Id.run]

theorem issued_input (id : String × Nat) (name : Token) (a b : InputScope) (issued : name.role = .issuedInput id)
    (same : a.own[(some id,name.text)]? = b.own[(some id,name.text)]?)
    (imports : a.inherited? = b.inherited?) : a.at? name = b.at? name := by
  simp only [InputScope.at?,Vive.Surface.Frame.InputKey.ofToken,InputScope.find?,issued,same,imports]

theorem contract_input (sig : SignatureTemplate) (caller : PlaceTypes) (name : Token)
    (bound : name.role = .signatureInput i) :
    (sig.bind caller).groups.at? name = sig.bound[i]?.map Except.ok := by
  simp only [InputScope.at?,bound,SignatureTemplate.bind]

open Vive.Surface.Frame (TypeNames deferred)

/-- A client cannot declare the identity of a free type variable. -/
theorem variable_private (name : String) : ¬ Vive.Identifier.valid (Vive.Core.TypeExpr.parameterPrefix ++ name) true := by
  intro valid
  have first := ((Grammar.Lexical.name_iff _ true).mp valid).initial
  change Grammar.Lexical.Initial '#' at first
  exact (show ¬ Grammar.Lexical.Initial '#' by unfold Grammar.Lexical.Initial; decide) first

theorem free_variable (env : TypeNames) (valid : Vive.Identifier.valid name true)
    (free : env.lookup? name = none) (ordinary : Vive.Core.reservedTypeName name = false) :
    env.captureName name raw = Vive.Core.TypeExpr.parameterPrefix ++ name := by
  simp [TypeNames.captureName, TypeNames.variable?, valid, free, ordinary]

theorem nominal_capture (env : TypeNames) (known : env.lookup? name = some key)
    (ordinary : Vive.Core.reservedTypeName name = false) :
    env.captureName name raw = key := by
  simp [TypeNames.captureName, known, ordinary]

/-- An ordinary shared name with no lexical declaration cannot be
    supplied implicitly by a later procedure's binder. -/
theorem role_missing (known : String → Bool) (resolve : Vive.Surface.TypeLookup) (site : Site)
    (ordinary : Vive.Core.reservedTypeName n = false) (valid : Vive.Identifier.valid n true)
    (absent : known n = false) (literal : resolve site n = some n) :
    Vive.Surface.Frame.sharedTypes known resolve site n = none := by
  simp [Vive.Surface.Frame.sharedTypes,guard,literal,ordinary,valid,absent]

/-- An explicit binder at its own origin always wins over lexical additions. -/
theorem role_bound (s : Vive.Surface.Cursor) (resolve : Vive.Surface.TypeLookup)
    (known : String → Bool) (params : List Vive.Surface.Token) (decl : Vive.Surface.Token) (site : Site)
    (found : params.find? (·.text == n) = some decl) (origin : resolve.parameter decl.toSite site n = some n) :
    let source := {s with typeName? := some (Vive.Surface.Frame.sharedTypes known resolve)}
    (Vive.Surface.Frame.Logical.roleCursor params source).typeName?.bind (fun r => r site n) =
      some (Vive.Core.TypeExpr.parameterPrefix ++ n) := by
  have present : params.isEmpty = false := by cases params <;> simp_all
  simp [Vive.Surface.Frame.Logical.roleCursor,present,found,Vive.Surface.Frame.sharedTypes,origin]

theorem deferred_scope (resolve : Vive.Surface.TypeLookup) (site : Site) (known : resolve site name = some key) :
    (deferred resolve).counts = resolve.counts ∧ deferred resolve site name = some key := by
  refine ⟨rfl,?_⟩
  change (resolve site name <|> TypeNames.variable? name) = _
  rw [known]; rfl

theorem deferred_variable (resolve : Vive.Surface.TypeLookup) (site : Site)
    (missing : resolve site name = none) :
    deferred resolve site name = TypeNames.variable? name := by
  change (resolve site name <|> TypeNames.variable? name) = _
  rw [missing]; rfl

theorem bound_variable (params : List String) (v : Substring)
    (marked : name.dropPrefix? Vive.Core.TypeExpr.parameterPrefix = some v) :
    TypeNames.bindVariable ns params name raw = if v.toString ∈ params then v.toString else raw := by
  simp [TypeNames.bindVariable, marked]

theorem bound_nominal (ns : Vive.Surface.Frame.TypeBindings) (params : List String)
    (known : ns[name]? = some name) (shadow : name ∈ params)
    (ordinary : name.dropPrefix? Vive.Core.TypeExpr.parameterPrefix = none) :
    TypeNames.bindVariable ns params name raw = Vive.Core.TypeExpr.nominalPrefix ++ name := by
  simp [TypeNames.bindVariable,ordinary,TypeNames.shadowed?,guard,shadow,known]

theorem signature_annotation (s : Vive.Surface.Cursor) (t : Vive.Surface.SignatureTypes)
    (shared : s.signatureTypes? = some t) (first : t.first ≤ s.pos) (last : s.pos < t.stop) :
    Vive.Surface.Frame.Logical.annotationScope s = ({s with typeName? := t.lookup?},t.names) := by
  simp [Vive.Surface.Frame.Logical.annotationScope,shared,first,last]

theorem added_annotation (s : Vive.Surface.Cursor) (t : Vive.Surface.SignatureTypes)
    (shared : s.signatureTypes? = some t) (outside : s.pos < t.first ∨ t.stop ≤ s.pos) :
    Vive.Surface.Frame.Logical.annotationScope s = (s,{}) := by
  rcases outside with first | last
  · simp [Vive.Surface.Frame.Logical.annotationScope,shared,Nat.not_le.mpr first]
  · simp [Vive.Surface.Frame.Logical.annotationScope,shared,Nat.not_lt.mpr last]

/-- Instantiation changes a type and the site introducing an input. It
    keeps every selector and its lexical origin. -/
theorem bound_inputs (d : PlaceTypes) (site : Vive.Surface.Site) (ps : List Vive.Surface.Frame.Logical.Parameter) :
    Vive.Surface.Frame.Logical.bindInputs d site ps =
      ps.map (fun p => {p with
        ty := TypeNames.instantiate (d.shadowing d.parameters) d.parameters p.ty
        opening? := p.opening?.map fun b => {b with target := site.forwarded b.target.text}}) := by
  unfold Vive.Surface.Frame.Logical.bindInputs
  split
  · rename_i unchanged
    obtain ⟨empty,none⟩ := Bool.and_eq_true_iff.mp unchanged
    refine (List.map_id ps).symm.trans (List.map_congr_left ?_)
    intro p member
    have missing := List.all_eq_true.mp none p member
    cases p; simp_all [TypeNames.instantiate]
  · rfl

/-- Binding a worker preserves the file's lookup and the borrowed token interval. -/
theorem private_borrow {p : PlaceTypes} {lookup : Vive.Surface.TypeLookup} (original : p.lexical? = some lookup)
    (declared : (p.bindParams params).parameters.isEmpty = false) (s : Vive.Surface.Cursor)
    (span : Vive.Surface.SignatureTypes) (local_ : span.inherited = false) :
    let roles := p.bindParams params
    Vive.Surface.Frame.Logical.bindSignature? {s with signatureTypes? := some span} roles =
      some {span with names := roles.shadowing roles.parameters, lookup? := some lookup} := by
  have saved : (p.bindParams params).lexical? = some lookup := by
    unfold PlaceTypes.bindParams
    split <;> exact original
  simp [Vive.Surface.Frame.Logical.bindSignature?,declared,saved,guard,local_]

theorem inherited_scope (s : Vive.Surface.Cursor) (p : PlaceTypes) (site : Site)
    (span : Vive.Surface.SignatureTypes) (shared : s.signatureTypes? = some span)
    (inherited : span.inherited) (typed : p.parameters.isEmpty = false) :
    let binders := Vive.Surface.Frame.parameterSites s.tokens p.parameters
    Vive.Surface.Frame.Logical.headerBinders s site p.parameters = p.parameters.map (fun n => (n,site)) ∧
    Vive.Surface.Frame.Logical.bindSignature? s p =
      some {span with lookup? := s.typeName?.map (Vive.Surface.TypeLookup.shadow binders)} := by
  simp [Vive.Surface.Frame.Logical.headerBinders,Vive.Surface.Frame.Logical.bindSignature?,shared,inherited,typed,guard]

private instance : LawfulBEq Vive.Core.TypeBound where
  eq_of_beq := by intro a b h; cases a <;> cases b <;> first | rfl | contradiction
  rfl := by intro a; cases a <;> rfl

/-- Every required parameter and bound is present in the enclosing declaration. -/
theorem nested_scope (h : Vive.Surface.Frame.Logical.Header) (decl outer : Vive.Core.ProcedureName)
    (parsed : Vive.Core.declaredProc h.declaration.procedure.get!.name = .ok decl) :
    h.suppliedBy outer ↔ (∀ n ∈ decl.params, n ∈ outer.params) ∧ (∀ b ∈ decl.bounds, b ∈ outer.bounds) := by
  simp [Vive.Surface.Frame.Logical.Header.suppliedBy,parsed,Except.toOption,List.all_eq_true]

end ViveProofs.Parser.Headers
