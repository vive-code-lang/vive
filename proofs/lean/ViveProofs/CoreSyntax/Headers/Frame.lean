-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Headers.Walk
import ViveProofs.CoreSyntax.File.Mixed
import ViveProofs.CoreSyntax.Frame.Proper

/-! The frame returned for a physical file is the result of an
    indexed lexical header walk. Optional family expansion sets
    the source used for cache keys and remaps callable origins. -/
namespace ViveProofs.CoreSyntax.Headers
open Vive.Source (HeaderBindings Line FrameSource FrameInterface frameHeaders prepareFrame expandFrame)
open Vive.Source.Headers (State Context)
open Vive.Surface.Frame (Callables TypeNames Expansion TemplateScope Codes)
open Header (bind_iff)
open Vive.Surface (Site TypeLookup)

/-- A literal spread reads its provider's catalog even when the caller
    declares a collection of the same name. A generated sibling is local. -/
theorem spreadOrigin (b : HeaderBindings) (site : Site) (name : String) (caller : Codes)
    (found : b.sites[site.sourceLine-1]?.bind (·.owner? site.sourceColumn) = some owner) :
    (b.spread? file site name).getD caller =
      if owner.instance?.any (fun i =>
        b.issued.codes[name]?.any (fun src => src.call? == some (owner.file,i) && (decide (file = some owner.file) || src.line < b.offset + site.sourceLine)) ||
        b.issued.tables[name]?.any (fun src => src.call? == some (owner.file,i) && (decide (file = some owner.file) || src.line < b.offset + site.sourceLine)))
      then caller else b.books owner.file := by
  cases pos : owner.instance? <;> by_cases local_ : file = some owner.file <;>
    simp [HeaderBindings.spread?,Vive.Source.Issuers.owns,found,pos,local_,Option.all] <;> split <;> rfl

theorem spreadArgument (b : HeaderBindings) (site : Site) (name : String) (caller : Codes)
    (given : b.sites[site.sourceLine-1]?.bind (·.owner? site.sourceColumn) = none) :
    (b.spread? file site name).getD caller = caller := by
  simp [HeaderBindings.spread?,given]

theorem localParameter {types : TypeLookup} {binders : List (String × Site)}
    (bound : binders.lookup name = some decl)
    (route : types.parameter = Vive.Surface.Frame.bindParameter sites known)
    (same : Vive.Surface.Frame.sameScope sites decl site) :
    types.shadow binders site name = some name := by
  simp [TypeLookup.shadow,bound,route,Vive.Surface.Frame.bindParameter,same]

theorem missingParameter {types : TypeLookup} {binders : List (String × Site)}
    (bound : binders.lookup name = some decl)
    (route : types.parameter = Vive.Surface.Frame.bindParameter sites known)
    (foreign : ¬Vive.Surface.Frame.sameScope sites decl site) (free : known site name = none) :
    types.shadow binders site name = none := by
  simp [TypeLookup.shadow,bound,route,Vive.Surface.Frame.bindParameter,foreign,free]

/-- A nominal selected in a different scope cannot become a local parameter. -/
theorem foreignParameter {types : TypeLookup} {binders : List (String × Site)}
    (bound : binders.lookup name = some decl)
    (route : types.parameter = Vive.Surface.Frame.bindParameter sites known)
    (foreign : ¬Vive.Surface.Frame.sameScope sites decl site) (selected : known site name = some key) :
    types.shadow binders site name =
      some (if key = name then Vive.Core.TypeExpr.nominalPrefix ++ name else key) := by
  simp [TypeLookup.shadow,bound,route,Vive.Surface.Frame.bindParameter,foreign,selected]

/-- Erasing the lexical binding for a generic parameter leaves its name unchanged. -/
theorem shadowedType (s : TypeNames) (name : String) :
    (s.erase name).lookup? name = none := by
  simp [TypeNames.erase, TypeNames.lookup?]

/-- A bare entry type is accessible through its lexical binding. A
    missing binding leaves a private variable, even when the names match. -/
theorem entryBinding (s : TypeNames) (outside : s.entryTypes.contains name)
    (ordinary : Vive.Core.reservedTypeName name = false) (valid : Vive.Identifier.valid name true) :
    s.nominal? name = some ((s.lookup? name).getD (Vive.Core.TypeExpr.parameterPrefix ++ name)) := by
  have active : s.entryTypes.isEmpty = false :=
    Std.HashMap.isEmpty_eq_false_iff_exists_contains_eq_true.mpr ⟨name,outside⟩
  cases key : s.lookup? name <;>
    simp [TypeNames.nominal?,TypeNames.variable?,key,outside,ordinary,valid,active]

theorem shadowedNominal (s : TypeNames) (name : String) :
    (s.erase name).nominal? name = none := by
  simp [TypeNames.nominal?,TypeNames.erase,TypeNames.lookup?]

/-- The spelling for a temporary distinguishes a bound variable from
    a record or a named integer supplied by an earlier declaration. -/
theorem inferredTypes (s : TypeNames) (hit : s.lookup? n = some key) :
    s.spelling (.var n) = n ∧ s.spelling (.named n []) = key ∧
    ∀ d : Vive.Core.IntType, d.name? = some n → s.spelling (.integer d) = key := by
  by_cases empty : s.isEmpty
  · simp only [TypeNames.isEmpty, Bool.and_eq_true] at empty
    simp [TypeNames.lookup?, Std.HashMap.getElem?_of_isEmpty empty.1.1] at hit
  simp [TypeNames.spelling, empty, Vive.Core.Ty.spell, TypeNames.getD, hit]
  intro d name
  simp [name, hit]

/-- Binding a parameter hides just its own nominal. -/
theorem scopedTypes (s : TypeNames) (params : List String) (name : String) :
    (s.under params).lookup? name = if name ∈ params then none else s.lookup? name := by
  unfold TypeNames.under
  split
  · rename_i empty
    simp only [TypeNames.isEmpty, Bool.and_eq_true] at empty
    simp [TypeNames.lookup?, Std.HashMap.getElem?_of_isEmpty empty.1.1]
  · rename_i nonempty
    clear nonempty
    induction params generalizing s with
    | nil => simp
    | cons p ps ih =>
      rw [List.foldl_cons, ih]
      by_cases bound : name = p
      · simp [TypeNames.erase, TypeNames.lookup?, bound]
      · simp [TypeNames.erase, TypeNames.lookup?, Std.HashMap.getElem?_erase, bound, Ne.symm bound]

/-- A stored field or callee role needs protection exactly when the
    enclosing procedure shadows its declared type. -/
theorem capturedTypes (params own : List String) (known : String → Bool) (name : String) :
    ((TypeNames.captures params known).under own).lookup? name =
      if name ∉ own ∧ name ∈ params ∧ known name then
        some (Vive.Core.TypeExpr.nominalPrefix ++ name) else none := by
  rw [scopedTypes]
  by_cases bound : name ∈ own
  · simp [bound]
  simp only [bound,↓reduceIte,not_false_eq_true,true_and]
  let add := fun (s : TypeNames) n =>
    if known n then s.insert n (Vive.Core.TypeExpr.nominalPrefix ++ n) else s
  have fold (ns : TypeNames) :
      (params.foldl add ns).lookup? name = if name ∈ params ∧ known name then
        some (Vive.Core.TypeExpr.nominalPrefix ++ name) else ns.lookup? name := by
    induction params generalizing ns with
    | nil => simp
    | cons p ps ih =>
      rw [List.foldl_cons,ih]
      by_cases same : name = p
      · subst p
        by_cases declared : known name <;> simp [add,TypeNames.insert,TypeNames.lookup?,declared]
      · by_cases declared : known p <;>
          simp [add,TypeNames.insert,TypeNames.lookup?,Std.HashMap.getElem?_insert,declared,same,Ne.symm same]
  simpa [TypeNames.captures, add, TypeNames.lookup?] using fold {}

/-- A resolved integer carries its initializer's type into any receiving scope. -/
theorem integerTarget {s : Callables} {t : Vive.Surface.Token} (typed : t.role = .integer ty) :
    s.definitionTarget? qualifier t localWorker = .ok (some ty) := by
  simp [Callables.definitionTarget?, typed]
  rfl

theorem literalConversion {s : Callables} {t : Vive.Surface.Token}
    (owned : s.owner? t.toSite = some owner) (known : s.scopeOf? owner = some scope)
    (numeric : Vive.Core.primitiveConversion t.text) :
    s.definitionTarget? qualifier t localWorker =
      .ok (some (match t.role with | .integer ty => ty | _ => t.text)) := by
  simp [Callables.definitionTarget?, owned, known, numeric]
  cases t.role <;> rfl

theorem builtinType {defining client : TypeNames} (reserved : Vive.Core.reservedTypeName name) :
    defining.literal? client name = some name := by
  simp [TypeNames.literal?,reserved]

/-- Built-in type names keep their spelling. A nominal literal resolves
    to the defining scope's identity, including failure when absent. -/
theorem literalType {defining client : TypeNames} (hit : client.lookup? name = some key) :
    defining.literal? client name = if Vive.Core.reservedTypeName name then some name else defining.lookup? name := by
  unfold TypeNames.literal?
  cases defining.lookup? name <;> simp [hit,guard]
  rfl

theorem bodyType {s : Callables} (owned : s.scopeAt? site = some scope)
    (free : s.parameters.contains name = false) (hit : s.nominals.lookup? name = some key) :
    s.typeAt? site name = if Vive.Core.reservedTypeName name then some name else scope.nominals[name]? := by
  simp only [Callables.typeAt?,free,Bool.false_eq_true,↓reduceIte,owned]
  exact literalType hit

/-- For a field at a declared ordinal, the structured body can name
    its typed place exactly when the primitive resolver can see it. -/
theorem field_visible {i : Nat} (env : Callables) (origin : String)
    (bound : env.frame? marker = some (f,state))
    (proper : Schemas.Proper f) (slot : f.fields[i]? = some x) :
    (∃ p ∈ env.framePlaces origin marker, p.name = x.name ∧ p.type = x.type) ↔
      f.hides origin x.name = false := by
  have member := List.mem_of_getElem? slot
  by_cases owns : f.origin = origin <;>
    simp [Callables.framePlaces,bound,owns,Vive.FrameSyntax.Frame.hides,Id.run,List.mem_map]
  · exact ⟨_,⟨x,member,rfl⟩,rfl,rfl⟩
  · by_cases exposed : x.name ∈ f.exposed <;> simp [exposed]
    · exact ⟨_,⟨x.name,exposed,rfl⟩,rfl,(proper.exposure member exposed).symm⟩
    · rintro p seen rfl _
      exact exposed seen

open Vive.Surface.Frame (CallLayout Callable)
open Vive.Surface.Frame.CallLayout.atCut (collect)

private def roleWidth (s : Callables) (name : String) :=
  if Vive.Source.hasMarker name '%' then (s.frame? name).elim 0 (·.1.fields.length)
  else if Vive.Source.hasMarker name '@' then 0 else 1

private theorem collected {s : Callables} (read : collect s fields args acc = some row) :
    ∃ rest, row = acc.reverse ++ rest ∧ ∀ (i : Nat) slot, rest[i]? = some (.slot slot) →
      fields[((args.take i).map (roleWidth s)).sum]? = some (.slot slot) := by
  induction args generalizing fields acc with
  | nil =>
    cases fields <;> simp [collect] at read
    exact ⟨[],by simpa using read.symm,by simp⟩
  | cons n ns ih =>
    unfold collect at read
    by_cases g : Vive.Source.hasMarker n '%'
    · cases f : s.frame? n with
      | none => simp [g,f] at read
      | some pair =>
        obtain ⟨fr,state⟩ := pair
        simp [g,f] at read
        obtain ⟨rest,eq,slots⟩ := ih read
        refine ⟨.group ("%" ++ fr.key ++ state.elim "" ("." ++ ·)) :: rest,by simpa using eq,?_⟩
        intro i x at_
        cases i with
        | zero => simp at at_
        | succ i =>
          have m := slots i x (by simpa using at_)
          simpa [roleWidth,g,f,List.getElem?_drop] using m
    · by_cases h : Vive.Source.hasMarker n '@'
      · simp [g,h] at read
        obtain ⟨rest,eq,slots⟩ := ih read
        refine ⟨.capability n :: rest,by simpa using eq,?_⟩
        intro i x at_
        cases i with
        | zero => simp at at_
        | succ i =>
          have m := slots i x (by simpa using at_)
          simpa [roleWidth,g,h] using m
      · cases fields with
        | nil => simp [g,h] at read
        | cons field fields =>
          simp [g,h] at read
          obtain ⟨rest,eq,slots⟩ := ih read
          refine ⟨field :: rest,by simpa using eq,?_⟩
          intro i x at_
          cases i with
          | zero => simpa using at_
          | succ i =>
            have m := slots i x (by simpa using at_)
            simpa [roleWidth,g,h,Nat.one_add,List.getElem?_cons_succ] using m

/-- Either the original frame applies, or each projected individual is
    the same formal in the expanded input, including its brand and occupancy. -/
theorem projected_slot (s : Callables) (layout : CallLayout) (skip : Nat) (args : List String) :
    let c := layout.callee
    let result := layout.atCut s skip args
    result = layout ∨ ∃ fields row,
      c.frame.entry.flatMapM (CallLayout.atCut.expand s c.modulePath) = some fields ∧
      result.callee.frame.entry = fields.take skip ++ row ∧
      ∀ (i : Nat) slot, row[i]? = some (.slot slot) →
        fields[skip + ((args.take i).map (roleWidth s)).sum]? = some (.slot slot) := by
  dsimp only
  unfold CallLayout.atCut
  dsimp only [Id.run]
  split
  · exact .inl rfl
  split
  · exact .inl rfl
  split
  · rename_i fields expanded
    split
    · rename_i row read
      obtain ⟨rest,rfl,slots⟩ := collected read
      refine .inr ⟨fields,_,expanded,?_,by simpa only [List.getElem?_drop] using slots⟩
      split <;> simp_all [Callable.layout,Callable.atEntry]
    · exact .inl rfl
  · exact .inl rfl

/-- An indexed worker keeps the declared grants in order for any supplied storage cut. -/
theorem declared_grants (s : Callables) (bound declared : Callable) :
    let grant : Vive.Source.Field → Bool := (· matches .capability _)
    (bound.withDeclaredGrants declared s).frame.entry.filter grant = declared.frame.entry.filter grant := by
  intro grant
  unfold Callable.withDeclaredGrants
  split
  · rfl
  · change (bound.frame.entry.filter (fun x => !(grant x)) ++ declared.frame.entry.filter grant).filter grant = _
    simp [List.filter_filter,Bool.and_not_self]

def start (file : Option String) (exports : Bool) (types : HeaderBindings) (locate : Line → Line)
    (codes : Codes) : Context :=
  let typeName? := types.typeName? <|> Vive.Surface.Frame.Dimension.pending? types.types
  {types with file,exportedOnly := exports,locate,imported := codes,typeName?}

def frame (text : String) (types : HeaderBindings) (out : State) : FrameSource :=
  let s := out.scope
  let calls := Vive.Source.bindWorkers text s.calls
  let frames := Std.HashMap.ofList (s.frames.rev.map fun f =>
    let key := types.types.getD f.name f.name
    (key,{f with key}))
  {headers := out.headers,procedures := s.procedures,inferred := out.inferred,interfaces := out.interfaces,privateTables := s.privateTables,privateCases := s.privateCases,
   implementations := s.implementations,scope := {calls := {calls with frames},shapes := s.shapes,tables := s.tables,codes := s.codes}}

def Bound (text : String) (file : Option String) (exports : Bool) (types : HeaderBindings) (locate : Line → Line)
    (p : FrameSource) (codes : Codes) :=
  ∃ out, Collection text (start file exports types locate codes) out ∧ frame text types out = p

theorem frameHeaders_iff :
    frameHeaders text file exports types locate codes = .ok p ↔ Bound text file exports types locate p codes := by
  unfold frameHeaders Bound start frame
  simp only [bind_iff,pure,Except.pure,Except.ok.injEq,collect_iff]

/-- Header collection keeps the parsed rows. Only the subsequent origin mapping
    attaches an expansion to the frame. -/
theorem Bound.unexpanded (b : Bound text file exports types locate p codes) : p.expansion = none := by
  obtain ⟨_,_,rfl⟩ := b
  rfl

theorem Bound.recorded (b : Bound text file exports types locate p codes) :
    Recorded text (start file exports types locate codes) p.headers p.interfaces := by
  obtain ⟨out,walk,rfl⟩ := b
  exact walk.recorded

theorem Bound.logical_origin (b : Bound text file exports types locate p codes) (hit : p.headers[n]? = some h) :
    let ctx := start file exports types locate codes
    exports = false ∧ ∃ r s raw,
      (Vive.Source.Rows.all text)[n-1]? = some r ∧ r.number = n ∧ Vive.Source.Rows.topLevel r.slice ∧
        Vive.Source.Bodies.logicalHead r.slice ∧
        Read ctx s r raw ∧ renamed ctx s raw = h := by
  obtain ⟨r,s,t,index,rfl,plan⟩ := b.recorded.logical _ _ hit
  obtain ⟨visible,head,h⟩ := plan.logical
  obtain ⟨private_,raw,read,eq⟩ := h.origin
  exact ⟨private_,r,s,raw,index,rfl,visible,head,read,eq⟩

theorem Bound.ready (b : Bound text file exports types locate p codes) : File.Ready text p := by
  obtain ⟨out,walk,rfl⟩ := b
  exact walk.recorded.aligned

def mapped (e : Expansion) (p : FrameSource) : FrameSource :=
  {p with expansion := some e, scope := {p.scope with
    calls := p.scope.calls.mapOrigins e
    codes := p.scope.codes.mapOrigins (Vive.Source.locateDeclaration e)}}

def Prepared (text : String) (file : Option String) (families : TemplateScope) (exports : Bool)
    (types : HeaderBindings) (p : FrameSource) (codes : Vive.Surface.Frame.Codes := {}) :=
  (expandFrame file text families codes = .ok none ∧ Bound text file exports types id p codes) ∨
    ∃ e raw, expandFrame file text families codes = .ok (some e) ∧
      Bound e.source file exports (types.expanded e) id raw codes ∧
      mapped e raw = p

theorem prepareFrame_iff :
    prepareFrame text file families exports types codes = .ok p ↔ Prepared text file families exports types p codes := by
  simp only [prepareFrame,Vive.Source.expandedHeaders,Prepared,←frameHeaders_iff]
  cases expandFrame file text families codes with
  | error e => simp [bind,Except.bind]
  | ok maybe =>
    cases maybe with
    | none => simp [bind_iff,pure,Except.pure]
    | some e =>
      simp only [bind_iff,pure,Except.pure,Except.ok.injEq]
      simp [mapped,exists_and_left]
      cases frameHeaders e.source file exports (types.expanded e) id codes <;> simp [Except.mapError,bind,Except.bind]

def input (text : String) (p : FrameSource) := (p.expansion.map (·.source)).getD text

theorem Prepared.recorded (prep : Prepared text file families exports types p codes) :
    Recorded (input text p) (start file exports (p.expansion.elim types types.expanded) id codes)
      p.headers p.interfaces := by
  rcases prep with ⟨_,bound⟩ | ⟨e,raw,_,bound,rfl⟩
  · simpa only [input,bound.unexpanded,Option.map_none,Option.getD_none,Option.elim] using bound.recorded
  · exact bound.recorded

theorem Prepared.ready (prep : Prepared text file families exports types p codes) : File.Ready text p :=
  prep.recorded.aligned

end ViveProofs.CoreSyntax.Headers
