-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Storage
import Vive.Surface.Frame.CallScope.Methods
import Vive.Surface.Frame.OperandHints

/-! A logical call separates evaluation of its live inputs from binding
    its destinations. An edit or a transfer names storage. A plain
    scalar expression denotes its value when that operand is reached. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Token)
open Surface.Frame (Callable InputEdits)

structure Callee where
  written : Token
  target : Token
  signature : Callable
  receiver : Option (Expr × String) := none
  fieldNames : Surface.NamedPlaces
  sourceFields : Expr → Option Surface.Frame.RecordShape
  forwardedMode : Source.Formal → Expr → String
  indexedMode : String := ""
  inputGroups : Source.InputGroups := {}
  lookup : Token → Option Expr := fun _ => none

def PlaceScope.operandHints (scope : PlaceScope) (ctx : Context) : Surface.Frame.OperandHints Read Input :=
  let lookup := fun n => scope.shapes.placeType? scope.types (scope.names.place n)
  ⟨ctx.calls,scope.shapes,Input.term,scope.shapes.placeEvidence lookup,(·.typeHint true)⟩

def operandHints (ctx : Context) (s : Environment) :=
  PlaceScope.operandHints ⟨s.scope.names,s.types,ctx.source.environment.shapes⟩ ctx

def inputGroups (ctx : Context) := (ctx.source.body.logical.map (·.inputGroups)).getD {}

def Environment.hasInput (s : Environment) (name : String) :=
  s.scope.fieldNames.contains name || s.types.contains (s.scope.names.place name)

def visibleInput (s : Environment) (label : Token) : Option Expr :=
  let cursor : Surface.Cursor := {path := "",tokens := #[],fieldNames := s.scope.fieldNames}
  if s.hasInput label.text then some (cursor.placeExpr label) else none

def sourceFields (ctx : Context) (s : Environment) :=
  let types := s.types
  let names := s.scope.names
  ctx.source.environment.shapes.shapeOf? (fun n => types[names.place n]?)

private def resolved (ctx : Context) (s : Environment) (t : Token) (target : String)
    (c : Callable) (receiver : Option Surface.Frame.Callables.Receiver := none) : Callee :=
  let fields := s.scope.fieldNames
  let names := s.scope.names
  let types := s.types
  ⟨t, {t with text := target}, c, receiver.map (ctx.calls.receiverInput c),
    fields, sourceFields ctx s, ctx.calls.forwardedMode c (fun n => types[names.place n]?), "",inputGroups ctx,visibleInput s⟩

private def member? (ctx : Context) (t : Token) (first : Option Expr) : Read (Option Callee) := do
  if ctx.source.body.logical.isNone then return none
  let findCall (name : String) : Read (Option String) := do
    let target := resolveTarget ctx name
    return if ctx.calls.contains (Source.Targets.name target) then some target else none
  if let some method := t.indexedMethod? then
    let some place := first | return none
    let some path ← selected? place | return none
    let some target ← ctx.calls.methodTarget? ctx.origin t.toSite path.ty method true findCall | return none
    let some c ← liftM (ctx.calls.lookup target) | return none
    let choice := resolved ctx (← get) t target c
    return some {choice with indexedMode := ctx.calls.receiverMode c path.ty}
  let indexedType := fun place => do return (← selected? place).map (·.ty)
  let symbols := (← syntaxContext).values?
  let cursor : Surface.Cursor := {path := ctx.origin,tokens := #[],fieldNames := (← get).scope.fieldNames,values? := symbols}
  let some (receiver,target) ← ctx.calls.receiverTarget? t cursor nameType indexedType findCall | return none
  let s ← get
  let signature ← liftM (ctx.calls.lookup target)
  return signature.map fun c => resolved ctx s t target c (some receiver)

def callee? (t : Token) (first : Option Expr := none) : Read (Option Callee) := do
  if Surface.Frame.contextualConstructor t.text then return none
  let ctx ← read
  if t.indexedMethod?.isSome then return ← member? ctx t first
  let name := resolveTarget ctx t.text
  let signature ← liftM (ctx.calls.lookup name)
  if let some c := signature then return some (resolved ctx (← get) t name c)
  member? ctx t first

/-- A physical expression call without a lexical frame has one fresh
    word result. The selected graph must still resolve its target. -/
def valueCallee (t : Token) (target : String) (arity : Nat) : Read Callee := do
  let ctx ← read
  if let some reason := ctx.calls.privateReason? target then throw reason
  return resolved ctx (← get) t target (Callable.valueFrame arity)

/-- Inferred operands have fixed local selectors. Interpret their
    coordinates and storage using the same readers as explicit inputs. -/
private def placeTerm (e : Expr) : Term :=
  match e with
  | .field base _ => selectionWith (fun ctx _ _ _ => ctx.editsInput) e (placeTerm base) none
  | .index base _ pos => selectionWith (fun ctx _ _ _ => ctx.editsInput) e (placeTerm base) (some (placeTerm pos).toInput)
  | .literal t n => scalar e fun dst => put t.toSite dst (toString n)
  | .unary {text := "-", ..} (.literal t n) => scalar e fun dst => put t.toSite dst ("-" ++ toString n)
  | .name n => scalar e fun dst => do put n.toSite dst (← name n.text)
  | _ => scalar e (projection e)

def Term.borrow (input : Term) (marker : Surface.Site) (dst : Option String) : Read String := do
  if let some p ← selected? input.term then
    return ← borrowPath marker input.term.site p input.coordinates dst
  Framed.borrow marker input.term dst

private def Input.fromPlace (ref : Expr) (mode : String) : Input :=
  let term := if mode.isEmpty then ref else .unary (ref.site.token mode) ref
  match components ref with
  | some fields =>
    {term, sequence? := some (namedSequence fields),
     eval := fun out => do
       if let .name n := ref then return ← put ref.site out (← name n.text)
       projection ref out}
  | none =>
    let input := placeTerm ref
    let eval := if mode == "&" then input.borrow ref.site else input.eval
    {input.toInput with term,eval,indexReads := input.coordinates.map Input.coordinateInput}

def numeral (t : Token) (n : Nat) : Term :=
  let e := Expr.literal t n
  scalar e fun dst => do
    let ty := (← dst.mapM floatPlace?).join
    if t.isBase10 && (ty == some "f32" || ty == some "f64") then return ← decimal t.toSite e dst
    put t.toSite dst (toString n)

/-- Each inferred position chooses its own authored operand or the
    selected field, lexical place or literal. No evaluation happens here. -/
def Input.inferred (names : Surface.NamedPlaces)
    (fields : Expr → Option Surface.Frame.RecordShape) (given : List Input)
    (site : Surface.Site) (target : Option Source.LogicalCall := none)
    (lookup : Token → Option Expr := fun _ => none) : Core.Result (String → (Expr → String) → Bool → Input) := do
  let cursor : Surface.Cursor := {path := "", tokens := #[], fieldNames := names}
  let gap? := given.find? (fun arg => arg.spelling == "..")
  let range := gap?.bind fun gap => Surface.Frame.operandRange? gap.term
  let origin := (gap?.map (·.term.site)).getD site
  let visible := fun key => (lookup (origin.token key)).isSome
  let some select := Surface.Frame.operandSources? range fields target origin visible
    | throw "a lexical fallback needs a known record source"
  let named := given.filterMap fun arg => do
    let (label,value) ← Surface.Frame.namedArgument? arg.term
    return (label.text,{arg with term := value})
  let labels := if named.isEmpty then {} else Surface.Frame.inputLabels target
  let named := Std.HashMap.ofList named
  return fun key mode byValue => Id.run do
    if let some value := named[Surface.Frame.inputLabel labels key]? then return value
    let place := fun e => Input.fromPlace e (Surface.Frame.operandMode range (mode e))
    if let some gap := gap? then
      match select key with
      | some (.fields parent _) => return place (.field parent (gap.term.site.token key))
      | some (.fill value) =>
        if range matches some .scope then return Input.fromPlace value ""
        let value := Surface.Frame.filledValue value byValue (mode value)
        if let .literal t n := value then return (numeral t n).toInput
        return {gap with term := value}
      | _ => pure ()
    return place (cursor.placeExpr (site.token key))

def Input.constructorOperands (site : Surface.Site) (defaults : List (String × Int))
    (fields : List (String × String)) (args : List Input) :=
  Surface.Frame.constructorOperands site defaults fields args Input.term
    (fun a e => {a with term := e}) (fun e => Input.fromPlace e "")

def Input.grouped (scope : Source.InputGroups) (target : Option Source.LogicalCall) (given : List Input) (fields : List β)
    (key : β → String) (mode : β → Expr → String) (lookup : Token → Option Expr) : Core.Result (List Input) :=
  Surface.Frame.groupArguments scope target given fields Input.term
    (fun i term => {i with term}) Input.fromPlace key mode lookup

def Callee.grouped (c : Callee) (given : List Input) : Core.Result (List Input) := do
  let form := Surface.Frame.argumentForm given Input.term
  if form matches .positional then return given
  let fs := c.signature.inputs
  let fields := if c.receiver.isSome then fs.drop 1 else fs
  if form matches .named then
    return ← c.signature.namedInputs c.target.toSite fields given Input.term
      (fun a term => {a with term}) (fun e => Input.fromPlace e "")
  Input.grouped c.inputGroups c.signature.frame.logical given fields (·.name) c.forwardedMode c.lookup

private def Callee.inferredInputs (c : Callee) (grouped : List Input) : Core.Result (List Input) := do
  let field ← Input.inferred c.fieldNames c.sourceFields grouped c.target.toSite
    c.signature.frame.logical c.lookup
  return c.signature.inputs.map (fun f => field f.name (c.forwardedMode f) f.byValue)

private def Callee.positionalInputs (c : Callee) (given : List Input) : List Input :=
  let positional := Input.positional given
  let args := match c.receiver with
    | none => positional
    | some (place,mode) => Input.fromPlace place mode :: positional
  let omitted := c.signature.defaultInputs c.target.toSite args.length
  if omitted.isEmpty || given.any (Surface.Frame.rangeArgument ·.term) then args
  else args ++ omitted.map (fun e => Input.fromPlace e "")

def Callee.formals (c : Callee) (given : List Input) : Core.Result (List Input) :=
  c.grouped given >>= c.inferredInputs

def Callee.supplied (c : Callee) (given : List Input) : List Input :=
  c.positionalInputs ((c.grouped given).toOption.getD given)

structure BoundInputs where
  supplied : List Input
  inferred : List Input
  actuals : List Input

/-- Group operands once. The reader retains both sides of the forwarding
    rule to record which places the call supplied and which it inferred. -/
def Callee.arguments (c : Callee) (given : List Input) : Core.Result BoundInputs := do
  let grouped ← c.grouped given
  let inferred ← c.inferredInputs grouped
  let supplied := c.positionalInputs grouped
  let actuals ← forwarded supplied inferred Input.spelling
  return ⟨supplied,inferred,actuals⟩

/-- A field receiver occupies the first position. An omitted range
    takes its names and modes from consecutive live formals. -/
theorem Callee.arguments_iff (c : Callee) {supplied inferred actuals : List Input} :
    c.arguments given = .ok ⟨supplied,inferred,actuals⟩ ↔
      c.supplied given = supplied ∧ c.formals given = .ok inferred ∧
      Forward Input.spelling supplied inferred actuals := by
  unfold Callee.arguments Callee.supplied Callee.formals
  cases c.grouped given with
  | error why => simp [bind,Except.bind]
  | ok grouped =>
    cases h : c.inferredInputs grouped with
    | error why => simp [bind,Except.bind,h]
    | ok inputs =>
      simp only [bind,Except.bind,h,Except.toOption,Option.getD_some,Except.ok.injEq,← forwarded_iff]
      cases e : forwarded (c.positionalInputs grouped) inputs Input.spelling <;>
        simp [pure,Except.pure] <;> rintro rfl rfl <;> simp [e]

private def editedOperands (backing? : Option InputEdits.Backing)
    (t : Token) (args : Array Expr) : Read (List (Option String)) := do
  let some c ← callee? t args[0]?
    | return InputEdits.unresolved (← read).source.environment.shapes t args
  let .ok inputs := c.arguments (args.toList.map (Input.fromPlace · "")) | return [none]
  let captures := ((← read).localCalls[c.target.text]?.map (·.actuals)).getD []
  return InputEdits.targets backing? (← get).scope.names.place c.signature (inputs.actuals.map Input.term) captures

/-- An unresolved edit may alias the receiver. Resolve the names without
    advancing the reader past the point where the parent is selected. -/
def Context.indexEffects (ctx : Context) (s : Environment) (resident : Bool) (src index : Expr) : Bool :=
  if !ctx.editsInput index then false else
  let backing : InputEdits.Backing := ⟨ctx.calls, ctx.source.environment.shapes.placeType? s.types⟩
  let edits := InputEdits.affects s.scope.names.place backing ctx.isScalar resident (editedOperands (some backing)) src index
  ((edits.run ctx).run' s).toOption.getD true

abbrev Context.editsStorage (ctx : Context) (s : Environment) := ctx.indexEffects s true

abbrev selection := selectionWith Context.indexEffects

def Input.pass (term : Input) (ty : String) (expected : Option String) : Read String := do
  let produce := term.readAs none expected
  if ty == "word" then return ← boolWord term.term.site (← produce)
  if ← floating ty then
    if (Surface.Frame.decimalAtom? term.term).isSome || contextualFloat (← read) term.term then
      return ← term.readAs (some (← temporary ty))
  if !(term.term matches .name _) && ((← read).source.environment.shapes.boolean ty || (← fixed ty)) then
    return ← term.readAs (some (← temporary ty))
  produce

private def Input.consumed (arg : Input) (hint : Option String) : Read String := do
  if let some (t, args) := invocation arg.term then
    if let some app := arg.produce? then
      if (← callee? t args[0]?).isSome || (← constructorType? t.text hint).isSome then
        return ← app.produce hint
  let ty ← hint.elim (arg.typeHint) pure
  arg.readAs (some (← temporary ty))

private def argument (begin_ : String) (scope : PlaceScope) (c : Callable) (f : Source.Formal)
    (arg : Input) (hint : Option String) (later : Bool) (changes : Thunk (Core.Result InputEdits)) (i : Nat) :
    Read (NamedInput × Option Surface.Frame.ScalarRead) := do
  let finish (name : String) (read_ : Option InputRead) (held : Option Surface.Frame.ScalarRead) := do
    let ready ← checkpoint arg.term.site
    return (NamedInput.mk f.name name read_ begin_ ready none,held)
  if let .unary marker e := arg.term then
    if marker.text == "&" && PlacePath.parse e matches some (.index ..) then
      return ← finish (← arg.eval none) none none
    if ["edit", "move", "&"].contains marker.text then
      let (base, fields) ← address e
      if marker.text == "&" then
        let ty ← if c.typeParams.isEmpty then pure (f.type.getD "") else borrowType e
        let first ← checkpoint marker.toSite
        let loan ← borrow marker.toSite e (some (← temporary ty))
        return ← finish loan (some ⟨base,first,some (.loan,fields),none⟩) none
      return ← finish (".".intercalate (base :: fields)) none none
  let selected ← (scope.field? arg.term).mapM fun (root,keys) => do
    let pos ← checkpoint arg.term.site
    return InputRead.mk root pos (some (.field,keys)) none
  let value ← if c.mode f == .take && Surface.Frame.computedInput arg.term then arg.consumed hint
    else arg.pass (scope.shapes.inputType arg.term f hint) hint
  let actual ← typeOf value
  let generic := actual.any (← read).calls.abstractInput
  let ty := f.type <|> actual
  let copy := !c.logical && !f.byValue && ty.all (fun t => t.isEmpty || t == "word")
  let trace ← if let some field := selected then pure (some {field with middle? := some (value,← checkpoint arg.term.site)})
    else if copy || generic || actual.any (← read).isScalar then pure (some (InputRead.mk value (← checkpoint arg.term.site) none none))
    else pure none
  let capture ← if generic && later then
    pure (decide (i < (← liftM changes.get).getD (some value) 0))
    else pure false
  if copy || capture then
    let start := (← get).program.commands.size
    let dst ← temporary (if copy then "word" else actual.getD "")
    effect arg.term.site (if copy then "set" else "dup") [dst, value]
    return ← finish dst trace (some {place := value, saved := dst, start})
  let held ← hold arg.term value later
  finish held.saved trace (some held)

private def parameter (scope : PlaceScope) (c : Callable) (f : Source.Formal) (arg : Input) (hint : Option String) (later : Bool)
    (changes : Thunk (Core.Result InputEdits)) (i : Nat) (saved : Windows.Saved) : Read (NamedInput × Windows.Saved) := do
  let first ← checkpoint arg.term.site
  let selected := arg.window?.bind (fun w => Surface.Frame.Callables.selectedWindow? w.parent)
  let bound ← arg.prepare?
  let latest ← if bound.isSome then do pure (← get).program.calls.back? else pure none
  let arg := bound.getD arg
  let saved := if bound.isSome then {saved with slots := {}} else saved
  let e := match arg.term with
    | .unary {text := "edit", ..} e => e
    | e => e
  let issued (where_ : String) (request : Grant) (state : Windows.Saved) := do
    let producer? := latest.bind fun call =>
      let origin := scope.path? ((arg.window?.map (·.parent)).getD e)
      call.resultPlace? ((origin.map Prod.fst).getD where_)
    let ready ← checkpoint arg.term.site
    return (NamedInput.mk f.name where_ none first ready (some {request with producer?}),state)
  if let some w := arg.window? then
    let edit := arg.term matches .unary {text := "edit", ..} _
    let saved := if mayWrite w.parent then {saved with slots := {}} else saved
    if let some (p,elem) ← w.array? then
      return ← issued (← w.lend e.site p elem edit none f.type) {indices := []} saved
    let w ← if let some (.window _ site lo count) := selected then
      let whole := {w with start := lo,readStart := pure "0",count}
      let keep := {w with acquire := fun _ => whole.open site false none}
      keep.prepared none
    else if (w.parent matches .window ..) || (← byteProjection? w.parent).isSome then
      w.prepared (if edit then some arg.term.site else none)
    else pure w
    let (root,grant,next) ← w.evaluate later saved
    return ← issued root grant next
  let next := if mayWrite arg.term then {saved with slots := {}} else saved
  if let some (owner,_) ← byteProjection? e then
    -- A projection after a cut computes a local descriptor. Follow
    -- that value from the completed opening to this argument slot.
    if owner matches .window .. then
      let place ← arg.eval none
      let ready ← checkpoint arg.term.site
      let operand := NamedInput.mk f.name place (some ⟨place,ready,none,none⟩) first ready none
      return (operand,next)
    return ← issued (← arg.eval none) {indices := []} next
  if let some read_ := arg.sequence? then
    let ty := (← read).calls.storageType? (f.type.getD "")
    if ty.any (fun t => t.isWindow || (t matches .slice _)) then
      if let some src ← read_ then return ← issued src.name {indices := src.indices} next
  let (v,seen) ← argument first scope c f arg hint later changes i
  return (v,{next with reads := seen.elim next.reads next.reads.push})

abbrev Bindings := List (String × String)

def Callee.Written (c : Callee) (given : List Input) (a : Arguments) :=
  a.supplied = (c.supplied given).map Input.term ∧ (c.formals given).map (List.map Input.term) = .ok a.inferred ∧
    a.formals = c.signature.inputs

private def closing (steps : List Surface.Frame.Close) : Read Unit :=
  modify fun s => {s with scope.rescue.closing := steps}

private def keepUntilTaken (site : Surface.Site) (place : String) : Read Unit :=
  modify fun s =>
    let id := s.lastClose + 1
    {s with lastClose := id, scope.rescue := s.scope.rescue.enter ⟨id,["drop",place],false,site⟩}

/-- Restore the caller's refusal route before publishing success values. -/
def Arguments.invoke (args : Arguments) (op : Read α) : Read α := do
  let some returned := args.onRefusal | return ← op
  let outer := (← get).scope.rescue.closing
  closing returned
  let result ← op
  closing outer
  return result

private def residentBounds (w : WindowRead) (p : PlacePath) (owner : String) (indices : Array String)
    (later : Bool) (saved : Windows.Saved) : Read (Grant × Windows.Saved) := do
  let saved := if mayWrite w.parent then {saved with slots := {}} else saved
  let ty := (← read).calls.storageType? (← typeFor w.parent)
  let stride := (ty.bind Core.Ty.packedFormat?).elim 1 (·.layout.bytes)
  let w := {w with receiver := pure ⟨owner,[]⟩}
  let mut extent := none
  if w.count.windowEnd?.getD w.count matches .name {text := "..", ..} then
    let slots := indices.toList.reverse.map fun key => Expr.name (w.parent.site.token key)
    let some root := p.atIndices slots | throw "missing resident coordinate"
    let width := Expr.field root.val.rebuild (w.count.site.token "len")
    extent := some (placeTerm width).toInput.wordInput
  let (_,grant,next) ← w.evaluate later saved stride extent
  return (grant,next)

def Input.resident? (x : Input) (others : List Expr := []) : Read (Option EditCall.Path) := do
  let e := ((Surface.Frame.namedArgument? x.term).map Prod.snd).getD x.term
  let some path := EditCall.operand? others e | return none
  if let some w := x.window? then
    if (← w.array?).isSome then return none
  return some path

/-- Reuse a saved index only for the same store within the same parent.
    An unrelated branch of the path gets its own evaluation and snapshot. -/
private def captureRows (scope : PlaceScope) (previous : Array Surface.Frame.ResidentRow)
    (f : Source.Formal) (arg : Input) (path : PlacePath) (owner : String) (saved : Windows.Saved) :
    Read (Array Surface.Frame.ResidentRow × Array String × Windows.Saved) := do
  request owner .edit
  let reads := arg.window?.elim arg.indexReads (·.indexReads)
  let coordinates := path.coordinates
  let mut rows := previous
  let mut indices := #[]
  let mut parent? := none
  let mut pathFields := []
  let mut held := saved
  for pos in coordinates, fields in path.selectors, depth in [:coordinates.length] do
    let store := if parent?.isNone then owner else ".".intercalate pathFields
    let coordinate := match pos with
      | .name key => some (scope.names.place key.text)
      | .literal _ n => some (toString n)
      | _ => none
    if let some i := rows.findIdx? (fun row => row.parent? == parent? && row.store == store) then
      unless coordinate.isSome && rows[i]!.coordinate == coordinate do throw "different resident indices"
      parent? := some i
      indices := indices.push rows[i]!.index
    else
      let ty ← match parent? with
        | none => pure ((← typeOf owner).getD "")
        | some i => liftM (scope.shapes.project rows[i]!.elem pathFields)
      let some elem := (← read).calls.residentType? ty | throw "missing resident type"
      let some action := reads[depth]? | throw "missing resident coordinate"
      let place ← action
      let index ← temporary
      let start := (← get).program.commands.size
      effect pos.site "set" [index,place]
      held := {held with reads := held.reads.push {place,saved := index,start}}
      rows := rows.push {parent?,store,ty,coordinate,index,elem}
      parent? := some (rows.size - 1)
      indices := indices.push index
    pathFields := fields
  let some last := parent? | throw "missing indexed resident"
  rows := rows.modify last fun row => {row with paths := (f.name,pathFields) :: row.paths}
  return (rows,indices,held)

def promoteInteger (site : Surface.Site) (src ty : String) (domain : Core.IntDomain) : Read String := do
  let dst ← temporary ty
  integerInto site (some domain) dst src
  return dst

private def Input.lendBuffer (arg : Input) (e : Expr) : Input := Id.run do
  let .window base _ first count := e | return arg
  let arg := arg.borrowed?.getD arg
  let parent : Read SequencePlace := do
    if let some sequence := arg.sequence? then
      if let some src ← sequence then return src
    let (place,keys) ← address base
    return ⟨".".intercalate (place::keys),[]⟩
  let window : WindowRead := ⟨base,parent,first,pure "0",count,pure "..",fun _ => arg.eval none,arg.indexReads⟩
  return {arg with term := e,window? := some window}

/-- Each actual is read before the next operand. Snapshot obligations
    end at the call, after all expression effects and before publication. -/
private def Callee.evaluateIn (c : Callee) (given : List Input) (scope : PlaceScope)
    (indexed : Bool) (dispatch? : Option String) (results : Read (List (Option String))) : Read {a // c.Written given a ∧ a.scope = scope} := do
  match expand : c.arguments given with
  | .error reason => throw reason
  | .ok ⟨supplied,formals,args⟩ =>
    let fields := c.signature.inputs
    let hints ← if !c.signature.typeParams.isEmpty then do
      let types ← results
      (scope.operandHints (← read)).nestedHints c.signature args types
    else pure {}
    let ctx ← read
    let edits := fun (x : Input) => ctx.editsInput x.term
    let buffers := ctx.calls.bufferWindows scope.shapes (fun n => scope.shapes.placeType? scope.types (scope.names.place n))
    let authored := args.map Input.term
    let original := bufferArguments buffers fields authored
    let st ← get
    let changes : Thunk (Core.Result InputEdits) := if ctx.calls.parameters.isEmpty then ⟨fun _ => .ok {}⟩ else ⟨fun _ =>
      ((InputEdits.collect scope.names.place (editedOperands none) original.toArray).run ctx).run' st⟩
    let mut pending := args.countP edits
    let mut held : Windows.Saved := {}
    let mut actual := #[]
    let mut views : Surface.Frame.Callables.ViewReads := {}
    let mut residents := #[]
    let outer := (← get).scope.rescue.closing
    let mut owners := #[]
    for (f, arg) in fields.zip args, e in original do
      if edits arg then pending := pending - 1
      let arg := if (e matches .window ..) && !(arg.term matches .window ..) then arg.lendBuffer e else arg
      if indexed then
        if let some selection ← arg.resident? original then
          let path := selection.parent
          let owner ← name path.receiver
          let first ← checkpoint arg.term.site
          let (rows,indices,next) ← captureRows scope residents f arg path owner held
          residents := rows
          held := next
          let mut grant? := none
          if let some w := arg.window? then
            let (grant,next) ← residentBounds w path owner indices (pending > 0) held
            held := next
            grant? := some grant
          else held := {held with slots := {}}
          actual := actual.push ⟨f.name,indices[0]!,none,first,← checkpoint arg.term.site,grant?⟩
          continue
      -- In a positional edit a plain scalar names its slot at dispatch.
      -- Later indices and bounds can still change its value.
      if let some at_ := dispatch? then
        if let .name key := arg.term then
          let place ← name key.text
          if (← typeOf place).any (fun ty => ctx.isScalar ty || ctx.calls.abstractInput ty) then
            actual := actual.push ⟨f.name,place,some ⟨place,at_,none,none⟩,at_,at_,none⟩
            continue
      let hint := c.signature.inputHint f <|> hints[f.name]?
      let (v, next) ← parameter scope c.signature f arg hint (pending > 0) changes actual.size held
      if c.signature.mode f == .take && Surface.Frame.computedInput arg.term then
        unless (← typeOf v.actual).any ((← read).calls.canForget scope.shapes) do
          keepUntilTaken arg.term.site v.actual
          owners := owners.push (f.name,arg.term.site,v.actual)
      if v.grant?.isNone then
        views := views.add (← read).calls c.signature f (← get).types v.actual actual.size
      actual := actual.push v
      held := next
    for (pos,_,ty) in views.windows do
      let some v := actual[pos]? | throw "missing view input"
      let dst ← openWholeView c.target.toSite v.actual ty
      actual := actual.set! pos {v with actual := dst}
    consumes held.reads.toList
    let mut onRefusal := none
    if !owners.isEmpty then
      let restored := Std.HashSet.ofList (c.signature.failureResults.map (·.name))
      unless owners.all (fun o => restored.contains o.1) do
        closing outer
        for (f,site,place) in owners do
          if restored.contains f then keepUntilTaken site place
      onRefusal := some (← get).scope.rescue.closing
      closing outer
    if let some at_ := dispatch? then
      for f in fields, arg in actual, i in [:actual.size] do
        if arg.first == at_ then
          let value ← c.signature.widenInput scope.shapes f arg.actual typeOf (promoteInteger c.target.toSite)
          actual := actual.set! i {arg with actual := value, read? := some ⟨value,at_,none,none⟩}
    let inputs := actual.toList
    if h : inputs.map NamedInput.formal = fields.map Source.Formal.name ∧ original.length = inputs.length ∧
        Observes scope original inputs then
      let written := supplied.map Input.term
      let inferred := formals.map Input.term
      have selected := (c.arguments_iff).mp expand
      have forwarded : Forward argumentName written inferred authored := selected.2.2.map
      have read := congrArg (Except.map (List.map Input.term)) selected.2.1
      have suppliedEq := congrArg (List.map Input.term) selected.1.symm
      return ⟨⟨written,inferred,authored,forwarded,fields,buffers,original,rfl,inputs,h.1,h.2.1,scope,h.2.2,onRefusal,residents,dispatch?⟩,⟨suppliedEq,read,rfl⟩,rfl⟩
    else throw s!"input arity of '{c.target.text}'"

def Callee.evaluate (c : Callee) (given : List Input) (indexed := false)
    (results : Read (List (Option String)) := pure []) (dispatch? : Option String := none) : Read {a // c.Written given a} := do
  let state ← get
  let scope := PlaceScope.mk state.scope.names state.types (← read).source.environment.shapes
  let r ← c.evaluateIn given scope indexed dispatch? results
  return ⟨r.val,r.property.1⟩

theorem Callee.evaluate_scope {c : Callee} {given : List Input} {args : {a // c.Written given a}}
    (found : ((c.evaluate given indexed results dispatch?).run ctx).run start = .ok (args,done)) :
    args.val.scope = ⟨start.scope.names,start.types,ctx.source.environment.shapes⟩ := by
  change (((c.evaluateIn given ⟨start.scope.names,start.types,ctx.source.environment.shapes⟩ indexed dispatch? results).run ctx).run start >>=
    fun (r,next) => pure (⟨r.val,r.property.1⟩,next)) = .ok (args,done) at found
  obtain ⟨⟨r,_⟩,_,eq⟩ := Core.Result.bind_ok found
  cases eq
  exact r.property.2

def Callee.inputs (c : Callee) (given : List Input) : Read Bindings := do
  return (← c.evaluate given).val.row

end Vive.Compiler.Correspondence.Framed
