-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Monadic
import Vive.Compiler.Correspondence.Framed.Storage
import Vive.Surface.Frame.CallScope.Methods
import Vive.Compiler.Correspondence.Framed.Grants.Partition

/-! A logical call separates evaluation of its live inputs from binding
    its destinations. An edit or a transfer names storage. A plain
    expression denotes its value when that operand is reached. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Token)
open Surface.Frame (Callable InputEdits)

structure Callee where
  written : Token
  target : Token
  signature : Callable
  receiver : Option (Expr × String) := none
  caller : SyntaxContext
  indexedMode : String := ""

private def resolved (caller : SyntaxContext) (t : Token) (target : String)
    (c : Callable) (receiver : Option Surface.Frame.Callables.Receiver := none) : Callee :=
  ⟨t, {t with text := target}, c, receiver.map (caller.views.calls.receiverInput c),caller,""⟩

private def member? (ctx : Context) (t : Token) (first : Option Expr) : Read (Option Callee) := do
  if let some method := t.indexedMethod? then
    let some place := first | return none
    let some receiver := PlacePath.parse (Surface.Frame.Expressions.storedReceiver place) | return none
    let some path ← receiver.resolve | return none
    let target ← liftM <| ctx.calls.requireMethod ctx.origin t.toSite path.ty method
    let some c ← liftM (ctx.calls.lookup target) | return none
    let choice := resolved (← syntaxContext) t target c
    return some {choice with indexedMode := ctx.calls.receiverMode c path.ty}
  let indexedType := fun place => do return (← selected? place).map (·.ty)
  let caller ← syntaxContext
  let cursor := Phrase.cursor caller []
  let some (receiver,target) ← ctx.calls.receiverTarget? ctx.source.environment.shapes t cursor nameType indexedType | return none
  let signature ← liftM (ctx.calls.lookup target)
  return signature.map fun c => resolved caller t target c (some receiver)

def callee? (t : Token) (first : Option Expr := none) : Read (Option Callee) := do
  if t.isIntrinsic || t.isConstructor || Surface.Frame.contextualConstructor t.text then return none
  let ctx ← read
  if t.isReceiver || t.indexedMethod?.isSome then return ← member? ctx t first
  let name ← liftM (ctx.targetAt t)
  let signature ← liftM (ctx.calls.lookup name)
  if let some c := signature then return some (resolved (← syntaxContext) t name c)
  member? ctx t first

/-- Inferred operands have fixed local selectors. Interpret their
    coordinates and storage using the same readers as explicit inputs. -/
private def placeTerm (e : Expr) : Term :=
  match e with
  | .field base _ => selectionWith (fun ctx _ _ _ => ctx.editsInput) e (placeTerm base) none
  | .index base _ pos => selectionWith (fun ctx _ _ _ => ctx.editsInput) e (placeTerm base) (some (placeTerm pos).toInput)
  | .literal t n => scalar e fun dst => put t.toSite dst (toString n)
  | .boolean site b => scalar e fun dst => assignBool site dst b
  | .unary {text := "-", ..} (.literal t n) => scalar e fun dst => put t.toSite dst ("-" ++ toString n)
  | .name n => scalar e fun dst => do put n.toSite dst (← name n.text)
  | _ => scalar e (projection e)

def Term.borrow (input : Term) (marker : Surface.Site) (dst : Option String) : Read String := do
  if let some p ← selected? input.term then
    return ← borrowPath marker input.term.site p input.coordinates dst
  Framed.borrow marker input.term dst

private def Input.selectedPlace (read? : Option (Expr → Input)) (ref : Expr) (mode : String) : Input :=
  let term := if mode.isEmpty then ref else .unary (ref.site.token mode) ref
  match components ref with
  | some fields => {term, sequence? := some (namedSequence fields), eval := (placeTerm ref).eval}
  | none =>
    match read? with
    | some read => read term
    | none =>
      let input := placeTerm ref
      -- A contextual read of the original place would copy the value
      -- instead of borrowing it. Keep its coordinates, not that reader.
      let access := if mode == "&" then
          {input.toInput with eval := input.borrow ref.site, produce? := none}
        else input.toInput
      {access with term,indexReads := input.coordinates.map Input.coordinateInput}

private abbrev Input.fromPlace := Input.selectedPlace none

def numeral (t : Token) (n : Nat) : Term :=
  let e := Expr.literal t n
  scalar e fun dst => do
    let ty ← dst.bindM floatPlace?
    if t.isBase10 && ty.isSome then return ← decimal t.toSite e dst
    put t.toSite dst (toString n)

/-- Each inferred position chooses its own authored operand or the
    selected field, lexical place or literal. No evaluation happens here. -/
def Input.inferred (caller : SyntaxContext) (given : List Input)
    (gap : Input) (target : Option Source.LogicalCall) :
    Analysis.NameIndex ((Expr → String) → Bool → Input) :=
  let views := caller.views
  let groups := caller.exits.inputGroups
  let cursor := Phrase.cursor caller []
  let read? := gap.readPath?.map (· views.calls)
  let lookup := fun (t : Token) =>
    let actual := (views.calls.fragment? t.toSite).bind fun i => views.calls.inputRole? i t (operand := true)
    let role := actual.getD ⟨t,none⟩
    (views.calls.roleOperand? cursor caller.codes groups t role).getD (cursor.placeExpr role.place)
  let source := Surface.Frame.operandSources gap.term views.fields target groups (some ∘ lookup)
  let named := given.filterMap fun arg => do
    let (label,value) ← Surface.Frame.namedArgument? arg.term
    return (label.text,{arg with term := value})
  let labels := Surface.Frame.inputLabels target
  let named := Std.HashMap.ofList named
  ⟨fun key mode byValue => Id.run do
    let label := Surface.Frame.inputLabel labels key
    if let some value := named[label]? then return value
    let place := fun e => Input.selectedPlace read? e (Surface.Frame.operandMode .scope (mode e))
    match source.get key with
    | .fields e => return place e
    | .fill value =>
      unless Surface.Frame.operandRange? gap.term matches some (.fill _) do return Input.fromPlace value ""
      let value := Surface.Frame.filledValue value byValue (mode value)
      if let .literal t n := value then return (numeral t n).toInput
      return {gap with term := value}
    | .scope => return place (lookup (Surface.Frame.rangeLabel gap.term label))⟩

def Input.constructorOperands (site : Surface.Site) (defaults : List (String × Int))
    (fields : List (String × String)) (args : List Input) :=
  Surface.Frame.constructorOperands site defaults fields args Input.term
    (fun a e => {a with term := e}) (fun e => Input.fromPlace e "")

def Input.grouped (scope : Source.InputGroups) (target : Option Source.LogicalCall) (given : List Input) (fields : List β)
    (key : β → String) (mode : β → Expr → String) : Core.Result (List Input) :=
  Surface.Frame.groupArguments scope target given fields Input.term
    (fun i term => {i with term}) Input.fromPlace key mode

def Callee.grouped (c : Callee) (given : List Input) : Core.Result (List Input) := do
  let form := Surface.Frame.argumentForm given Input.term
  let fs := c.signature.inputs
  let fields := if c.receiver.isSome then fs.drop 1 else fs
  let given ← if form matches .forwarded then
    Input.grouped c.caller.exits.inputGroups c.signature.frame.logical given fields (·.name) c.signature.forwardedMode
  else pure given
  if (form matches .named) || (given.length < fields.length && c.signature.frame.logical.any (·.defaults?.isSome)
      && !given.any (Surface.Frame.rangeArgument ·.term)) then
    return ← c.signature.namedInputs c.target.toSite fields given Input.term
      (fun a term => {a with term}) (fun e => Input.fromPlace e "")
  return given

private def Callee.inferredInputs (c : Callee) (grouped : List Input) : List Input := Id.run do
  let some gap := grouped.find? (fun a => a.spelling == "..") | return []
  let field := Input.inferred c.caller grouped gap c.signature.frame.logical
  return c.signature.inputs.map (fun f => field.get f.name (c.signature.forwardedMode f) f.byValue)

private def Callee.positionalInputs (c : Callee) (given : List Input) : List Input :=
  let positional := Input.positional given
  match c.receiver with
  | none => positional
  | some (place,mode) => Input.fromPlace place mode :: positional

def Callee.formals (c : Callee) (given : List Input) : Core.Result (List Input) :=
  (c.grouped given).map c.inferredInputs

def Callee.supplied (c : Callee) (given : List Input) : List Input :=
  c.positionalInputs ((c.grouped given).toOption.getD given)

/-- Reconstruct the call row before probing result roles. Ordinary
    method syntax omits the receiver; indexed syntax already includes
    its place, but not the borrow or edit selected by the method. -/
def Callee.yieldArgs (c : Callee) (args : Array Expr) : Array Expr := Id.run do
  if let some (place,mode) := c.receiver then
    let first := if mode.isEmpty then place else Expr.unary (c.written.toSite.token mode) place
    return #[first] ++ args
  if c.indexedMode.isEmpty then return args
  let place := args[0]!
  return args.set! 0 (.unary (place.site.token c.indexedMode) place)

structure BoundInputs where
  supplied : List Input
  inferred : List Input
  actuals : List Input

/-- Group operands once. The reader retains both sides of the forwarding
    rule to record which places the call supplied and which it inferred. -/
def Callee.arguments (c : Callee) (given : List Input) : Core.Result BoundInputs := do
  let grouped ← c.grouped given
  let inferred := c.inferredInputs grouped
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
  | error why => simp [bind,Except.bind,Except.map]
  | ok grouped =>
    simp only [bind,Except.bind,Except.map,Except.toOption,Option.getD_some,Except.ok.injEq,← forwarded_iff]
    cases e : forwarded (c.positionalInputs grouped) (c.inferredInputs grouped) Input.spelling <;>
      simp [pure,Except.pure] <;> rintro rfl rfl <;> simp [e]

private def lenderInputs? (t : Token) (args : Array Expr) : Read (Option (Callee × List Expr)) := do
  let some c ← callee? t args[0]? | return none
  let given := args.toList.mapIdx fun i arg =>
    Input.fromPlace arg (if i == 0 then c.indexedMode else "")
  return some (c,(← liftM (c.arguments given)).actuals.map Input.term)

def lenderCall? (e : Expr) : Read (Option (Callable × List Expr)) := do
  let some (t,args) := invocation e | return none
  return (← lenderInputs? t args).map fun (c,xs) => (c.signature,xs)

def producerInputs? : Surface.Frame.Callables.Producer Read := fun t args => do
  return (← lenderInputs? t args).map fun (c,xs) => (c.target.text,xs)

def initialType (ty : String) (e : Expr) : Read String := do
  let ctx ← read
  let s ← get
  ctx.calls.initialType ctx.source.signature s.scope.names.place (s.types[·]?) ty e
    (Surface.Frame.LocalCall.lender? ctx.localCalls) producerInputs?

private def editedOperands (backing? : Option InputEdits.Backing) (indexed : Bool)
    (t : Token) (args : Array Expr) : Read (List (Option String)) := do
  if indexed then
    if (← (← read).calls.orderedLayout? declaredType? (.call t args)).isSome then return []
  let some c ← callee? t args[0]?
    | return InputEdits.unresolved (← read).source.environment.shapes (← read).calls.nominals t args
  let .ok inputs := c.arguments (args.toList.map (Input.fromPlace · "")) | return [none]
  let captures := ((← read).localCalls[c.target.text]?.map (·.actuals)).getD []
  return InputEdits.targets backing? (← get).scope.names.place c.signature (inputs.actuals.map Input.term) captures

/-- An unresolved edit may alias the receiver. Resolve the names without
    advancing the reader past the point where the parent is selected. -/
def Context.indexEffects (ctx : Context) (s : Environment) (resident : Bool) (src index : Expr) : Bool :=
  if !ctx.editsInput index then false else
  let backing : InputEdits.Backing := ⟨ctx.calls, ctx.source.environment.shapes.placeType? s.types, none⟩
  let edits := InputEdits.affects s.scope.names.place backing ctx.isScalar resident editedOperands src index
  ((edits.run ctx).run' s).toOption.getD true

abbrev Context.editsStorage (ctx : Context) (s : Environment) := ctx.indexEffects s true

def holdBefore (e : Expr) (src : String × Bool) (rhs : Expr) : Read Surface.Frame.ScalarRead := do
  holdBeforeWith ((← read).indexEffects (← get) false) e src rhs

def Input.pair (a b : Input) (dst : Option String := none) (compared := false)
    (shifted := false) (ready expected : Option String := none) : Read (String × String) := do
  let first := fun value => do
    let slot ← match ready with
      | some x => pure (x,false)
      | none => inputSlot value (mayWrite b.term)
    holdBefore a.term slot b.term
  let source := ready.elim a.term fun name => Expr.name (a.term.site.token name)
  let peer := if shifted then none else some b.term
  let target := receivingType dst expected
  if let some ty ← (operandHints (← read) (← get) [a,b]).toOperandContext.contextualScalar? source peer target compared then
    let input : Input → Read String := fun x => do
      let src ← x.atWidth ty
      if ty == "bool" then boolWord x.term.site src else pure src
    let held ← first (input a)
    let y ← if shifted then b.numberInput else input b
    consumes [held]
    return (held.saved, y)
  if shifted then
    let held ← first (a.number a dst)
    let count ← b.numberInput
    consumes [held]
    return (held.saved, count)
  if compared && (← (operandContext (← read) (← get)).unresolved? [a.term,b.term]).isSome then
    throw "anonymous constructor needs an expected operand type"
  if (compared || dst.isNone) && Surface.Frame.signedLiterals a.term b.term then
    let first ← a.eval (some (← temporary "i64"))
    return (first, ← b.number a (some first))
  let input := fun (x other : Input) saved => do
    if compared then
      if ← (← read).source.environment.shapes.wordTest (fun _ => x.typeHint) x.term other.term then return ← x.wordInput
    x.number other dst saved
  let held ← first (input a b none)
  let y ← input b a (some held.saved)
  consumes [held]
  return (held.saved, y)

abbrev selection := selectionWith Context.indexEffects

def Input.pass (term : Input) (ty : String) (expected : Option String) : Read String := do
  let produce := term.readAs none expected
  if ty == "word" then return ← boolWord term.term.site (← produce)
  let context := do return (operandHints (← read) (← get) [term]).toOperandContext
  if let some view ← Surface.Frame.inputView? term.term ty context declaredType? then
    return ← term.readAs (some (← temporary (← initialType view term.term)))
  if ← (operandContext (← read) (← get)).needsInputSlot term.term ty then
    return ← term.readAs (some (← temporary ty))
  produce

private def Input.consumed (arg : Input) (hint : Option String) : Read String := do
  if let some (t, args) := invocation arg.term then
    if let some app := arg.produce? then
      if t.text == "[]" || (← callee? t args[0]?).isSome || (← constructorType? t hint).isSome then
        return ← app hint none
  let ty ← hint.elim (arg.typeHint) pure
  arg.readAs (some (← temporary ty))

private def argument (begin_ : String) (scope : PlaceScope) (c : Callable) (f : Source.Formal)
    (arg : Input) (hint : Option String) (later worker complete : Bool)
    (grants : InputEdits) (changes : Thunk (Core.Result InputEdits)) (i : Nat) :
    Read (NamedInput × Option Surface.Frame.ScalarRead × Bool) := do
  let finish (name : String) (read_ : Option InputRead) (held : Option Surface.Frame.ScalarRead) (saved := false) := do
    let ready ← checkpoint arg.term.site
    return (NamedInput.mk f.name name read_ begin_ ready none,held,saved)
  let home := (← get).choiceLenders?.bind (·.slots.lookup (arg.term.site,f.name))
  modify fun st => match home with
    | some ⟨slot,some ty⟩ => {st with types := st.types.insert slot ty}
    | _ => st
  let grant := home.map (·.slot)
  let ctx ← read
  if let .unary marker e := arg.term then
    if ["edit", "move"].contains marker.text ||
        (marker.text == "&" && (PlacePath.parse e matches some (.root ..))) then
      let (base, fields) ← address e
      if marker.text == "&" then
        let ty ← (if c.typeParams.isEmpty then f.type else none).elim (borrowType e) pure
        let first ← checkpoint marker.toSite
        let loan ← borrow marker.toSite e (some (← temporary ty))
        return ← finish loan (some {place := base, first, access := some (.loan,fields)}) none
      return ← finish (".".intercalate (base :: fields)) none none
  let path? := if arg.term matches .field .. then scope.path? arg.term else none
  let selected ← (path?.filter scope.declaresWord).mapM fun (root,fields) =>
    return ({place := root, first := ← checkpoint arg.term.site, access := some (.field,fields)} : InputRead)
  let storage := complete && c.mode f == .frame && (arg.term matches .name _)
  let detach := !storage && c.detachesValue f complete ctx.calls scope.shapes
  let operand := do
    if c.mode f == .read then
      if let some (root,fields) := path? then
        let path := ".".intercalate (root :: fields)
        if ctx.calls.aggregatePlace scope.shapes (← get).types ctx.source.body.logical.readOnly c f path then
          return path
    if grant.isSome then return ← arg.readAs grant
    if c.mode f == .take && Surface.Frame.computedInput arg.term then return ← arg.consumed hint
    let lexical := (← get).scope
    let (ty,expected) ← (scope.operandContext ctx lexical.declared lexical.fieldNames).inputReceiver c arg.term f hint
    let some ty := ty | arg.readAs none expected
    arg.pass ty expected
  let formal := f.type.bind (ctx.calls.formalType? c)
  let computedLoan := (formal matches some (.ref _)) && grant.isNone &&
    (!complete || c.logical) && !(arg.term matches .name _)
  let slot ← inputSlot operand (!storage && (detach || computedLoan || later))
  let value := slot.1
  let actual ← typeOf value
  let generic := actual.any ctx.calls.abstractInput
  let literal := !complete && detach && value.front.isDigit
  let detached := detach && grant.isNone && slot.2 && actual.any (!ctx.calls.lendsArray f ·)
  let trace ← if let some field := selected then pure (some {field with middle? := some (value,← checkpoint arg.term.site)})
    else if literal || generic || actual.any ctx.isScalar then pure (some {place := value, first := ← checkpoint arg.term.site})
    else pure none
  let aggregate := actual.isSome && !actual.any ctx.isScalar
  let capture ← if storage || actual.isNone || actual.any ctx.calls.reborrows then pure false
    else if formal.any (fun ty => ty.isView || ty matches .slice _) then pure false
    else if computedLoan && slot.2 && actual.any ctx.isScalar then pure true
    else if InputEdits.savedRead grants value then pure true
    else if later && slot.2 then pure ((← liftM changes.get).changesAfter i value)
    else pure false
  let retained := worker && f.byValue && aggregate && scope.types.contains value && !actual.any (ctx.calls.canForget scope.shapes)
  let start := (← get).program.commands.size
  if literal || detached || capture || retained then
    let ty := if literal then "word" else actual.getD ""
    let (op,kind) := ctx.calls.detachInput scope.shapes ty
    let dst ← temporary kind
    effect arg.term.site op [dst,value]
    -- A direct field becomes a read.place instruction. Record the
    -- root and projection, then follow the resulting register.
    if let some (root,fields) := scope.path? arg.term then
      if !fields.isEmpty && value == ".".intercalate (root :: fields) then
        let field : InputRead := {place := root, first := begin_, access := some (.field,fields),
                                  middle? := some (dst,← checkpoint arg.term.site)}
        return ← finish dst (some field) (some {place := dst,saved := dst,start := (← get).program.commands.size}) true
    return ← finish dst trace (some {place := value, saved := dst, start}) true
  -- A field loan opens in the call prelude. A local snapshot, if
  -- required by later operands, has already been recorded above.
  if complete && (formal matches some (.ref _)) && value.contains '.' && !scope.types.contains value then
    return ← finish value none none
  finish value trace (some {place := value, saved := value, start}) grant.isSome

private def pinIndex (pin : Bool) (site : Surface.Site) (src : String) : Read String := do
  if !pin && (← read).source.body.logical.readOnly.contains src then return src
  let dst ← temporary
  effect site "set" [dst,src]
  return dst

def saveIndex (site : Surface.Site) (src : String) : Read String := pinIndex false site src

private def Selected.linked (p : Selected) (site : Surface.Site) (indices : Array (Read String)) (elem : Core.Ty)
    (row : Surface.Frame.Sibling.Row) (held : Surface.Frame.Sibling.Rows) (edit : Bool) (dst hint : Option String) :
    Read (String × Surface.Frame.Sibling.Rows) := do
  let coord (j : Nat) := indices[j]?.getD (throw "missing projected coordinate")
  row.lend (← get).scope.names.place held edit coord (saveIndex site) fun j parent? pos write => do
    let field := {p with root := parent?.getD p.root, steps := p.steps.extract j (j+1)}
    if let some next := p.steps[j+1]? then
      let some ty := (← read).calls.storageType? next.element | throw "missing element type"
      return ← field.lend site #[pure pos] ty write none none
    field.lend site #[pure pos] elem write dst hint

abbrev WorkerCaptures := Surface.Frame.WorkerWindows (String × String) NamedInput

/-- Issue a physical grant or return the checkpoint and adjusted operand
    together. Recursive reads can then discard the window preparation stack. -/
private def prepareArgument (scope : PlaceScope)
    (c : Callable) (f : Source.Formal) (arg : Input) (later worker : Bool)
    (changes : Thunk (Core.Result InputEdits)) (terms : Array Expr) (i : Nat)
    (saved : Windows.Saved) (field? : Option (Surface.Frame.WorkerField NamedInput))
    (views : Array (Surface.Frame.WorkerField NamedInput)) :
    Read (((String × Input) ⊕ NamedInput) × Windows.Saved) := do
  let first ← checkpoint arg.term.site
  let ctx ← read
  let selected := arg.window?.bind fun w =>
    Surface.Frame.Callables.selectedWindow? w.parent <|> do
      let v := scope.inputViews ctx
      guard (!f.type.any v.child)
      v.childWindow? w.parent
  let bound ← arg.prepare?
  let windowRoot? := bound.bind fun input => do
    let w ← input.window?
    return (← PlacePath.parse w.parent).receiver
  let latest ← if bound.isSome then do pure (← get).program.calls.back? else pure none
  let arg := bound.getD arg
  let saved := if bound.isSome then {saved with slots := {}} else saved
  let e := match arg.term with
    | .unary {text := "edit", ..} e => e
    | e => e
  let issued (where_ : String) (request : Grant) (state : Windows.Saved) (projected := false) := do
    let producer? := latest.bind fun call =>
      let origin := scope.path? ((arg.window?.map (·.parent)).getD e)
      call.resultPlace? ((origin.map Prod.fst).getD where_)
    let ready ← checkpoint arg.term.site
    let input := NamedInput.mk f.name where_ none first ready (some {request with producer?,windowRoot?})
    if worker && projected then
      modify fun s => {s with program.workerProjections := s.program.workerProjections.push ⟨scope,arg.term,input⟩}
    return (Sum.inr input,state)
  let edit := arg.term matches .unary {text := "edit", ..} _
  let mut window? := arg.window?
  let root := window?.elim e (·.parent)
  let typed? ← byteProjection? root
  let array? ← if window?.isSome || typed?.isSome then
    arrayField? ((typed?.map Prod.fst).getD root)
    else pure none
  let projected := array?.isSome
  let mut saved := if (window?.isSome || projected) && mayWrite root then {saved with slots := {}} else saved
  let mut projection? := none
  if projected || (window?.isSome && typed?.isSome) then
    let writable := edit || field?.isSome
    let view ← if let some prior := field?.bind (·.view?) then do
      projection? := some prior.opening
      pure prior.actual
    else if let some (p,elem) := array? then do
      let dst? ← typed?.mapM fun (_,layout) => temporary (Core.Ty.bytesOf writable layout.packedFormat?).spelling
      let pin := later || mayWrite e
      let indices := window?.elim arg.indexReads (·.indexReads)
      if let some link := Surface.Frame.WorkerField.row? scope.names.place views e terms saved.rows worker field?.isSome pin then
        let link ← if link.pin && !mayWrite e && !link.grouped then pure (link.after (← liftM changes.get) i) else pure link
        let (v,rows) ← p.linked e.site indices elem link saved.rows writable dst? f.type
        saved := {saved with rows}
        pure v
      else p.lend e.site indices elem writable dst? f.type
    else window?.elim (arg.eval none) fun w => w.acquire (if writable then some arg.term.site else none)
    if window?.all (fun w => typed?.isNone && w.entire) then return ← issued view {indices := [],projection?} saved projected
    window? := window?.map (·.fromSlot view)
  if let some w := window? then
    let w ← if let some (.window _ site lo count) := selected then
      let whole := {w with start := lo,readStart := pure "0",count}
      let keep := {w with acquire := fun _ => whole.open site false none}
      keep.prepared none
    else if w.parent matches .window .. then
      w.prepared (if edit then some arg.term.site else none)
    else pure w
    let child := (scope.inputViews ctx).child
    let endpoint := f.type.any child && w.count.windowEnd?.isSome && c.inputs[1]?.any (fun x => x.type.any child)
    let (root,grant,next) ← w.evaluate later saved (endpoint := endpoint)
    return ← issued root {grant with projection?} next projected
  let slots ← InputEdits.survivingCuts scope.names.place (editedOperands none) arg.term saved.slots
  let next := {saved with slots}
  if let some place := addressWindow? e then
    return ← issued (← borrow e.site place none) {indices := []} next
  if let some (owner,_) := typed? then
    -- A projection after a cut computes a local descriptor. Follow
    -- that value from the completed opening to this argument slot.
    if owner matches .window .. then
      let place ← arg.eval none
      let ready ← checkpoint arg.term.site
      let operand := NamedInput.mk f.name place (some {place, first := ready}) first ready none
      return (Sum.inr operand,next)
    return ← issued (← arg.eval none) {indices := []} next
  if let some read_ := arg.sequence? then
    let ty := f.type.bind (ctx.calls.formalType? c)
    if ty.any (fun t => t.isWindow || (t matches .slice _)) then
      if let some src ← read_ then return ← issued src.name {indices := src.indices} next
  return (.inl (first,arg),next)

abbrev Bindings := List (String × String)

def Callee.Written (c : Callee) (given : List Input) (a : Arguments) :=
  a.supplied = (c.supplied given).map Input.term ∧ (c.formals given).map (List.map Input.term) = .ok a.inferred ∧
    a.callee = c.signature

private def closing (steps : List Surface.Frame.Close) : Read Unit :=
  modify fun s => {s with scope.rescue.closing := steps}

private def keepInput (site : Surface.Site) (words : List String) (retained : Bool) : Read Surface.Frame.Close := do
  let id := (← get).lastClose + 1
  let step : Surface.Frame.Close := ⟨id,words,retained,site⟩
  modify fun s => {s with lastClose := id, scope.rescue := s.scope.rescue.enter step}
  return step

private def withClosing (steps : List Surface.Frame.Close) (op : Read α) : Read α := do
  let outer := (← get).scope.rescue.closing
  closing steps
  let result ← op
  closing outer
  return result

/-- Until both workers enter, failure of a sibling operand still has to
    dispose of the computed inputs of the first worker. -/
def Arguments.preparing (args : Arguments) (op : Read α) : Read α := do
  if args.owners.isEmpty then return ← op
  withClosing (args.untilEntry ++ (← get).scope.rescue.closing) op

def releaseInputs (steps : List Surface.Frame.Close) (unstarted := false) : Read Unit := do
  for step in steps do
    if unstarted || step.onSuccess then close step.site step

/-- After entry only the returned inputs still need refusal cleanup. -/
def Arguments.invoke (args : Arguments) (op : Read α) : Read α :=
  args.onRefusal.elim op (fun steps => withClosing steps op)

def residentBounds (w : WindowRead) (p : PlacePath) (owner : String) (indices : Array String)
    (later : Bool) (saved : Windows.Saved) : Read (Grant × Windows.Saved) := do
  let saved := if mayWrite w.parent then {saved with slots := {}} else saved
  let ty := (← read).calls.storageType? (← typeFor w.parent)
  let stride := (ty.bind Core.Ty.packedFormat?).elim 1 (·.layout.bytes)
  let w := {w with receiver := pure ⟨owner,[]⟩}
  let mut extent := none
  if w.count.windowEnd?.getD w.count matches .name {text := "..", ..} then
    let slots ← indices.toList.reverse.mapM (savedPosition w.parent.site)
    let some root := p.atIndices slots | throw "missing resident coordinate"
    let width := Expr.field root.val.rebuild (w.count.site.token "len")
    extent := some (placeTerm width).toInput.wordInput
  let (_,grant,next) ← w.evaluate later saved stride extent
  return (grant,next)

private def Input.actual (x : Input) :=
  ((Surface.Frame.namedArgument? x.term).map Prod.snd).getD x.term

def Input.residentWindow? (x : Input) : Option (ResultPath Input) := do
  guard x.window?.isNone
  let .unary {text := "edit", ..} arg := x.actual | none
  guard (Surface.Frame.Expressions.indexedWindow? arg).isSome
  x.resultPath?

def Input.resident? (x : Input) (others : List Expr := []) (opened : Option String := none) : Read (Option EditCall.Path) := do
  let place := (← get).scope.names.place
  let some path := EditCall.operand? place others x.actual opened | return none
  let transferred : Read Bool := do
    let rows ← Surface.Frame.residentEdits others.toArray byteProjection?
    return rows.any (Surface.Frame.sharesResident place path.written · true)
  if let some w := x.window? then
    let root := ((← byteProjection? w.parent).map Prod.fst).getD w.parent
    if (← arrayField? root).isSome && !(← transferred) then return none
  else if x.actual matches .unary {text := "edit", ..} _ | .field .. then
    if (← byteProjection? path.written).isSome then
      unless ← transferred do return none
    else if x.actual matches .field .. then return none
  return some path

/-- Reuse a saved index only for the same store within the same parent.
    An unrelated branch of the path gets its own evaluation and snapshot. -/
private def captureRows (scope : PlaceScope) (previous : Array Surface.Frame.ResidentRow)
    (f : Source.Formal) (arg : Input) (path : PlacePath) (owner : String) (saved : Windows.Saved) (pin : Bool) :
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
      let start := (← get).program.commands.size
      let index ← pinIndex pin pos.site place
      held := {held with reads := held.reads.push {place,saved := index,start}}
      rows := rows.push {parent?,store,ty,coordinate,index,elem}
      parent? := some (rows.size - 1)
      indices := indices.push index
    pathFields := fields
  let some last := parent? | throw "missing indexed resident"
  if let some (root,layout) ← byteProjection? path.rebuild then
    pathFields := (Surface.Frame.fieldPath root).2
    let src := Core.Ty.bytesOf (arg.actual matches .unary ..) layout.packedFormat?
    unless (f.type.bind (← read).calls.storageType?).all src.lendsView do throw "resident layout differs"
  rows := rows.modify last fun row => {row with paths := (f.name,pathFields) :: row.paths}
  return (rows,indices,held)

def promoteInteger (site : Surface.Site) (src ty : String) (domain : Core.IntDomain) : Read String := do
  let dst ← temporary ty
  integerInto site (some domain) dst src
  return dst

def Input.lendBuffer (arg : Input) (e : Expr) : Input := Id.run do
  let .window base _ first count := e | return arg
  let arg := arg.borrowed?.getD arg
  let parent : Read SequencePlace := do
    if let some sequence := arg.sequence? then
      if let some src ← sequence then return src
    let (place,keys) ← address base
    return ⟨".".intercalate (place::keys),[]⟩
  let window : WindowRead := ⟨base,parent,first,pure "0",count,pure "..",fun _ => arg.eval none,arg.indexReads⟩
  return {arg with term := e,window? := some window}

private def siblingWorker (site : Surface.Site) (types : List String) : Read String := do
  let (worker,created) ← intern .exchange (Surface.Frame.Sibling.key types)
  if created then
    let steps := (Array.range types.length).map fun i =>
      Command.effect "borrow.place" [s!"dst{i}",s!"src{i}"] .next
    let body : Program := {
      origin := .siblings site (Surface.Frame.Sibling.frame types)
      scopePath := (← get).program.scopePath
      commands := (steps.push (.finish true)).map (site,·)}
    modify fun s => {s with workers := s.workers.push (worker.declaration,body)}
  return worker.target

def siblingCallee (site : Surface.Site) (loans : List String) (issue := true) : Read Callee := do
  let ctx ← read
  let target ← if issue then siblingWorker site loans else pure ""
  let decl := Surface.Frame.Sibling.callable ⟨site.line,.text [],ctx.origin,site.column⟩ loans
  return resolved (← syntaxContext) (site.token target) target decl

def issueArguments (site : Surface.Site) (slots : List (Source.Formal × String))
    (window? : Nat → Source.Formal → Option Surface.Frame.Sibling.Window) (mode : Surface.Frame.WindowEntry) : Read (Array String) :=
  Grants.Partition.check slots window? (mode == .call) do
    let calls := (← read).calls
    let issue (loans args : List String) := do
      let target ← siblingWorker site loans
      let slots ← loans.mapM (temporary ·)
      effect site "call" (target :: args ++ slots) .propagate
      return slots
    let single (f : Source.Formal) (src : String) (w : Surface.Frame.Sibling.Window) := do
      let parent := (← typeOf src).getD (f.type.getD "")
      let some (op,ty) := calls.argumentWindow? parent f | throw "missing window carrier"
      let dst ← temporary ty
      effect site op [dst,src,w.start,w.count] .propagate
      return dst
    calls.lend slots window? mode (← get).scope.names.place typeOf issue single

theorem issueArguments_exact
    (run : ((issueArguments site slots window? mode).run ctx).run before = .ok (places,after)) :
    ∃ steps, Grants.Partition.stages before.program.commands.size after.program.commands = some steps ∧
      Grants.Partition.Exact slots window? (mode == .call) steps places :=
  Grants.Partition.checked run

def NamedInput.window? (x : NamedInput) (term : Expr) : Option Surface.Frame.Sibling.Window := do
  let g ← x.grant?
  guard g.opened?.isNone
  let (a,n) ← g.extent?
  return ⟨a.saved,n.saved,term⟩

private def NamedInput.issued (x : NamedInput) (dst : String) : NamedInput :=
  if x.slot == dst then x else
  let grant := x.grant?.getD {indices := []}
  {x with grant? := some {grant with opened? := some dst}}

def lend (site : Surface.Site) (fields : List Source.Formal) (actual : Array NamedInput)
    (residents : Array Surface.Frame.ResidentRow) (terms : Array Expr) (required := true) : Read (Array NamedInput) := do
  let calls := (← read).calls
  let child := Surface.Frame.Callables.InputViews.child {calls}
  let window? (k : Nat) (f : Source.Formal) : Option Surface.Frame.Sibling.Window := do
    let x := actual[k]!
    guard (!f.type.any child && !residents.any (fun r => (r.paths.lookup x.formal).isSome))
    x.window? terms[k]!
  let slots := fields.zip (actual.toList.map NamedInput.slot)
  let issued ← issueArguments site slots window? (if required then .grant else .call)
  return actual.zipWith NamedInput.issued issued

/-- Keep the current loans and their cleanup obligations in one frame.
    The fold calls the reader once before advancing to the next operand. -/
private structure InputState where
  scan : Bool
  views : Array (Surface.Frame.WorkerField NamedInput)
  held : Windows.Saved
  actual : Array NamedInput
  reads : Surface.Frame.Callables.InputReads
  residents : Array Surface.Frame.ResidentRow
  owed : Surface.Frame.InputOwners

/-- Each actual is read before the next operand. Snapshot obligations
    end at the call, after all expression effects and before publication. -/
private def Callee.evaluateIn (c : Callee) (given : List Input) (scope : PlaceScope)
    (indexed separate : Bool) (results : Read (List (Option String))) (cuts? : Option WorkerCaptures := none) (complete := false) :
    Read ({a // c.Written given a ∧ a.scope = scope} × WorkerCaptures) := do
  match expand : c.arguments given with
  | .error reason => throw reason
  | .ok ⟨supplied,formals,args⟩ =>
    let fields := c.signature.inputs
    let authored := args.map Input.term
    let terms := authored.toArray
    let shared := cuts?.getD {}
    let ctx ← read
    let prepare := do
      let hints ← if c.signature.typeParams.isEmpty then pure {} else do
        (scope.operandHints ctx c.caller.places c.caller.fieldNames args).nestedHints c.signature args (← results) complete
      let st ← get
      let rows ← if shared.fields.isEmpty then pure {} else shared.rows scope.names.place terms byteProjection?
      return (hints,st,rows)
    let (hints,st,rows) ← prepare
    let last := Surface.Frame.lastEdit args (ctx.editsInput ·.term)
    let buffers := scope.inputViews ctx
    let original := frameArguments buffers c.signature complete authored
    let captures := (ctx.localCalls[c.target.text]?.map (·.actuals)).getD []
    let grants := if complete && !c.signature.logical then {} else
      InputEdits.editSlots scope.names.place terms captures
    let changes : Thunk (Core.Result InputEdits) := ⟨fun _ =>
      ((InputEdits.collect scope.names.place (editedOperands none) original.toArray).run ctx).run' st⟩
    let physical := !complete && !c.signature.logical
    let keeps := if physical then
        let yes := c.signature.frame.ok.occupied
        let no := c.signature.frame.err.occupied
        fun f => yes f && no f
      else fun _ => true
    let scan := cuts?.isNone && terms.size > 1
    let start : InputState :=
      ⟨scan,shared.fields,{slots := shared.cuts,rows},#[],{},#[],{since := st.lastClose}⟩
    let step (state : InputState) (i : Nat) (item : Source.Formal × Input) (e : Expr) : Read InputState := do
      let (f,arg) := item
      let owed := state.owed.advance (← get).scope.rescue.closing f.name
      let pending : Bool := i < last
      let state := {state with owed}
      let arg := if (e matches .window ..) && !(arg.term matches .window ..) then
        if (addressWindow? e).isSome then {arg with term := e} else arg.lendBuffer e
      else if (arg.term matches .unary {text := "&", ..} _) && !(e matches .unary ..) then
        arg.borrowed?.getD arg
      else arg
      let marker := match arg.term with | .unary op _ => op.text | _ => ""
      let storage := marker == "edit" || marker == "move"
      if physical && storage && ((marker == "edit") != keeps f) then
        throw s!"physical input '{f.name}' has the wrong transfer mode"
      if indexed then
        let opened ← arg.residentWindow?.elim (pure none) (·.acquire true)
        if let some selection ← arg.resident? original opened then
          let path := selection.parent
          let owner ← name path.receiver
          let first ← checkpoint arg.term.site
          let pin := pending || cuts?.isSome || Surface.Frame.mayEdit arg.term
          let (rows,indices,next) ← captureRows scope state.residents f arg path owner state.held pin
          let mut held := next
          let mut grant? := none
          if let some w := arg.window? then
            let (grant,next) ← residentBounds w path owner indices pending held
            held := next
            grant? := some grant
          else held := {held with slots := {}}
          let item : NamedInput := ⟨f.name,indices[0]!,none,first,← checkpoint arg.term.site,grant?⟩
          return {state with held, actual := state.actual.push item, residents := rows}
      let slot := fun key =>
        (state.actual.find? (·.formal == key)).map (·.actual) <|> Surface.Frame.LocalCall.lender? ctx.localCalls c.target.text key
      let (f,hint) := c.signature.inputStorage f hints slot scope.names.place (terms[·]?)
      let later := pending || (cuts?.isSome && arg.window?.isSome)
      let state := if state.scan && (arg.window?.isSome || (arg.actual matches .field .. | .unary _ (.field ..))) then
        {state with views := Surface.Frame.WorkerField.edits scope.names.place terms, scan := false}
      else state
      let field ← Surface.Frame.WorkerField.index? scope.names.place state.views arg.actual
        (arg.window?.bindM fun w => byteProjection? w.parent) byteProjection?
      let (supplied,next) ← prepareArgument scope c.signature f arg later cuts?.isSome changes terms state.actual.size state.held
        (field.bind (state.views[·]?)) state.views
      let (v,next,saved) ← match supplied with
        | .inr input => pure (input,next,false)
        | .inl (first,a) => do
          let (v,seen,captured) ← argument first scope c.signature f a hint later cuts?.isSome complete grants changes state.actual.size
          pure (v,{next with reads := seen.elim next.reads next.reads.push},captured)
      let views := field.elim state.views fun j => state.views.modify j (·.remember scope.names.place v next.rows)
      let computed := Surface.Frame.computedInput arg.term
      let reader := c.signature.mode f == .read
      let detached := !storage && marker != "&" && c.signature.detachesValue f complete ctx.calls scope.shapes
      let retained := saved || ((f.byValue || reader || (!complete && detached)) && !hint.any scope.shapes.isScalar &&
        !scope.types.contains v.actual && (← get).types.contains v.actual)
      if retained || (computed && c.signature.mode f == .take) then
        unless (← typeOf v.actual).any (ctx.calls.canSkipInputDrop scope.shapes reader detached) do
          discard <| keepInput arg.term.site ["drop",v.actual] (retained && keeps f)
      let s ← get
      let window := arg.window?.isSome
      let reads := if window || v.grant?.isNone || arg.sequence?.isSome then
        state.reads.add ctx.calls scope.shapes c.signature f s.types v.actual state.actual.size window
      else state.reads
      unless st.uses.outer.isEmpty do request v.actual (c.signature.captureMode f)
      return {state with views, held := next, actual := state.actual.push v, reads}
    let ⟨_,views,held,inputs,reads,residents,owed⟩ ←
      Analysis.Indexed.foldPairsM (fields.zip args) original start step
    let mut actual := inputs
    let reads := reads.separateCaptures ctx.calls c.signature st.types captures
    for ⟨pos,_,ty,op⟩ in reads.pending do
      let some v := actual[pos]? | throw "missing repeated input"
      let dst ← temporary ty
      let read? ← v.read?.mapM fun r => do
        let step := some (v.actual,← checkpoint c.target.toSite)
        if op == "borrow.place" && (← typeOf v.actual).any ctx.isScalar then
          return {r with lent? := step}
        return {r with middle? := step}
      effect c.target.toSite op [dst,v.actual]
      actual := actual.set! pos (if v.grant?.isSome then v.issued dst else {v with actual := dst, read?})
    let extent? : String → Option (String × String) := fun name => do
      let x ← actual.find? (·.formal == name)
      let (a,n) ← x.grant?.bind Grant.extent?
      return (a.saved,n.saved)
    let site := c.target.toSite
    if separate then
      for probe in ← Surface.Frame.residentChecks ctx.calls site residents extent? (savedPosition site) do
        let loan ← (Input.fromPlace probe.item probe.mode).eval none
        for (keys,a,n) in probe.windows do
          let parent := ".".intercalate (loan :: keys)
          let some (op,ty) := ctx.calls.window? ((← typeOf parent).getD "") false
            | throw "missing resident window carrier"
          let dst ← temporary ty
          effect site op [dst,parent,a,n] .propagate
          effect site "drop" [dst]
        effect site "drop" [loan]
    let leading := fields.takeWhile (fun f => f.type.any buffers.child)
    let children : List Surface.Frame.ChildCut := leading.zipIdx.filterMap fun (_,i) => do
      let g ← (← actual[i]?).grant?
      let ((a,n),kind) ← g.endpoints? <|> g.extent?.map (·,.count)
      return ⟨a.saved,n.saved,kind⟩
    if !children.isEmpty && children.length != leading.length then throw "incomplete child windows"
    if children.length == 2 && actual[0]!.actual != actual[1]!.actual then throw "different mutable window parents"
    let split? := children[1]?.bind (children[0]!.split? ·)
    if separate && !children.isEmpty && split?.isNone then
      let size ← temporary
      effect site "read.place" [size,actual[0]!.actual,"len"]
      for ⟨a,n,kind⟩ in children do
        if kind != .count then
          effect site "le" [n,size] .propagate
        else
          effect site "le" [a,size] .propagate
          let room ← temporary
          effect site "sub" [room,size,a]
          effect site "le" [n,room] .propagate
    let mut child? : Option Surface.Frame.ChildCall := none
    if let [⟨a,n,_⟩] := children then child? := some (.window a n)
    if let some cut := split? then child? := some (.split cut)
    else if let [⟨a,n,left⟩,⟨c,m,right⟩] := children then
      let b ← if left == .count then arithmetic (site.token "+%") a n none else pure n
      let d ← if right == .count then arithmetic (site.token "+%") c m none else pure m
      child? := some (.ranges a b c d)
      if separate then
        let pass ← label
        let other ← label
        effect site "le" [b,c] (.branch pass other)
        mark site other
        effect site "le" [d,a] .propagate
        mark site pass
    let separate := separate || !residents.isEmpty
    if separate || (cuts?.isNone && actual.size ≥ 2 && original.any Surface.Frame.Sibling.namedCut) then
      actual ← lend site fields actual residents original.toArray separate
    consumes held.reads.toList
    let mut owners := (owed.advance (← get).scope.rescue.closing).owners
    let mut onRefusal := none
    let mut outer := st.scope
    if complete && cuts?.isNone && !owners.isEmpty then
      let (lent,rest) := owners.partition (Surface.Frame.TemporaryOwner.lent (ctx.calls.frameLenders c.signature))
      unless lent.isEmpty do
        retainLenders outer (lent.reverse.toList.map (·.toClose))
        outer := (← get).scope
        owners ← rest.mapM fun o => do
          return {o with toClose := ← keepInput o.site o.words o.onSuccess}
    if !owners.isEmpty then
      let returned := if physical then c.signature.frame.err.withLive fun alive => fields.filter alive
        else c.signature.failureResults
      let restored := Std.HashSet.ofList (returned.map (·.name))
      unless owners.all (·.returned restored) do
        closing outer.rescue.closing
        for o in owners do
          if o.returned restored then discard <| keepInput o.site o.words o.onSuccess
      onRefusal := some (← get).scope.rescue.closing
      retainLenders outer []
    let inputs := actual.toList
    if h : inputs.map NamedInput.formal = fields.map Source.Formal.name ∧ original.length = inputs.length ∧
        Observes scope original inputs then
      let written := supplied.map Input.term
      let inferred := formals.map Input.term
      have selected := (c.arguments_iff).mp expand
      have forwarded : Forward argumentName written inferred authored := selected.2.2.map
      have read := congrArg (Except.map (List.map Input.term)) selected.2.1
      have suppliedEq := congrArg (List.map Input.term) selected.1.symm
      let args : Arguments := ⟨written,inferred,authored,forwarded,buffers,c.signature,complete,original,rfl,
        inputs,h.1,h.2.1,scope,h.2.2,onRefusal,residents,owners.reverse.toList,child?⟩
      return (⟨args,⟨suppliedEq,read,rfl⟩,rfl⟩,⟨held.slots,views,held.rows.arrays⟩)
    else throw s!"input arity of '{c.target.text}'"

def Callee.evaluate (c : Callee) (given : List Input) (indexed := false)
    (results : Read (List (Option String)) := pure []) (separate := !c.signature.retainsOnRefusal) (complete := false) : Read {a // c.Written given a} := do
  let state ← get
  let scope := PlaceScope.mk state.scope.names state.types (← read).source.environment.shapes
  let r ← c.evaluateIn given scope indexed separate results none complete
  return ⟨r.1.val,r.1.property.1⟩

/-- Window coordinates survive preparation of the next worker until an edit. -/
def Callee.taskInputs (c : Callee) (given : List Input) (cuts : WorkerCaptures) (outputs? : Option Bindings := none) :
    Read (Arguments × WorkerCaptures) := do
  let state ← get
  let scope := PlaceScope.mk state.scope.names state.types (← read).source.environment.shapes
  let results := c.signature.vacantHints (outputs?.getD []) nameType
  let (args,next) ← c.evaluateIn given scope false false results (some cuts) outputs?.isSome
  return (args.val,next)

theorem Callee.evaluate_scope {c : Callee} {given : List Input} {args : {a // c.Written given a}}
    (found : ((c.evaluate given indexed results separate complete).run ctx).run start = .ok (args,done)) :
    args.val.scope = ⟨start.scope.names,start.types,ctx.source.environment.shapes⟩ := by
  change (((c.evaluateIn given ⟨start.scope.names,start.types,ctx.source.environment.shapes⟩ indexed separate results none complete).run ctx).run start >>=
    fun (r,next) => pure (⟨r.1.val,r.1.property.1⟩,next)) = .ok (args,done) at found
  obtain ⟨⟨r,_⟩,_,eq⟩ := Core.Result.bind_ok found
  cases eq
  exact r.1.property.2

def Callee.inputs (c : Callee) (given : List Input) : Read Bindings := do
  return (← c.evaluate given).val.row

end Vive.Compiler.Correspondence.Framed
