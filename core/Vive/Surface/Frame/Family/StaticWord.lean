-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Types
import Vive.Surface.Frame.AliasScope
import Vive.Surface.Frame.CodeColumns.Cells
import Vive.Surface.Frame.CodeNames.Mask
import Vive.Surface.Frame.Conditions
import Vive.Surface.Frame.ConstructorShape
import Vive.Surface.Frame.Family.Directive
import Vive.Surface.Frame.Family.Paths
import Vive.Surface.Frame.Family.Declarations
import Vive.Surface.Frame.Logical.CodeScope
import Vive.Surface.Frame.Logical.Inputs
import Vive.Surface.Frame.Logical.SetList
import Vive.Surface.Frame.Numeric
import Vive.Surface.Frame.Operands.Paths
import Vive.Surface.Frame.Scalar
import Vive.Surface.IntegerConstant

/-! Resolve scalar widths after row substitution. Keep a conversion's
    integer type when its value passes through another row. -/
namespace Vive.Surface.Frame.StaticWord

inductive NameUse where
  | annotation | conversion | fields

abbrev TypeAt := Site → String → NameUse → Option String

/-- Procedure bodies see the names resolved for the current file. Earlier
    declaration expansion has only built-in types and its code families. -/
structure Scope where
  codes : DeclarationFamily.BookSource := .pure (.ok {})
  shapes : RecordShapes := {}
  lexical? : Option TypeAt := none
  wrapping : Bool := false
  aliases : Option AliasScope := none

def Scope.operator? (scope : Scope) (op : Token) : Option IntegerOp :=
  let parsed := IntegerOp.parse? op.text
  if scope.wrapping then parsed.map IntegerOp.wrapping else parsed

def Scope.typeAt? (s : Scope) (site : Site) (name : String) (role : NameUse) :=
  s.lexical?.elim (some name) (fun f => f site name role)

def otherwise (path : String) (site : Site) : Option Bool → Except String Bool
  | some taken => .ok (!taken)
  | none => failAt path site "S_SYNTAX" "static else needs a preceding static if at the same indentation"

/-- Each operand may come from the template or from an argument supplied
    by a different file. Resolve the name at the token that introduced it. -/
def resolve (names : TypeNames) (owner? : Site → Option Source.FileExports)
    (callable : String → Bool) (parameter? : Site → String → Option String) : TypeAt := fun site name role =>
  TypeNames.headAt? name fun head => do
    let bound := parameter? site head
    guard (bound != some head)
    let owner := owner? site
    if role matches .fields then
      if let some o := owner then return ← o.nominals[head]?
      return names.getD head head
    unless role matches .annotation do
      let procedure := match owner with | some o => o.procedures.contains head | none => callable head
      guard (!procedure)
    if let some key := bound then return key
    if let some o := owner then return ← (o.nominals : TypeNames).literal? names head
    return names.getD head head

/-- A template-local place can share its spelling with the type
    used in its initializer. Recover only the private head. -/
def Scope.atToken? (s : Scope) (t : Token) (name : String) (use : NameUse) : Option String :=
  if Identifier.privateName name then TypeNames.headAt? name fun root =>
    s.typeAt? t.toSite ({t with text := root} : Token).operandName.text use
  else s.typeAt? t.toSite name use

def Scope.encoding? (s : Scope) (token : Token) (owner : String) (_ : Bool) :=
  (s.atToken? token owner .annotation).filter s.shapes.acceptsBits

def Scope.types? (s : Scope) : Option TypeLookup :=
  s.lexical?.map fun f => {name? := fun site name => f site name .annotation}

def Scope.scalarEndpoint? (scope : Scope) (origin? : Option Token) (ty : String) (key : NumericMember) :=
  scalarMember? scope.shapes.scalar? ty key fun name => do
    let name ← if let some t := origin? then scope.atToken? t name .annotation else some name
    -- A static floating endpoint only supplies its representation.
    if key matches .infinity | .nan then return (← scope.shapes.scalar? name).spelling
    return name

def property (owner : Expr) (key : Token) : Core.Result Int := do
  let some n ← byteLiteralProperty? owner key.text | throw "expected a constant word expression"
  return .ofNat n

/-- Keep the spelling for substitution and the resolved type for
    promotions, width restrictions and result checks. -/
structure Integer where
  name : String
  ty : Core.Ty
  domain : Core.IntDomain
  applied : Bool := false

structure Conversion where
  target : Integer
  raw : Bool

def Scope.conversion? (scope : Scope) (op : Token) : Option Conversion := do
  let selected := op.role matches .integer _
  if selected then
    if op.text == "word" then return ⟨⟨"word",.word,.word,false⟩,false⟩
  else if let some (name,ty) := scope.shapes.bitConstructor? op then
    return ⟨⟨name,ty,← ty.intDomain?,AliasScope.hasArguments scope.aliases name⟩,true⟩
  let name ← if selected then some op.text else scope.atToken? op op.text .conversion
  let ty ← scope.shapes.scalar? name
  return ⟨⟨name,ty,← ty.intDomain?,AliasScope.hasArguments scope.aliases name⟩,false⟩

def typeName (r : Core.IntRep) := if r == ⟨false,.u64⟩ then "word" else r.spelling

def Integer.full (r : Core.IntRep) : Integer :=
  let d := Core.IntDomain.full r
  ⟨typeName r, if d == .word then .word else .ofIntDomain d,d,false⟩

/-- Keep the full bounds of the two literal carriers as constants. -/
def Integer.default (signed : Bool) : Integer :=
  if signed then .full ⟨true,.u64⟩ else .full ⟨false,.u64⟩

def Integer.rep (t : Integer) := t.domain.rep

/-- A literal expression can still receive its type from an enclosing
    operation. A conversion fixes the type at its own boundary. -/
inductive Hint where
  | literal (negative : Bool)
  | boolean
  | fixed (t : Integer)
  | invalid (reason : String)

def Hint.conflict (x y : String) : Hint :=
  .invalid s!"convert {x} and {y} to a common integer type"

def Hint.join : Hint → Hint → Hint
  | .literal p, .literal q => .literal (p || q)
  | .literal signed, .boolean | .boolean, .literal signed => .fixed (.default signed)
  | .literal _, h | h, .literal _ => h
  | .boolean, .boolean => .boolean
  | .boolean, .fixed t | .fixed t, .boolean =>
    if scalarFit .boolean t.ty false matches .wider .. then .fixed t else .conflict "bool" t.name
  | left@(.fixed a), right@(.fixed b) =>
    match scalarFit b.ty a.ty false with
    | .identity => if b.applied && !a.applied then right else left
    | .wider _ => left
    | .checked => if scalarFit a.ty b.ty false matches .wider .. then right else .conflict a.name b.name
  | h@(.invalid ..), _ | _, h@(.invalid ..) => h

def unaryHint (op : Token) (x : Expr) (h : Hint) : Hint :=
  if negativeAtom (.unary op x) then .literal true
  else if op.text == "!" then .boolean
  else if h matches .boolean then
    if op.text == "~" then .invalid "bitwise complement requires an integer"
    else .fixed (.default false)
  else h

def dataHint (kind : Option IntegerOp) (a b : Hint) :=
  let h := if kind.any IntegerOp.shifts then a else Hint.join a b
  if h matches .boolean then
    if kind == some .xor then h else .fixed (.default false)
  else h

def callHint (op : Token) (n : Nat) (arg : Fin n → Hint) : Hint :=
  if h : op.text = "if word" ∧ n = 3 then Hint.join (arg ⟨1,by omega⟩) (arg ⟨2,by omega⟩)
  else if membership op.text then .boolean
  else .literal false

def Hint.resolve (path : String) (op : Token) (context : Option Integer) : Hint → Except String Integer
  | .literal signed => pure (context.getD (.default signed))
  | .boolean => pure (.default false)
  | .fixed t => pure t
  | .invalid msg => failAt path op.toSite "S_SYNTAX" msg

def Hint.rep : Hint → Core.IntRep
  | .fixed t => t.rep
  | .literal signed => ⟨signed,.u64⟩
  | .boolean | .invalid .. => ⟨false,.u64⟩

def Hint.type : Hint → String
  | .fixed t => t.name
  | h => typeName h.rep

/-- An interval supplies a peer to untyped arithmetic. A set checks
    completed values in the subject's signed representation or as words. -/
def inputHint (scope : Scope) (op : Token)
    (args : Array Expr) (arg : Fin args.size → Hint) (result : Hint) : Hint := Id.run do
  if h : op.text = "in []" ∧ 0 < args.size then
    let r := (arg ⟨0,h.2⟩).rep
    return .fixed (.full (if r.signed then r else ⟨false,.u64⟩))
  if (inclusiveRange? op.text).isSome then
    let hints : Array Hint := Array.ofFn arg
    let some name := scope.shapes.intervalPeer? args (hints.map Hint.type)
      | return .fixed (.full ⟨false,.u64⟩)
    let peer := (hints.find? (·.type == name)).getD (.literal false)
    -- Resolve the subject inside the predicate, before the enclosing
    -- operation can constrain the Boolean result.
    let subject : Hint := match (hints[0]? : Option Hint), peer with
      | some (.fixed t), _ => .fixed t
      | _, .literal signed => .fixed (.default signed)
      | _, other => other
    if let (.fixed t, some n) := (subject, args[0]?.bind integerAtom?) then
      if !t.domain.contains n then return .invalid s!"static value is outside {t.name}"
    let context := if peer matches .literal .. then subject else peer
    for h in hints do
      if let conflict@(.invalid ..) := Hint.join subject h then return conflict
    return context
  return result

def checkRep (path : String) (site : Site) (r : Core.IntRep) (n : Int) : Except String Int :=
  if (Core.IntDomain.full r).contains n then .ok n
  else failAt path site "S_SYNTAX" s!"static value is outside {typeName r}"

def Integer.check (t : Integer) (path : String) (site : Site) (n : Int) : Except String Int :=
  if t.domain.contains n then .ok n
  else failAt path site "S_SYNTAX" s!"static value is outside {t.name}"

def limit? : IntegerOp → Option Core.Requirements.IntegerLimit
  | .shiftL | .shiftR => some .width
  | .add | .sub | .mul | .div | .rem => none
  | _ => some .unrestricted

def Integer.result (t : Integer) (limit : Option Core.Requirements.IntegerLimit)
    (path : String) (op : Token) (n : Int) : Except String Int := do
  if let some demand := limit then
    if let .error msg := demand.check t.ty then failAt path op.toSite "S_SYNTAX" msg
  t.check path op.toSite n

def Conversion.apply (c : Conversion) (path : String) (op : Token) (x : Int) :=
  if c.raw then c.target.result (some .unrestricted) path op (c.target.rep.decode (Core.intWord x))
  else c.target.check path op.toSite x

def includes (op : String) : List Int → Option Bool
  | [] => none
  | x :: rest =>
    if op == "in []" then some (rest.contains x)
    else match inclusiveRange? op, rest with
    | some inclusive, [lo,hi] => some (lo ≤ x && (if inclusive then x ≤ hi else x < hi))
    | _, _ => none

/-- A conditional evaluates just one arm. A set or interval checks
    all the supplied words, even if an earlier member already matched. -/
def applyWord (path : String) (op : Token) (n : Nat) (arg : Fin n → Except String Int) :
    Except String Int := do
  if h : op.text = "if word" ∧ n = 3 then
    let x ← arg ⟨0,by omega⟩
    if x == 0 then arg ⟨2,by omega⟩ else arg ⟨1,by omega⟩
  else
    let xs ← (List.finRange n).mapM arg
    let some included := includes op.text xs |
      failAt path op.toSite "S_SYNTAX" (if extremum op.text && op.isIntrinsic then "min and max require at least two operands" else "expected a constant integer expression")
    return if included then 1 else 0

/-- Evaluate the value of a conditional member without evaluating the
    lexical member name as an expression. -/
def callOperand (op : Token) (e : Expr) : Expr :=
  if op.text == "maskof" then (namedArgument? e).elim e Prod.snd else e

theorem operand_size (op : Token) (e : Expr) : sizeOf (callOperand op e) ≤ sizeOf e := by
  unfold callOperand
  split
  · unfold namedArgument?
    split
    · split <;> simp <;> omega
    · simp
  · exact Nat.le_refl _

def memberMask (path family : String) (op : Token) (group : CodeGroup)
    (item : Expr) (value : Unit → Except String Int) : Except String Nat := do
  let some (key,test) := CodeMask.member? item | failAt path op.toSite "S_SYNTAX" "expected a member name in maskof"
  let bit ← Logical.CodeScope.atPath path ((group.value family key.text true).mapError (key.toSite,·))
  if test.isSome then
    if (← value ()) == 0 then return 0
  return bit

def applyMask (scope : Scope) (path : String) (op : Token) (args : Array Expr)
    (arg : Fin args.size → Except String Int) : Except String Int := do
  let some book := args[0]?.bind catalogName? | failAt path op.toSite "S_SYNTAX" "maskof expects a code family"
  let codes ← Logical.CodeScope.atPath path (scope.codes.get.mapError (book.toSite,·))
  let some group := codes.groupAt? book | failAt path book.toSite "S_SYNTAX" (Codes.unknownFamily book.text)
  let bits ← if args.size == 1 then
    Logical.CodeScope.atPath path ((CodeMask.whole group book.text).mapError (book.toSite,·))
  else
    (List.finRange args.size).tail.foldlM (fun mask i => do
      return mask ||| (← memberMask path book.text op group args[i.val] (fun _ => arg i))) 0
  return .ofNat bits

def byteMember (path : String) (x : Int) (e : Expr) : Except String Int := do
  let .name t := e | failAt path e.site "S_SYNTAX" "expected a byte literal"
  match Core.ByteLiterals.decode t.text with
  | .error msg => failAt path t.toSite "S_SYNTAX" msg
  | .ok bytes => return if bytes.any (fun b => (b.toNat : Int) == x) then 1 else 0

def applyCall (scope : Scope) (path : String) (op : Token) (args : Array Expr)
    (arg : Fin args.size → Except String Int) : Except String Int :=
  if op.text == "maskof" && op.isIntrinsic then applyMask scope path op args arg
  else if h : op.text = "in bytes" ∧ args.size = 2 then do
    byteMember path (← arg ⟨0, by omega⟩) args[1]
  else applyWord path op args.size arg

def choiceArm (op : Token) (i : Nat) := op.text == "if word" && i != 0

def callContext (op : Token) (t : Integer) (i : Nat) : Option Integer :=
  if (inclusiveRange? op.text).isSome || choiceArm op i then some t else none

/-- A set uses its subject's full carrier. A choice stores its selected
    arm in the result domain, which can be a restricted range. -/
def argumentLimit (path : String) (op : Token) (i : Nat) (e : Expr) (r : Integer) (value : Except String Int) :=
  if op.text == "in []" || choiceArm op i then value >>= r.check path e.site else value

abbrev Finish := Int → Except String Int
abbrev Reader := Option Integer → Except String Int

/-- A selected operation receives its width from the enclosing expression.
    Keep binary links as data until widths have been resolved. -/
inductive Plan where
  | value (result : Hint) (read : Reader)
  | link (data : Hint) (numeric : Bool) (kind : Option IntegerOp) (path : String) (op : Token) (left right : Plan)

abbrev Plan.hint : Plan → Hint
  | .value h _ => h
  | .link h numeric .. => if numeric then h else Hint.boolean

def Integer.apply (r : Integer) (kind : Option IntegerOp) (path : String) (op : Token) (x y : Int) : Except String Int := do
  if extremum op.text && !(r.domain.contains x && r.domain.contains y) then
    failAt path op.toSite "S_SYNTAX" s!"static value is outside {r.name}"
  match IntegerConstant.operation kind path op x y r.rep.signed r.rep.width with
  | .ok n => if kind.isSome then r.result (kind.bind limit?) path op n else pure n
  | .error _ => failAt path op.toSite "S_SYNTAX" s!"invalid static {r.name} operation: {x} {op.text} {y}"

def calculate (kind : Option IntegerOp) (path : String) (op : Token) (right : Reader) (r : Integer) (x : Int) : Except String Int := do
  if op.text == "&&" && x == 0 then return 0
  if op.text == "||" && x != 0 then return 1
  let y ← right (if kind.any IntegerOp.shifts then none else some r)
  r.apply kind path op x y

/-- Select widths inwards, then apply operators in source order. -/
def Plan.visit (p : Plan) (ctx : Option Integer) (pending : List Finish) : Except String Int :=
  match p with
  | .value _ first => if pending.isEmpty then first ctx else do
    pending.foldlM (fun x step => step x) (← first ctx)
  | .link data numeric kind path op a b => do
    let r ← inline (data.resolve path op (if numeric then ctx else none))
    let step := fun x => inline (calculate kind path op (fun c => visit b c []) r x)
    visit a (some r) (step :: pending)

abbrev Plan.run (p : Plan) (ctx : Option Integer) := p.visit ctx []

def unary (scope : Scope) (path : String) (op : Token) (x : Expr) (arg : Plan) : Plan :=
  let h := unaryHint op x arg.hint
  Plan.value h fun ctx => do
    let r ← h.resolve path op ctx
    let n ← arg.run (if op.text == "!" || integerAtom (.unary op x) then none else some r)
    if op.text == "!" then return if n == 0 then 1 else 0
    if op.text == "~" then r.result (some .unrestricted) path op ((if r.rep.signed then -1 else r.rep.upper) - n)
    else if integerAtom (.unary op x) then checkRep path op.toSite r.rep (-n)
    else if op.text == "-" then r.apply (scope.operator? op) path op 0 n
    else failAt path op.toSite "S_SYNTAX" "expected a constant word operator"

def binary (scope : Scope) (path : String) (op : Token) (a b : Plan) : Plan :=
  let kind := scope.operator? op
  let data := dataHint kind a.hint b.hint
  .link data (kind.isSome || extremum op.text) kind path op a b

/-- A raw conversion needs an encoding on a typed operand. -/
def Conversion.widthless? (c : Conversion) (h : Hint) : Option Core.Ty := do
  guard c.raw
  let .fixed t := h | none
  guard (encodingWindow? .bits t.ty).isNone
  return t.ty

def call (scope : Scope) (path : String) (op : Token) (args : Array Expr)
    (children : Fin args.size → Plan) : Plan :=
  match scope.conversion? op with
  | some c =>
    if one : args.size = 1 then
      let x := children ⟨0, by omega⟩
      Plan.value (.fixed c.target) fun _ =>
        match c.widthless? x.hint with
        | some ty => failAt path op.toSite "S_SYNTAX" (Core.Requirements.noWidth ty)
        | none => x.run (if c.raw then none else some c.target) >>= c.apply path op
    else Plan.value (.fixed c.target) fun _ => failAt path op.toSite "S_SYNTAX" "integer conversion expects one argument"
  | none =>
    let inputs := Vector.ofFn children
    let hints := fun i => (inputs.get i).hint
    let h := callHint op args.size hints
    Plan.value h fun ctx => do
      let r ← (inputHint scope op args hints h).resolve path op ctx
      applyCall scope path op args fun i =>
        argumentLimit path op i args[i.val] r ((inputs.get i).run (callContext op r i))

def Hint.stored? : Hint → Option Core.Ty
  | .fixed t => some t.ty
  | .literal signed => some (Integer.default signed).ty
  | _ => none

def floating? (e : Expr) : Option (Core.Ty × Int) := do
  let .field _ {role := .endpoint name, text := key, ..} := e | none
  let .fp p ← Core.TypeExpr.builtinAtom name | none
  return (.fp p,specialBits p (key == "nan"))

def project (path : String) (key : Token) (part : EncodingPart) (owner : Expr) (receiver : Plan) : Plan :=
  Plan.value (.fixed (.default false)) fun _ => do
    let special := floating? owner
    let ty := special.map Prod.fst <|> receiver.hint.stored?
    let some (offset,width) := ty.bind (encodingWindow? part)
      | failAt path key.toSite "S_SYNTAX" <|
        if receiver.hint matches .boolean then booleanEncodingError else "expected a fixed-width representation"
    let n ← if let some raw := special then pure raw.2 else receiver.run none
    return (n / Core.IntegerBounds.pow2 offset) % Core.IntegerBounds.pow2 width

def plan (scope : Scope) (path : String) : Expr → Plan
  | .literal t n => Plan.value (.literal false) fun ctx => checkRep path t.toSite ((ctx.map Integer.rep).getD ⟨false,.u64⟩) n
  | .boolean _ b => Plan.value .boolean fun _ => pure (if b then 1 else 0)
  | .unary op x => unary scope path op x (plan scope path x)
  | .binary op x y =>
    Expr.foldInfix (m := Id) (fun _ => true) op x y (fun arg _ => plan scope path arg)
      (fun op _ _ => binary scope path op)
  | .call op args => call scope path op args fun i => plan scope path (callOperand op args[i.val])
  | e@(.field owner key) =>
    if let some part := EncodingPart.ofName? key.text then project path key part owner (plan scope path owner)
    else Plan.value (.literal false) fun ctx => match property owner key with
      | .ok n => checkRep path e.site ((ctx.map Integer.rep).getD ⟨false,.u64⟩) n
      | .error msg => failAt path e.site "S_SYNTAX" msg
  | e => Plan.value (.literal false) fun _ => failAt path e.site "S_SYNTAX" "expected a constant word expression"
termination_by e => sizeOf e
decreasing_by
  all_goals first
    | decreasing_tactic
    | exact Nat.lt_of_le_of_lt (operand_size ..) (Nat.lt_of_lt_of_le
        (Array.sizeOf_lt_of_mem (Array.getElem_mem (xs:=args) i.isLt)) (by simp))

def eval (path : String) (site : Site) (p : Plan) : Except String Int := do
  checkRep path site p.hint.rep (← p.run none)

/-- Read grouped arguments in calls that can take several operands. -/
def arguments (ts : Array Token) :=
  if ts.any (fun t => t.text == "maskof" || extremum t.text) then Logical.markedInputs ts else ts

structure Constant where
  number : Int
  boolean : Bool
  hint : Hint

def Constant.spelling (v : Constant) (scope : Scope) : String :=
  if v.boolean then toString (v.number != 0)
  else
    let ty := match v.hint with
      | .fixed t => some (if scope.lexical?.isSome then t.name
          else if t.ty == .word then "word" else t.domain.spelling)
      | _ => none
    integerSpelling ty v.number

def expectedBool (path : String) (at_ : Site) : Except String α :=
  failAt path at_ "S_SYNTAX" "Expected a bool condition. Compare an integer with zero using != 0 or == 0."

def Constant.condition (v : Constant) (path : String) (at_ : Site) : Except String Bool :=
  if v.boolean then pure (v.number != 0) else expectedBool path at_

/-- Check both arms without evaluating either. Numeric operations in an
    unselected arm cannot refuse. After lexical resolution a closed
    expression cannot reinterpret a place as a type or family name. -/
def isBoolean (e : Expr) (closed : Option Scope := none) : Except Site Bool :=
  check e (.ok false) (.ok true)
where
  -- Carry the two possible answers through a chain. A refusal
  -- inside the left operand still precedes one on its right.
  check (e : Expr) (word bool : Except Site Bool) : Except Site Bool :=
    match e with
    | .boolean .. => bool
    | .literal .. => word
    | .field owner key =>
      if (EncodingPart.ofName? key.text).isSome then check owner word word
      else if closed.isSome && (floating? e).isNone && !(owner.bareName?.any (fun t => Core.ByteLiterals.quoted t.text)) then throw e.site
      else word
    | .name t =>
      if closed.isSome && !Core.ByteLiterals.quoted t.text then throw e.site else word
    | .unary op x =>
      if op.text == "!" then check x (.error x.site) bool else check x word word
    | .binary op x y =>
      match check y (.ok false) (.ok true) with
      | .error err => check x (.error err) (.error err)
      | .ok b =>
        if op.text == "&&" || op.text == "||" then
          check x (.error x.site) (if b then bool else .error y.site)
        else if op.text == "^" && b then check x word bool
        else
          let next := if op.text == ":" && !b then .error y.site
            else if (comparison? op.text).isSome then bool else word
          check x next next
    | .call t args => do
      if closed.isNone && (t.role matches .integer _) then return ← word
      let types ← args.attach.mapM fun arg => check arg.val (.ok false) (.ok true)
      if t.text == "if word" then
        unless types[0]! do throw args[0]!.site
        if types[1]! && types[2]! then bool else word
      else if membership t.text then bool
      else if closed.any (fun s => (s.conversion? t).isNone) then throw t.toSite
      else word
    | _ => if closed.isSome then throw e.site else word
  termination_by sizeOf e
  decreasing_by
    all_goals first | decreasing_tactic | have := Array.sizeOf_lt_of_mem arg.property; simp_wf; omega

private def closedWindow? (payload first count : Expr) : Option Expr := do
  let .field _ field := payload | none
  guard (field.text == "bits")
  let .literal _ width ← (bitCount count).toOption | none
  let op := fun symbol => Expr.binary (field.toSite.token symbol)
  let selected := if first matches .literal _ 0 then payload else op ">>" payload first
  if width == 64 then return selected
  return op "&" selected (.literalAt field.toSite (2^width-1))

/-- Resolve windows on the bits of a constant integer. -/
private def resolveWindows : Expr → Expr
  | .field x key => .field (resolveWindows x) key
  | e@(.index payload site start) =>
    (closedWindow? (resolveWindows payload) (resolveWindows start) (.literalAt site 1)).getD e
  | e@(.window payload _ start count) =>
    (closedWindow? (resolveWindows payload) (resolveWindows start) count).getD e
  | .unary op e => .unary op (resolveWindows e)
  | .binary op x y =>
    Expr.foldInfix (m := Id) (fun _ => true) op x y (fun arg _ => resolveWindows arg)
      (fun t _ _ => Expr.binary t)
  | e@(.call t args) =>
    if t.role matches .integer _ then e else
    .call t (args.attach.map fun a => resolveWindows a.val)
  | e => e
decreasing_by
  all_goals first | decreasing_tactic | have := Array.sizeOf_lt_of_mem a.property; simp_wf; omega

def selections (e : Expr) := if window e then resolveWindows e else e
where
  window : Expr → Bool
    | .index .. | .window .. => true
    | .field x _ | .unary _ x => window x
    | .binary _ x y => window y || window x
    | .call t args => !(t.role matches .integer _) && args.attach.any (fun a => window a.val)
    | _ => false
  decreasing_by
    all_goals first | decreasing_tactic | have := Array.sizeOf_lt_of_mem a.property; simp_wf; omega

/-- The caller has already resolved lexical names. A set element has
    the same value regardless of the subject's width. -/
def setMember (scope : Scope) (path : String) (e : Expr) : Except String Int := do
  match e with
  | .literal t n =>
    if n ≥ UInt64.size then failAt path t.toSite "S_SYNTAX" "integer does not fit in a word"
    return n
  | .unary {text := "-", ..} (.literal _ n) => return -(n : Int)
  | _ =>
    let e := selections e
    if let .error site := isBoolean e (some scope) then
      failAt path site "S_SYNTAX" "expected a literal set member or a constant integer expression"
    eval path e.site (plan scope path e)

/-- Read the same expression grammar used for a logical procedure. -/
def value (scope : Scope) (path : String) (tokens : Array Token) (site : Site) : Except String Constant := do
  let eof := (tokens.back?.map Token.toSite).getD site
  let (e,_) ← Pass.finish (expression <* expect "<eof>")
    {path,tokens := (arguments tokens).push (eof.token "<eof>"), typeName? := scope.types?,
     encoding? := scope.encoding?, scalarEndpoint? := scope.scalarEndpoint?}
  let e := selections e
  match isBoolean e with
  | .ok b =>
    let p := plan scope path e
    return ⟨← eval path e.site p,b,p.hint⟩
  | .error at_ => expectedBool path at_

/-- Resolve names with the same reader as a runtime expression.
    Qualified reads and selected family lengths use the enclosing vocabulary. -/
def named (scope : Scope) (path : String) (ts : Array Token) (site : Site) :
    Except String Constant := do
  let ts := selectOperands (Logical.SetList.delimit ts)
  unless ts.any (·.text.contains ':') do return ← value scope path ts site
  let codes ← Logical.CodeScope.atPath path (scope.codes.get.mapError fun msg => (site,msg))
  let words ← codes.resolveWith path ts (some (CodeColumns.unsignedCell codes))
  value scope path words site

def binder (path : String) (ts : Array Token) (i : Nat) :=
  Pass.finish (Family.parameter true <* expect ":=") {path,tokens:=ts,pos:=FamilyDirective.binderHead ts i+1}

def lineEnd (tokens : Array Token) (line i : Nat) :=
  (Logical.Rows.scan tokens line false i false (fun j => tokens[j]!.text != "<eof>")).1

def atLine (scope : Scope) (path : String) (tokens : Array Token) (site : Site) (start : Nat) : Except String (Constant × Nat) := do
  let stop := lineEnd tokens site.line start
  return (← named scope path (tokens.extract start stop) site,stop)

/-- A whole `nameof` initializer supplies a code member's spelling. -/
def nameOf? (ts : Array Token) : Option (Token × Array Token) := do
  guard (ts[0]?.any (·.operandName.text == "nameof") && ts[1]?.any (·.text == "(") && ts.back?.any (·.text == ")"))
  let ts := selectOperands ts
  let (family,c) ← (Pass.finish reference {path := "",tokens := ts,pos := 2}).toOption
  let comma := ts[c.pos]?.any (·.text == ",")
  guard (comma || !Template.adjacent ts (c.pos-1))
  return (family,ts.extract (if comma then c.pos+1 else c.pos) (ts.size-1))

def computed (scope : Scope) (path : String) (ts : Array Token) (site : Site) :
    Except String String := do
  let some (family,operand) := nameOf? ts | return (← named scope path ts site).spelling scope
  let n := (← named scope path operand site).number
  let codes ← Logical.CodeScope.atPath path (scope.codes.get.mapError fun msg => (site,msg))
  let some g := codes.groupAt? family | failAt path family.toSite "S_SYNTAX" (Codes.unknownFamily family.text)
  let some spelling := g.spelling? (toString n)
    | failAt path family.toSite "S_SYNTAX" s!"no member of '{family.text}' has value {n}"
  return spelling

/-- Preserve the token spelling, including escapes, at every substituted
    use. An unused binding still checks the literal. -/
def initializer (scope : Scope) (path : String) (ts : Array Token) (site : Site) :
    Except String String :=
  if ts.size == 1 && Core.ByteLiterals.quoted ts[0]!.text then
    match Core.ByteLiterals.measure ts[0]!.text with
    | .ok _ => .ok ts[0]!.text
    | .error msg => failAt path ts[0]!.toSite "S_SYNTAX" msg
  else computed scope path ts site

def read (scope : Scope) (path : String) (tokens : Array Token) (i : Nat) : Except String (String × String × Nat) := do
  let (key,c) ← binder path tokens i
  let stop := lineEnd tokens tokens[i]!.line c.pos
  let val ← initializer scope path (tokens.extract c.pos stop) tokens[i]!.toSite
  return (key,val,stop)

end Vive.Surface.Frame.StaticWord
