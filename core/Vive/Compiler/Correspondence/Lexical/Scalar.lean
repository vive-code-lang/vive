-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Lanes.Syntax
import Vive.Surface.Lanes
import Vive.Surface.IntegerOp
import Vive.Compiler.Correspondence.Lexical.Joining
import Vive.Compiler.Correspondence.Lexical.Propagation
import Vive.Compiler.Correspondence.Lexical.Pattern
import Vive.Compiler.Correspondence.SignedWord.Operations

/-! Copyable value expressions in a resolved lexical scope. Reading a name uses
    its nearest binding. An operator's mathematical result must satisfy
    its own domain before an enclosing operator can use it. Conditional
    evaluation chooses exactly one operand. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core (Result)
open Core.IR (WordRelation)

/-- A counted loop saves its cursor and limit across lexical body runs.
    Ordinary names resolve only to named bindings. -/
inductive Binding where
  | named (name : String)
  | subject
  | actuals
  | slot (i : Nat)
  | extent (root : String)
  | snapshot (name : String)
  | first
  | stop
  | cursor
  | limit
  deriving Repr, DecidableEq, Inhabited

instance : Coe String Binding := ⟨.named⟩

instance : ToString Binding where
  toString
    | .named name => name
    | .first => "window start"
    | .stop => "window stop"
    | .extent n => s!"length of {n}"
    | .snapshot name => s!"capture {name}"
    | .actuals => "supplied arguments"
    | .slot i => s!"supplied slot {i}"
    | .subject => "match subject"
    | .cursor => "loop cursor"
    | .limit => "loop limit"

abbrev Scope (α := Packet) := List (Binding × α)
abbrev Named (α : Type) := List (String × α)

def Scope.assign (name : Binding) (value : α) : Scope α → Scope α
  | [] => []
  | (n,v) :: xs => if name = n then (n,value) :: xs else (n,v) :: assign name value xs

def Scope.mapValues (f : α → β) (xs : Scope α) : Scope β :=
  xs.map (fun (name,x) => (name,f x))

theorem Scope.lookup_map (f : α → β) (xs : Scope α) (name : Binding) :
    (xs.mapValues f).lookup name = (xs.lookup name).map f := by
  induction xs with
  | nil => rfl
  | cons pair xs ih =>
    rcases pair with ⟨k,v⟩
    simp only [mapValues,List.map_cons,List.lookup]
    cases (name == k) <;> first | rfl | exact ih

theorem Scope.assign_map (f : α → β) (xs : Scope α) (name : Binding) (value : α) :
    (xs.assign name value).mapValues f = (xs.mapValues f).assign name (f value) := by
  induction xs with
  | nil => rfl
  | cons pair xs ih =>
    rcases pair with ⟨k,v⟩
    by_cases h : name = k <;> simp_all [mapValues,assign]

def relation : String → Option WordRelation
  | "<" => some .less | "<=" => some .atMost | ">" => some .greater | ">=" => some .atLeast
  | "==" => some .equal | "!=" => some .different | _ => none

instance (r : WordRelation) (a b : Nat) : Decidable (r.holds a b) := by
  cases r <;> unfold WordRelation.holds <;> infer_instance

def boolWord (x : Bool) : UInt64 := if x then 1 else 0

def operation (signed : Bool) (token : String) (x y : UInt64) :=
  if signed then SignedWord.calculate token x y else Word.applyWord token false x y

def comparison (signed : Bool) (r : WordRelation) (x y : UInt64) :=
  if signed then boolWord (SignedWord.holds r (SignedWord.integer x) (SignedWord.integer y))
  else boolWord (r.holds x.toNat y.toNat)

inductive WordForm where
  | select (op : Core.IR.Cmp)
  | count (end_ : BitEnd)
  deriving Repr,DecidableEq,Inhabited

def WordForm.eval : WordForm → Packet → Option Packet
  | .select op,[a,b,x,y] => some [if op.eval a b then x else y]
  | .count end_,[x] => some [end_.count x]
  | _,_ => none

inductive Scalar where
  | form (op : WordForm) (args : List Scalar)
  | lit (w : UInt64)
  | var (name : Binding)
  | restrict (range : Shape) (arg : Scalar)
  | binary (token : String) (a b : Scalar) (signed : Bool := false)
  | compare (op : WordRelation) (a b : Scalar) (signed : Bool := false)
  | choose (test yes no : Scalar)
  | wordOp (op : Core.IR.Bin) (left right : Scalar)
  | isolated (args body : Scalar)
  | recover (key : Binding) (expr yes no : Scalar)
  | queued (scope name : String) (rest child : Scalar)
  | invoke (name : Request) (args : List Scalar)
  | tuple (args : List Scalar)
  | variant (tag width : Nat) (args : List Scalar)
  | propagate (contract : Propagation) (arg : Scalar)
  | project (part : Projection) (x : Scalar)
  | update (part : Projection) (x replacement : Scalar)
  | withVar (name : Binding) (value body : Scalar)
  | refuse
  deriving Inhabited

mutual

def Scalar.value (vars : Scope) : Scalar → Computation (Option Packet)
  | .lit w => .done (some [w])
  | .var name => .done (vars.lookup name)
  | .restrict range a => (value vars a).thenSome fun x =>
    .done (if range.contains x then some x else none)
  | .binary op a b signed => (value vars a).asWord.thenSome fun x =>
    (value vars b).asWord.thenSome fun y => .done (Packet.atom (operation signed op x y))
  | .compare r a b signed => (value vars a).asWord.thenSome fun x =>
    (value vars b).asWord.thenSome fun y => .done (some [comparison signed r x y])
  | .choose test yes no => (value vars test).asWord.thenSome fun x =>
    if x = 1 then value vars yes else value vars no
  | .form op args => (Scalar.operands vars args).thenSome fun values => .done (op.eval values)
  | .wordOp op a b => (value vars a).asWord.thenSome fun x =>
    (value vars b).asWord.thenSome fun y => .done (some [op.eval x y])
  | .isolated args body => (value vars args).thenSome fun ws => value [(.actuals,ws)] body
  | .recover key expr yes no =>
    (value vars expr).bind fun v => match v with
      | none => value vars no
      | some xs => value ((key,xs)::vars) yes
  | .queued scope name rest child => Task.queue scope name (fun _ => value vars rest) (fun _ => value vars child)
  | .invoke name args => (Scalar.operands vars args).thenSome fun xs => .ask name xs .done
  | .tuple args => Scalar.operands vars args
  | .variant tag cap args => (Scalar.operands vars args).thenSome fun xs =>
    .done (some (Packet.pack cap tag.toUInt64 0 xs))
  | .propagate contract arg => (value vars arg).thenSome contract.apply
  | .project p arg => (value vars arg).thenSome fun x => .done (some (p.get x))
  | .update p arg rhs => (value vars arg).thenSome fun x =>
    (value vars rhs).thenSome fun r => .done (some (p.set x r))
  | .withVar k x body => (value vars x).thenSome fun v => value ((k,v)::vars) body
  | .refuse => .done none

def Scalar.operands (vars : Scope) : List Scalar → Computation (Option Packet)
  | [] => .done (some [])
  | x::xs => (Scalar.value vars x).thenSome fun w =>
    (Scalar.operands vars xs).thenSome fun ws => .done (some (w++ws))

end

def Scalar.eval (vars : Scope) (e : Scalar) := (e.value vars).asWord

theorem Scalar.propagate_ok {p : Propagation} {arg : Scalar} (ok : p.source.contains xs)
    (source : (arg.value vars).Run log (some (Packet.pack p.incoming 0 0 xs))) :
    ((arg.propagate p).value vars).Run log (some xs) := by
  rw [←List.append_nil log]
  exact source.bind (by simp [p.success ok])

theorem Scalar.propagate_error {p : Propagation} {arg : Scalar} (ok : p.error.contains xs)
    (source : (arg.value vars).Run log (some (Packet.pack p.incoming 1 0 xs))) :
    ((arg.propagate p).value vars).Early log (Packet.pack p.outgoing 1 0 xs) := by
  rw [←List.append_nil log]
  exact source.bind_early (by simp only [Option.elim_some,(p.failure ok).1]; exact .here)

def Scalar.cast (fromSigned : Bool) (toDomain : Domain) (e : Scalar) :=
  let inner := if fromSigned = toDomain.signed then e else e.restrict (.atom .nonnegative)
  inner.restrict toDomain

def typeOf (fn : Surface.CheckedFunction) (s : Surface.Site) : Result Surface.Ty := do
  let some info := fn.exprs[s.key]? | throw s!"missing type at {s.line}:{s.column}"
  return info.type

private def viewName? (fn : Surface.CheckedFunction) : Surface.Expr → Option String
  | .name n => do
    let .view _ ← (typeOf fn n.toSite).toOption <|> fn.params.toList.lookup n.text | none
    return n.text
  | _ => none

/-- Evaluate the endpoints once, in order. Check their order before
    requesting the parent's length. Later operands run after both
    checks have accepted this half-open range. -/
def Scalar.window (root : String) (first stop : Scalar) : Scalar :=
  let lo := Scalar.var .first
  let hi := Scalar.var .stop
  let size := Scalar.invoke (.access root .length) []
  let fits := Scalar.choose (.compare .atMost hi size) (.tuple [lo,hi]) .refuse
  .withVar .first first (.withVar .stop stop (.choose (.compare .atMost lo hi) fits .refuse))

def requestLoan? (fn : Surface.CheckedFunction) : Surface.Expr → Option Loan
  | .window base .. => (viewName? fn base).map fun n => ⟨n,true⟩
  | expr => (viewName? fn expr).map fun n => ⟨n,false⟩

private def actuals (name : String) (args : Array (Option Scalar × Option Loan)) :=
  Scalar.invoke (.procedure name (args.toList.filterMap Prod.snd)) (args.toList.filterMap Prod.fst)

def scalarDomain (types : Surface.TypeEnv) (fn : Surface.CheckedFunction) (s : Surface.Site) : Result Domain := do
  Domain.read types (← typeOf fn s)

private def checkedRead (types : Surface.TypeEnv) (fn : Surface.CheckedFunction)
    (site : Surface.Site) (raw : Scalar) : Result Scalar := do
  let some ty := (fn.exprs[site.key]?).bind Surface.ExprInfo.conversion? | return raw
  return .cast false (← Domain.read types ty) raw

/-- Keep the low data bits and restore the sign of a signed integer. -/
def Scalar.lowBits (rep : Core.IntRep) (x : Scalar) : Scalar :=
  if rep.width == .u64 then x
  else if rep.signed then .wordOp (.ashr rep.width) x (.lit 0)
  else .wordOp .band x (.lit rep.upper.toNat.toUInt64)

def Scalar.maskedCount (rep : Core.IntRep) (k : Scalar) : Scalar :=
  if rep.width == .u64 then k
  else .wordOp .band k (.lit (rep.bits-1).toUInt64)

/-- Signed and narrow data use their own width. The unsigned word already
    has wrapping operators in the ordinary word interpretation. -/
def Scalar.fixedWrap? (rep : Core.IntRep) (op : Surface.IntegerOp)
    (lhs rhs : Scalar) : Option Scalar := do
  if !op.wraps || (!rep.signed && rep.width == .u64) then none
  let reduce := Scalar.lowBits rep
  match op with
  | .wrapAdd => return reduce (.wordOp .add lhs rhs)
  | .wrapSub => return reduce (.wordOp .sub lhs rhs)
  | .wrapMul => return reduce (.wordOp .mul lhs rhs)
  | .wrapShiftL => return reduce (.wordOp .shl lhs (Scalar.maskedCount rep rhs))
  | .wrapShiftR =>
    if rep.signed then return .wordOp (.ashr rep.width) lhs rhs
    return .wordOp .shr (reduce lhs) (Scalar.maskedCount rep rhs)
  | _ => none

def Pattern.choose (p : Pattern) (yes no : Scalar) : Scalar :=
  let x := Scalar.var .subject
  let tag := Scalar.project ⟨0,.atom .word⟩ x
  let bindings := p.bindings.foldr (fun (t,part) body => .withVar (.named t.text) (.project part x) body) yes
  .choose (.compare .equal tag (.lit p.ordinal.toUInt64)) bindings no

/-- Use the resolved nominal type at the original operator. Literals
    supplied as operands may lie outside that domain. Their uses as values
    in locals, arguments and results have the corresponding storage checks. -/
def Scalar.read (types : Surface.TypeEnv) (fn : Surface.CheckedFunction) (e : Surface.Expr) : Result Scalar := do
  match e with
  | .literal _ n =>
    if n < 2^64 then return .lit n.toUInt64
    throw "literal exceeds the unsigned carrier"
  | .boolean _ b => return .lit (boolWord b)
  | .name token => return .var (.named token.text)
  | .awaitTask _ arg => read types fn arg
  | .unary op arg =>
    let value ← read types fn arg
    if op.text == "!" then return .choose value (.lit 0) (.lit 1)
    if op.text == "~" then
      let ty ← typeOf fn op.toSite
      let d ← Domain.read types ty
      let mask := Surface.wordMask (types.integerRep? ty)
      return .restrict d (.binary "^" value (.lit mask) d.signed)
    if op.text == "-" then
      let d ← scalarDomain types fn op.toSite
      if d.signed then
        if let .literal _ n := arg then
          if n ≤ 2^63 then return .lit (SignedWord.encode (-(n : Int)))
          throw "negative literal exceeds the signed carrier"
      return .restrict d (.binary "-" (.lit 0) value d.signed)
    throw s!"unsupported unary operator '{op.text}'"
  | .binary op a b =>
    let lhs ← read types fn a
    let mut rhs ← read types fn b
    if op.text == "&&" then return .choose lhs rhs (.lit 0)
    if op.text == "||" then return .choose lhs (.lit 1) rhs
    if let some r := relation op.text then
      let d ← scalarDomain types fn a.site
      return .compare r lhs rhs d.signed
    let ty ← typeOf fn op.toSite
    let d ← Domain.read types ty
    if let some rep := types.integerRep? ty then
      if let some operator := Surface.IntegerOp.parse? op.text then
        if let some value := Scalar.fixedWrap? rep operator lhs rhs then return .restrict d value
        if (operator matches .shiftL | .shiftR) && rep.bits < 64 then
          rhs := .restrict (.atom ⟨0,(rep.bits-1).toUInt64,false⟩) rhs
    return .restrict d (.binary op.text lhs rhs d.signed)
  | .propagate _ arg =>
    let t ← typeOf fn arg.site
    let expr ← read types fn arg
    if types.isOutcome t then return .propagate (← Propagation.read types t fn.result) expr
    return expr
  | .window base _ first stop =>
    let some name := viewName? fn base | throw "expected a window on an incoming view"
    return .window name (← read types fn first) (← read types fn stop)
  | .index root site pos =>
    let index ← read types fn pos
    if let some n := viewName? fn root then
      return ← checkedRead types fn site (.invoke (.access n .element) [index])
    if let .field base l := root then
      if let some n := viewName? fn base then
        return ← checkedRead types fn site (.invoke (.access n (.packed (← Core.ByteLayout.parse l.text))) [index])
    throw "expected a view projection"
  | .field root name =>
    if name.text = "len" then
      if let some n := viewName? fn root then
        return ← checkedRead types fn name.toSite (.invoke (.access n .length) [])
    let p ← Projection.field types (← typeOf fn root.site) name.text
    return .project p (← read types fn root)
  | .matchValue t scrutinee arms =>
    let ty ← typeOf fn scrutinee.site
    let item ← read types fn scrutinee
    let shape ← Shape.read types (← typeOf fn t.toSite)
    let choices ← arms.mapM fun arm => do
      return (← Pattern.read types ty arm.1 arm.2.1, ← read types fn arm.2.2.2)
    let branch := choices.foldr (fun (p,y) n => p.choose y n) .refuse
    return .withVar .subject item (.restrict shape branch)
  | .call op args =>
    match (fn.exprs[op.toSite.key]?).bind (·.call) with
    | some .lanes =>
      let some intrinsic := Surface.Lanes.parse? op | throw s!"unknown packed operator '{op.text}'"
      let values ← args.mapM (read types fn)
      let lanes ← intrinsic.arguments values.toList (.lit 0) fun
        | .lit bits => Core.IR.LaneWidth.ofBits? bits.toNat
        | _ => none
      return .wordOp (.lanes intrinsic lanes.width) lanes.left lanes.right
    | some .convert =>
      if arity : args.size = 1 then
        let d ← scalarDomain types fn args[0].site
        return .cast d.signed (← scalarDomain types fn op.toSite) (← read types fn args[0])
      throw "conversion requires one operand"
    | some (.procedure n) =>
      let operands ← args.mapM fun arg => do
        let loan := requestLoan? fn arg
        if loan.any (!·.window) then return (none,loan)
        return (some (← read types fn arg),loan)
      return actuals n operands
    | some (.record ty) =>
      let fields ← args.mapM (read types fn)
      return .restrict (← Shape.read types ty) (.tuple fields.toList)
    | some (.alternative ty ord) =>
      let fields ← args.mapM (read types fn)
      let shape ← Shape.read types ty
      return .restrict shape (.variant ord (shape.width-1) fields.toList)
    | _ => throw s!"unsupported lexical call '{op.text}'"
  | _ => throw s!"unsupported lexical expression at {e.site.line}:{e.site.column}"
termination_by sizeOf e
decreasing_by
  all_goals first | decreasing_tactic | skip
  have := Array.sizeOf_lt_of_mem (show arm ∈ arms by assumption)
  rcases arm with ⟨_,_,_,_⟩
  simp_all <;> omega

end Vive.Compiler.Correspondence.Lexical
