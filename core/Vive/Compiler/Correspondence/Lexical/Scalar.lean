-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Computation
import Vive.Compiler.Correspondence.Word
import Vive.Core.IR.Comparison
import Vive.Surface.Types

/-! Scalar expressions in a resolved lexical scope. Reading a name uses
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
  | cursor
  | limit
  deriving Repr, DecidableEq, Inhabited

instance : Coe String Binding := ⟨.named⟩

instance : ToString Binding where
  toString
    | .named name => name
    | .cursor => "loop cursor"
    | .limit => "loop limit"

abbrev Scope (α := UInt64) := List (Binding × α)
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

structure Domain where
  lo : UInt64
  hi : UInt64
  deriving DecidableEq, Repr, Inhabited

def Domain.word : Domain := ⟨0, UInt64.ofNat (2^64-1)⟩
def Domain.boolean : Domain := ⟨0,1⟩

def Domain.unsigned (d : Surface.NumericDomain) := 0 ≤ d.lower ∧ d.lower ≤ d.upper ∧ d.upper < 2^64
instance : Decidable (Domain.unsigned d) := by unfold Domain.unsigned; infer_instance

def Domain.of (d : Surface.NumericDomain) : Domain := ⟨d.lower.toNat.toUInt64,d.upper.toNat.toUInt64⟩

def Domain.read (types : Surface.TypeEnv) (ty : Surface.Ty) : Result Domain := do
  if ty == .named "Bool" then return .boolean
  let some dom := types.domain ty | throw s!"expected a scalar, found {ty.spelling}"
  if unsigned dom then return .of dom
  throw s!"expected an unsigned domain, found {ty.spelling}"

def Domain.contains (d : Domain) (w : UInt64) := d.lo ≤ w ∧ w ≤ d.hi
instance : Decidable (Domain.contains d w) := by unfold Domain.contains; infer_instance

theorem Domain.contains_iff (d : Surface.NumericDomain) (h : unsigned d) :
    (of d).contains w ↔ d.lower ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ d.upper := by
  simp only [of,contains,UInt64.le_iff_toNat_le,UInt64.toNat_ofNat']
  unfold unsigned at h
  omega

def relation : String → Option WordRelation
  | "<" => some .less | "<=" => some .atMost | ">" => some .greater | ">=" => some .atLeast
  | "==" => some .equal | "!=" => some .different | _ => none

instance (r : WordRelation) (a b : Nat) : Decidable (r.holds a b) := by
  cases r <;> unfold WordRelation.holds <;> infer_instance

def boolWord (x : Bool) : UInt64 := if x then 1 else 0

inductive Scalar where
  | lit (w : UInt64)
  | var (name : Binding)
  | restrict (range : Domain) (arg : Scalar)
  | binary (token : String) (a b : Scalar)
  | compare (op : WordRelation) (a b : Scalar)
  | choose (test yes no : Scalar)
  | invoke (name : String) (args : List Scalar)
  deriving Inhabited

mutual

def Scalar.eval (vars : Scope) : Scalar → Computation (Option UInt64)
  | .lit w => .done (some w)
  | .var name => .done (vars.lookup name)
  | .restrict range a => (eval vars a).thenSome fun x =>
    .done (if range.contains x then some x else none)
  | .binary op a b => (eval vars a).thenSome fun x =>
    (eval vars b).thenSome fun y => .done (Word.applyWord op false x y)
  | .compare r a b => (eval vars a).thenSome fun x =>
    (eval vars b).thenSome fun y => .done (some (boolWord (r.holds x.toNat y.toNat)))
  | .choose test yes no => (eval vars test).thenSome fun x =>
    if x = 1 then eval vars yes else eval vars no
  | .invoke name args => (Scalar.operands vars args).thenSome fun xs => .ask name xs .done

def Scalar.operands (vars : Scope) : List Scalar → Computation (Option (List UInt64))
  | [] => .done (some [])
  | x::xs => (Scalar.eval vars x).thenSome fun w =>
    (Scalar.operands vars xs).thenSome fun ws => .done (some (w::ws))

end

def scalarDomain (types : Surface.TypeEnv) (fn : Surface.CheckedFunction) (s : Surface.Site) : Result Domain := do
  let some info := fn.exprs[s.key]? | throw s!"missing type at {s.line}:{s.column}"
  Domain.read types info.type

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
  | .unary op arg =>
    let arg ← read types fn arg
    if op.text == "!" then return .choose arg (.lit 0) (.lit 1)
    if op.text == "-" then
      return .restrict (← scalarDomain types fn op.toSite) (.binary "-" (.lit 0) arg)
    throw s!"unsupported unary operator '{op.text}'"
  | .binary op a b =>
    let lhs ← read types fn a
    let rhs ← read types fn b
    if op.text == "&&" then return .choose lhs rhs (.lit 0)
    if op.text == "||" then return .choose lhs (.lit 1) rhs
    if let some r := relation op.text then return .compare r lhs rhs
    return .restrict (← scalarDomain types fn op.toSite) (.binary op.text lhs rhs)
  | .propagate _ arg => read types fn arg
  | .call op args =>
    match (fn.exprs[op.toSite.key]?).bind (·.call) with
    | some (.convert ty) =>
      if arity : args.size = 1 then
        return .restrict (← Domain.read types ty) (← read types fn args[0])
      throw "conversion requires one operand"
    | some (.procedure n) =>
      let operands ← args.mapM (read types fn)
      return .invoke n operands.toList
    | _ => throw s!"unsupported scalar call '{op.text}'"
  | _ => throw s!"unsupported lexical expression at {e.site.line}:{e.site.column}"
termination_by sizeOf e

end Vive.Compiler.Correspondence.Lexical
