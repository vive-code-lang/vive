-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Execution
import Vive.C.Scalar.Expressions
import Vive.C.Reader

/-!
# Reading scalar helper definitions from a supplied runtime header

The caller supplies either the source of the active header or its
preprocessed C. A function starts with a static inline declaration
and ends with a closing brace at the beginning of a line. Parse
its complete declaration and body. The supported directives select
the compiler and individual builtin availability. The surrounding
preprocessor environment and linkage of the definitions are assumed.
-/
namespace Vive.C.Scalar.Header

structure Profile where
  clang : Bool := false
  elementMin : Bool := false
  elementMax : Bool := false
  deriving Repr

private def condition (p : Profile) : String → Option Bool
  | "#ifdef __clang__" => some p.clang
  | "#if __has_builtin(__builtin_elementwise_min)" => some p.elementMin
  | "#if __has_builtin(__builtin_elementwise_max)" => some p.elementMax
  | _ => none

inductive Formal where
  | word | u32 | flag
  deriving Repr, DecidableEq

/-- Represent a C bool by its integer promotion. -/
def Formal.assign (ty : Formal) (arg : Number) : Number :=
  match ty with
  | .flag => truth (arg.val != 0)
  | .word => converted .u64 arg.val
  | .u32 => converted .u32 arg.val

abbrev Bindings := List (String × Number)

def environment (values : Bindings) : Lookup
  | .outer (.name id) => (values.lookup id).map fun v => ⟨v.ty,some v.val,true⟩
  | _ => none

inductive Body where
  | done (value : Expr)
  | bind (name : String) (ty : CType) (value : Expr) (more : Body)
  | branch (test : Expr) (taken next : Body)
  | loop (test : Expr) (steps : List (String × Expr)) (next : Body)
  deriving Repr, DecidableEq

def mutate (helpers : Helpers) (values : Bindings) : List (String × Expr) → Option Bindings
  | [] => some values
  | (id,rhs) :: steps => do
    let dest ← values.lookup id
    let value ← rhs.eval (environment values) helpers
    mutate helpers ((id,converted dest.ty value.val) :: values) steps

/-- Each unit of fuel evaluates one while condition, including the
    last test that exits the loop. Assignments execute in source order. -/
def iterate (helpers : Helpers) (test : Expr) (steps : List (String × Expr)) : Nat → Bindings → Option Bindings
  | 0,_ => none
  | k+1,values => do
    let flag ← test.eval (environment values) helpers
    if flag.val = 0 then return values
    iterate helpers test steps k (← mutate helpers values steps)

def Body.eval (helpers : Helpers) (values : Bindings) (b : Body) (fuel := 0) (result := CType.u64) : Option Number :=
  match b with
  | .done x => do return converted result (← x.eval (environment values) helpers).val
  | .bind id ty x more => do
    let rhs ← x.eval (environment values) helpers
    more.eval helpers ((id,converted ty rhs.val) :: values) fuel result
  | .branch test taken next => do
    let flag ← test.eval (environment values) helpers
    if flag.val = 0 then next.eval helpers values fuel result else taken.eval helpers values fuel result
  | .loop test steps next => do next.eval helpers (← iterate helpers test steps fuel values) fuel result

structure Function (result : CType := .u64) where
  params : List (String × Formal)
  body : Body
  deriving Repr, DecidableEq

def Function.apply (f : Function result) (helpers : Helpers) (args : List Number) (fuel := 0) : Option Number := do
  guard (f.params.length == args.length)
  let values := List.zipWith (fun (name,ty) x => (name,ty.assign x)) f.params args
  f.body.eval helpers values fuel result

namespace Parser

private def formal : String → Option Formal
  | "bool" | "_Bool" => some .flag
  | "uint64_t" => some .word
  | "uint32_t" => some .u32
  | _ => none

open Read (skip accept named after)
private def identifier : Read String := do
  let id ← named
  guard (Lexer.identifier id)
  return id

private def param : Read (String × Formal) := do
  let ty ← liftM (formal (← named))
  return (← identifier,ty)

private def expr : Read Expr := Scalar.Parser.expression {intrinsics := true}
private def statement : Read Expr := expr <* skip ";"

private def assignment : Read (String × Expr) := do
  let inc ← accept "++"
  let id ← identifier
  let current := Expr.load (.outer (.name id))
  if inc then
    skip ";"
    return (id,.binary .add current (.literal .int 1))
  if ← accept "<<=" then return (id,.binary .shl current (← statement))
  return (id,.binary .shr current (← after ">>=" statement))

private def test : Read Expr := after "(" expr <* skip ")"

private def body : Fuel → Read Body
  | .done => failure
  | .more next => do
    match ← named with
    | "return" => return .done (← statement)
    | "if" =>
      let cond_ ← test
      let yes ← if ← accept "{" then body (next ()) <* skip "}" else
        Body.done <$> after "return" statement
      return .branch cond_ yes (← body (next ()))
    | "while" =>
      let cond_ ← test
      let steps ← after "{" (Read.many assignment)
      return .loop cond_ steps (← after "}" (body (next ())))
    | ty =>
      let t ← liftM (CType.parse? ty)
      let id ← identifier
      let rhs ← after "=" statement
      return .bind id t rhs (← body (next ()))

def parse (text name : String) (result := CType.u64) : Option (Function result) := do
  Read.complete (do
    let ty ← after "static inline" named
    guard (CType.parse? ty == some result)
    Read.equal named name
    let ps ← after "(" (TokenReader.parameters param)
    skip "{"
    let b ← body (.length (← get))
    skip "}"
    return ⟨ps,b⟩) (← Lexer.tokenize text)

end Parser

def readIf (condition : String → Option Bool) (header name : String) : Option Function := do
  Parser.parse (← source condition header name) name

def read (p : Profile) (header name : String) : Option Function := readIf (condition p) header name

structure Library where
  choose : Function
  choose32 : Function .u32
  min : Function
  max : Function

def readLibrary (p : Profile) (header : String) : Option Library := do
  let narrow ← source (condition p) header "vv_select32" "uint32_t"
  return ⟨← read p header "vv_select", ← Parser.parse narrow "vv_select32" .u32,
    ← read p header "vv_word_min", ← read p header "vv_word_max"⟩

abbrev Hints := Expr → Bool

def noneLinked (known : Hints) : Helpers :=
  { select := fun _ _ _ => none, extreme := fun _ _ _ => none, known }

/-- Resolve calls in dependency order. Only min and max can call
    select. Every other external call has no interpretation here. -/
def Library.link (lib : Library) (known : Hints) : Helpers :=
  let empty := noneLinked known
  let select := fun c yes no => lib.choose.apply empty [c,yes,no]
  let base := {empty with select}
  { select, extreme := fun hi x y => (if hi then lib.max else lib.min).apply base [x,y] }

end Vive.C.Scalar.Header
