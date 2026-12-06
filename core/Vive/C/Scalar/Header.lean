-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Expressions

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

def preprocessing (condition : String → Option Bool) (stack : List Bool) (selected : List String) :
    List String → Option String
  | [] => if stack.isEmpty then some (String.intercalate "\n" selected.reverse) else none
  | line :: lines => do
    if let some b := condition line then return ← preprocessing condition (b :: stack) selected lines
    match line with
    | "#else" =>
      let b :: outer := stack | none
      preprocessing condition ((!b) :: outer) selected lines
    | "#endif" =>
      let _ :: outer := stack | none
      preprocessing condition outer selected lines
    | _ =>
      guard (!line.startsWith "#")
      preprocessing condition stack (if stack.all id then line :: selected else selected) lines

def source (condition : String → Option Bool) (header name : String) (returnType := "uint64_t") : Option String := do
  let lines := header.splitOn "\n"
  let start := s!"static inline {returnType} {name}("
  let body := lines.dropWhile (!·.startsWith start)
  guard (!body.isEmpty)
  let chunk := body.takeWhile (· != "}")
  guard (chunk.length < body.length)
  preprocessing condition [] [] (chunk ++ ["}"])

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

private def params : Tokens → Option (List (String × Formal) × Tokens)
  | .name ty :: .name name :: tok :: ts => do
    guard (Lexer.identifier name)
    let v := (name, ← formal ty)
    match tok with
    | .symbol ")" => return ([v],ts)
    | .symbol "," =>
      let (more,ts) ← params ts
      return (v :: more,ts)
    | _ => none
  | _ => none

private def expr := Scalar.Parser.expression {intrinsics := true}

private def assignment : Tokens → Option ((String × Expr) × Tokens)
  | .symbol "++" :: .name id :: .symbol ";" :: ts => do
    guard (Lexer.identifier id)
    return ((id,.binary .add (.load (.outer (.name id))) (.literal .int 1)),ts)
  | .name id :: .symbol op :: ts => do
    guard (Lexer.identifier id)
    let (x,.symbol ";" :: rest) ← expr ts | none
    let current := Expr.load (.outer (.name id))
    match op with
    | "<<=" => return ((id,.binary .shl current x),rest)
    | ">>=" => return ((id,.binary .shr current x),rest)
    | _ => none
  | _ => none

private def assignments : Nat → Tokens → Option (List (String × Expr) × Tokens)
  | _,.symbol "}" :: ts => some ([],ts)
  | k+1,ts => do
    let (x,ts) ← assignment ts
    let (more,tail) ← assignments k ts
    return (x :: more,tail)
  | 0,_ => none

private def body : Nat → Tokens → Option (Body × Tokens)
  | _+1,.name "return" :: ts => do
    let (x,.symbol ";" :: tail) ← expr ts | none
    return (.done x,tail)
  | n+1,.name "if" :: .symbol "(" :: ts => do
    let (test,.symbol ")" :: ts) ← expr ts | none
    let (taken,tail) ← match ts with
      | .symbol "{" :: ts => do
        let (yes,.symbol "}" :: rest) ← body n ts | none
        pure (yes,rest)
      | .name "return" :: _ => body n ts
      | _ => none
    let (next,tail) ← body n tail
    return (.branch test taken next,tail)
  | n+1,.name "while" :: .symbol "(" :: ts => do
    let (test,.symbol ")" :: .symbol "{" :: ts) ← expr ts | none
    let (steps,ts) ← assignments n ts
    let (next,tail) ← body n ts
    return (.loop test steps next,tail)
  | n+1,.name ty :: .name name :: .symbol "=" :: ts => do
    guard (Lexer.identifier name)
    let t ← CType.parse? ty
    let (rhs,.symbol ";" :: ts) ← expr ts | none
    let (more,rest) ← body n ts
    return (.bind name t rhs more,rest)
  | _,_ => none

def parse (text name : String) (result := CType.u64) : Option (Function result) := do
  let .name "static" :: .name "inline" :: .name ty :: .name fn :: .symbol "(" :: ts ← Lexer.tokenize text | none
  guard (fn == name && CType.parse? ty == some result)
  let (ps,.symbol "{" :: ts) ← params ts | none
  let (b,[.symbol "}"]) ← body ts.length ts | none
  return ⟨ps,b⟩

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
