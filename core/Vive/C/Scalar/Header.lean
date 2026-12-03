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

private def preprocessing (p : Profile) (stack : List Bool) (selected : List String) :
    List String → Option String
  | [] => if stack.isEmpty then some (String.intercalate "\n" selected.reverse) else none
  | line :: lines => do
    if let some b := condition p line then return ← preprocessing p (b :: stack) selected lines
    match line with
    | "#else" =>
      let b :: outer := stack | none
      preprocessing p ((!b) :: outer) selected lines
    | "#endif" =>
      let _ :: outer := stack | none
      preprocessing p outer selected lines
    | _ =>
      guard (!line.startsWith "#")
      preprocessing p stack (if stack.all id then line :: selected else selected) lines

private def source (p : Profile) (header name : String) : Option String := do
  let lines := header.splitOn "\n"
  let start := s!"static inline uint64_t {name}("
  let body := lines.dropWhile (!·.startsWith start)
  guard (!body.isEmpty)
  let chunk := body.takeWhile (· != "}")
  guard (chunk.length < body.length)
  preprocessing p [] [] (chunk ++ ["}"])

inductive Formal where
  | word | flag
  deriving Repr, DecidableEq

/-- Represent a C bool by its integer promotion. -/
def Formal.assign (ty : Formal) (arg : Number) : Number :=
  match ty with
  | .flag => truth (arg.val != 0)
  | .word => converted .u64 arg.val

abbrev Bindings := List (String × Number)

def environment (values : Bindings) : Lookup
  | .outer (.name id) => (values.lookup id).map fun v => ⟨v.ty,some v.val,true⟩
  | _ => none

inductive Body where
  | done (value : Expr)
  | bind (name : String) (ty : CType) (value : Expr) (more : Body)
  | branch (test : Expr) (taken next : Body)
  deriving Repr, DecidableEq

def Body.eval (helpers : Helpers) (values : Bindings) : Body → Option Number
  | .done x => do return converted .u64 (← x.eval (environment values) helpers).val
  | .bind id ty x more => do
    let rhs ← x.eval (environment values) helpers
    more.eval helpers ((id,converted ty rhs.val) :: values)
  | .branch test taken next => do
    let flag ← test.eval (environment values) helpers
    if flag.val = 0 then next.eval helpers values else taken.eval helpers values

structure Function where
  params : List (String × Formal)
  body : Body
  deriving Repr, DecidableEq

def Function.apply (f : Function) (helpers : Helpers) (args : List Number) : Option Number := do
  guard (f.params.length == args.length)
  let values := List.zipWith (fun (name,ty) x => (name,ty.assign x)) f.params args
  f.body.eval helpers values

namespace Parser

private def formal : String → Option Formal
  | "bool" | "_Bool" => some .flag
  | "uint64_t" => some .word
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
  | n+1,.name ty :: .name name :: .symbol "=" :: ts => do
    guard (Lexer.identifier name)
    let t ← CType.parse? ty
    let (rhs,.symbol ";" :: ts) ← expr ts | none
    let (more,rest) ← body n ts
    return (.bind name t rhs more,rest)
  | _,_ => none

def parse (text name : String) : Option Function := do
  let .name "static" :: .name "inline" :: .name "uint64_t" :: .name fn :: .symbol "(" :: ts ← Lexer.tokenize text | none
  guard (fn == name)
  let (ps,.symbol "{" :: ts) ← params ts | none
  let (b,[.symbol "}"]) ← body ts.length ts | none
  return ⟨ps,b⟩

end Parser

def read (p : Profile) (header name : String) : Option Function := do
  Parser.parse (← source p header name) name

structure Library where
  choose : Function
  min : Function
  max : Function

def readLibrary (p : Profile) (header : String) : Option Library := do
  return ⟨← read p header "vv_select", ← read p header "vv_word_min", ← read p header "vv_word_max"⟩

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
