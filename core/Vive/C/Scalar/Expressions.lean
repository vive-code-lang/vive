-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.TokenReader
import Vive.C.Scalar.WordHelper
import Vive.C.Scalar.WordProduct

/-!
# Reading scalar C expressions

The binding powers are ordered by the C11 expression grammar (A.2.1).
The binary levels associate left, the conditional associates right.
Parentheses and casts are distinguished by the target's type names.
A projection or dereference denotes a place, whose address the
enclosing frame supplies. No side effects occur in this expression
grammar.
-/

namespace Vive.C.Scalar.Parser
open TokenReader (argumentPair)

structure Scope where
  names : List String := []
  tables : List (String × Table) := []
  intrinsics : Bool := false
  product : Option String := none

def Scope.contains (scope : Scope) (id : String) : Bool :=
  scope.names.contains id || (scope.tables.lookup id).isSome

def lookup (scope : Scope) (id : String) : Object :=
  if let some i := scope.names.idxOf? id then .temp i else .outer (.name id)

def fields (value : Expr) : Tokens → Option (Expr × Tokens)
  | .symbol "." :: .name id :: rest => do
    guard (Lexer.identifier id)
    let .load (.outer obj) := value | none
    fields (.load (.outer (.field obj id))) rest
  | .symbol "->" :: .name id :: rest => do
    guard (Lexer.identifier id)
    let .load (.outer obj) := value | none
    fields (.load (.outer (.field (.deref obj) id))) rest
  | rest => some (value,rest)

/-- These standard C macros construct integer literals, even though their
    token sequences have the same shape as a call. -/
def macroType? : String → Option CType
  | "UINT32_C" => some .u32
  | "UINT64_C" => some .u64
  | "INT64_C" => some .i64
  | _ => none

private def macroLiteral (ty : CType) : Tokens → Option (Expr × Tokens)
  | .number n :: .symbol ")" :: rest => fields (.literal ty n) rest
  | _ => none

/-- Fixed constants and integer macros have the same spelling in both
    grammars. Ordinary names have grammar-specific bindings. -/
@[inline] def primaryWith (name : String → TokenReader Expr) : TokenReader Expr
  | .name "CHAR_BIT" :: rest => some (.literal .int 8,rest)
  | .name "UINT8_MAX" :: rest => some (.literal .int 255,rest)
  | .name "UINT16_MAX" :: rest => some (.literal .int 65535,rest)
  -- UINT32_MAX keeps its unsigned type under integer promotion.
  | .name "UINT32_MAX" :: rest => some (.cast .u32 (.literal .i64 4294967295),rest)
  | .name "UINT64_MAX" :: rest => some (.literal .u64 (2^64-1),rest)
  | .name "true" :: rest => some (.literal .int 1,rest)
  | .name "false" :: rest => some (.literal .int 0,rest)
  | .name id :: rest => do
    if let some ty := macroType? id then
      let .symbol "(" :: args := rest | none
      return ← macroLiteral ty args
    name id rest
  | .number n :: rest =>
    fields (.literal (if n < 2^31 then .int else .i64) n) rest
  | .unsignedInt n :: rest => fields (.literal (if n < 2^32 then .u32 else .u64) n) rest
  | .unsigned n :: rest => fields (.literal .u64 n) rest
  | _ => none

def primary (scope : Scope) : TokenReader Expr := primaryWith fun id rest => do
  guard (Lexer.identifier id && (scope.tables.lookup id).isNone)
  let value := Expr.load (lookup scope id)
  if scope.product == some id then
    let .symbol "." :: .name field :: tail := rest | none
    return (← WordProduct.field? field value,tail)
  fields value rest

/-- C11 infix precedence is the same for the scalar and storage grammars.
    Supply the constructors of each grammar, including its short-circuit forms. -/
@[inline] def infixOperator? (binary : Binary → α) (andAlso orElse : α)
    (op : String) : Option (Nat × α) :=
  -- Classify delimiters and single-character operators in one character match.
  if op.length == 1 then
    match op.front with
    | '|' => some (4,binary .bor)
    | '^' => some (5,binary .xor)
    | '&' => some (6,binary .band)
    | '<' => some (8,binary .lt) | '>' => some (8,binary .gt)
    | '+' => some (10,binary .add) | '-' => some (10,binary .sub)
    | '*' => some (11,binary .mul) | '/' => some (11,binary .div)
    | '%' => some (11,binary .rem)
    | _ => none
  else
    match op with
    | "||" => some (2,orElse)
    | "&&" => some (3,andAlso)
    | "==" => some (7,binary .eq) | "!=" => some (7,binary .ne)
    | "<=" => some (8,binary .le) | ">=" => some (8,binary .ge)
    | "<<" => some (9,binary .shl) | ">>" => some (9,binary .shr)
    | _ => none

abbrev infix? := infixOperator? Expr.binary Expr.andAlso Expr.orElse

/-- C binary operators group to the left by raising the right operand's
    binding power. The conditional groups to the right, including in
    the storage grammar with its additional prefix and postfix forms. -/
@[inline] def suffixWith (operator? : String → Option (Nat × (α → α → α))) (conditional : α → α → α → α)
    (read : Nat → TokenReader α) (more : α → TokenReader α) (threshold : Nat) (x : α) : TokenReader α := fun ts => do
  let .symbol name :: tail := ts | return (x,ts)
  if name == "?" && threshold ≤ 1 then
    let (yes,.symbol ":" :: rest) ← read 1 tail | none
    let (no,rest) ← read 1 rest
    return (conditional x yes no,rest)
  let some (prec,f) := operator? name | return (x,ts)
  if prec < threshold then return (x,ts)
  let (y,rest) ← read (prec+1) tail
  more (f x y) rest

def unary? : String → Option Unary
  | "-" => some .negate | "~" => some .invert | "!" => some .logicalNot
  | _ => none

def readCall (expr : TokenReader Expr) (scope : Scope) (id : String) (ts : Tokens) :
    Option (Expr × Tokens) := do
  if let some ty := macroType? id then return ← macroLiteral ty ts
  if id == "vv_select" || id == "vv_select32" then
    let (test,.symbol "," :: ts) ← expr ts | none
    let ((yes,no),rest) ← argumentPair expr ts
    -- Both arguments are evaluated, even when the result uses only one.
    let choice := Expr.wordSelect test yes no
    return (if id == "vv_select32" then .cast .u32 choice else choice,rest)
  if let some fn := Counter.builtin? id then
    guard scope.intrinsics
    let (arg,.symbol ")" :: rest) ← expr ts | none
    return (.builtinCount fn arg,rest)
  if let some fn := Counter.parse? id then
    let (arg,.symbol ")" :: rest) ← expr ts | none
    return (.wordCount fn arg,rest)
  if id == "vv_word_product" then
    let ((x,y),.symbol "." :: .name field :: rest) ← argumentPair expr ts | none
    return (← WordProduct.field? field (WordProduct.full x y),rest)
  if let some fn := WordHelper.Kind.parse? id then
    let ((x,y),rest) ← argumentPair expr ts
    return (fn.call x y,rest)
  if scope.intrinsics && (id == "__builtin_constant_p" || id == "__builtin_unpredictable") then
    let (arg,.symbol ")" :: rest) ← expr ts | none
    return ((if id == "__builtin_constant_p" then .compileTime arg else .unpredictable arg),rest)
  let builtin := scope.intrinsics && (id == "__builtin_elementwise_min" || id == "__builtin_elementwise_max")
  unless id == "vv_word_min" || id == "vv_word_max" || builtin do return ← primary scope (.name id :: .symbol "(" :: ts)
  let ((x,y),rest) ← argumentPair expr ts
  if builtin then return (.elementwise (id == "__builtin_elementwise_max") x y,rest)
  return (.wordExtreme (id == "vv_word_max") x y,rest)

mutual
  def head : Fuel → Scope → Tokens → Option (Expr × Tokens)
    | .done,_,_ => none
    | .more _,_,.name "sizeof" :: .symbol "(" :: .name "unsigned" :: .name "long" :: .name "long" :: .symbol ")" :: rest =>
      some (.literal .u64 8,rest)
    | .more next,scope,.name id :: .symbol "(" :: ts =>
      readCall (read (next ()) scope 1) scope id ts
    | .more next,scope,.name id :: .symbol "[" :: ts => do
      let table ← scope.tables.lookup id
      let (index,.symbol "]" :: rest) ← read (next ()) scope 1 ts | none
      return (.index table index,rest)
    | .more next,scope,.symbol "(" :: ts => do
      if let .name ty :: .symbol ")" :: rest := ts then
        if let some t := CType.parse? ty then
          let (x,ts) ← head (next ()) scope rest
          return (.cast t x,ts)
      let (x,.symbol ")" :: rest) ← read (next ()) scope 1 ts | none
      fields x rest
    | .more next,scope,.symbol "*" :: ts => do
      let (.load (.outer obj),ts) ← head (next ()) scope ts | none
      return (.load (.outer (.deref obj)),ts)
    | .more next,scope,.symbol name :: ts => do
      let op ← unary? name
      let (x,ts) ← head (next ()) scope ts
      return (.unary op x,ts)
    | .more _,scope,ts => primary scope ts

  def read : Fuel → Scope → Nat → Tokens → Option (Expr × Tokens)
    | .done,_,_,_ => none
    | .more next,scope,threshold,ts => do
      let (x,rest) ← head (next ()) scope ts
      suffix (next ()) scope threshold x rest

  def suffix : Fuel → Scope → Nat → Expr → Tokens → Option (Expr × Tokens)
    | .done,_,_,_,_ => none
    | .more next,scope,threshold,x,ts =>
      suffixWith infix? Expr.cond (fun p rest => read (next ()) scope p rest)
        (fun y rest => suffix (next ()) scope threshold y rest) threshold x ts
end

/-- Read one primary, prefix or parenthesized expression, stopping before
    the next binary or conditional operator. -/
def operand (scope : Scope) (tokens : Tokens) : Option (Expr × Tokens) :=
  head (.tokens 2 1 tokens) scope tokens

def expression (scope : Scope) (tokens : Tokens) : Option (Expr × Tokens) :=
  read (.tokens 2 1 tokens) scope 1 tokens

def object (scope : Scope) (tokens : Tokens) : Option (Object × Tokens) := do
  let (.load p,rest) ← expression scope tokens | none
  return (p,rest)

def parseExpr (text : String) : Option Expr := do
  let (x,[]) ← expression {} (← Lexer.tokenize text) | none
  return x

def parsePlace (text : String) : Option Place := do
  let .load (.outer p) ← parseExpr text | none
  return p

end Vive.C.Scalar.Parser
