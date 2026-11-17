import Std

/-! Scalar formats and operation tags used by the value IR and IEEE arithmetic. -/
namespace Vive.IEEE

inductive Precision where | binary32 | binary64
  deriving Repr, DecidableEq, Inhabited

def Precision.spelling : Precision → String | .binary32 => "f32" | .binary64 => "f64"

inductive Binary where | add | sub | mul | div
  deriving Repr, Inhabited

def Binary.symbol : Binary → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/"

inductive Comparison where | eq | ne | lt | le | gt | ge
  deriving Repr, Inhabited

def Comparison.symbol : Comparison → String
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

def Comparison.ofSymbol? : String → Option Comparison
  | "==" => some .eq | "!=" => some .ne | "<" => some .lt | "<=" => some .le
  | ">" => some .gt | ">=" => some .ge | _ => none

/-- Homogeneous C math functions. An index records both the checked arity and
    an actual library symbol, so source text never becomes a C callee name. -/
def unaryMath : Array String := #[
  "acos","acosh","asin","asinh","atan","atanh","cbrt","ceil","cos","cosh","erf","erfc",
  "exp","exp2","expm1","fabs","floor","lgamma","log","log10","log1p","log2","logb",
  "nearbyint","rint","round","sin","sinh","sqrt","tan","tanh","tgamma","trunc"]

def binaryMath : Array String := #[
  "atan2","copysign","fdim","fmax","fmin","fmod","hypot","nextafter","pow","remainder"]

/-- C math functions taking a floating value and a signed integer exponent. -/
def exponentMath : Array String := #["ldexp", "scalbn"]

/-- C's signed long and long long results are extended to a Core word. -/
def integerMath : Array String := #["lrint","llrint"]

def mathIndex? (names : Array String) (name : String) : Option (Fin names.size) := do
  let i ← names.findIdx? (· == name)
  if h : i < names.size then some ⟨i,h⟩ else none

def mathSymbol (name : String) (p : Precision) := name ++ (if p == .binary32 then "f" else "")

def mathRuntimeSymbol (symbol : String) : Bool :=
  let known := fun n => unaryMath.contains n || binaryMath.contains n || exponentMath.contains n || integerMath.contains n || n == "fma"
  known symbol || (symbol.endsWith "f" && known (symbol.dropRight 1))

/-- Each positional operand has one native scalar representation. -/
inductive InputKind where
  | fp (p : Precision) | i32 | u32 | i64 | u64
  deriving Repr, Inhabited, BEq

def InputKind.conversion? : String → Option InputKind
  | "from_i32" => some .i32 | "from_u32" => some .u32
  | "from_i64" => some .i64 | "from_u64" => some .u64
  | "from_f32" => some (.fp .binary32) | "from_f64" => some (.fp .binary64)
  | _ => none

def InputKind.cType : InputKind → String
  | .fp .binary32 => "float" | .fp .binary64 => "double"
  | .i32 => "int32_t" | .u32 => "uint32_t" | .i64 => "int64_t" | .u64 => "uint64_t"

inductive FormulaResult where | number | predicate | integer
  deriving BEq, Inhabited

inductive Logical where | conjunction | disjunction
  deriving Repr, Inhabited

def Logical.symbol : Logical → String
  | .conjunction => "&&" | .disjunction => "||"

/-- Arithmetic has the formula's precision. A conversion explicitly names
    the native type of an input before it participates in that arithmetic. -/
inductive Expression where
  | input (index : Nat)
  | convertInput (source : InputKind) (index : Nat)
  | bits (value : UInt64)
  | neg (arg : Expression)
  | math1 (fn : Fin unaryMath.size) (arg : Expression)
  | mathExponent (fn : Fin exponentMath.size) (arg : Expression) (exponent : Nat)
  | mathInteger (fn : Fin integerMath.size) (arg : Expression)
  | math2 (fn : Fin binaryMath.size) (lhs rhs : Expression)
  | binary (op : Binary) (lhs rhs : Expression)
  | compare (op : Comparison) (lhs rhs : Expression)
  | logical (op : Logical) (lhs rhs : Expression)
  | logicalNot (arg : Expression)
  | select (op : Comparison) (lhs rhs yes no : Expression)
  | conditional (condition yes no : Expression)
  deriving Repr, Inhabited

/-- A predicate is a boolean at the native ABI and a zero-or-one Core word.
    Keep implicit C conversions out of the checked expression language. -/
def Expression.resultType : Expression → Except String FormulaResult
  | .input _ | .bits _ | .convertInput .. => pure .number
  | .mathInteger _ a => do
    unless (← a.resultType) == .number do throw "expected a floating operand"
    return .integer
  | .neg a | .math1 _ a | .mathExponent _ a _ => do
    unless (← a.resultType) == .number do throw "expected a floating operand"
    return .number
  | .binary _ a b | .math2 _ a b => do
    unless (← a.resultType) == .number && (← b.resultType) == .number do
      throw "expected floating operands"
    return .number
  | .compare _ a b => do
    unless (← a.resultType) == .number && (← b.resultType) == .number do
      throw "expected floating comparison operands"
    return .predicate
  | .logical _ a b => do
    unless (← a.resultType) == .predicate && (← b.resultType) == .predicate do
      throw "expected predicate operands"
    return .predicate
  | .logicalNot a => do
    unless (← a.resultType) == .predicate do throw "expected a predicate operand"
    return .predicate
  | .select _ a b yes no => do
    unless (← a.resultType) == .number && (← b.resultType) == .number do
      throw "expected floating comparison operands"
    let result ← yes.resultType
    unless (← no.resultType) == result do throw "select alternatives must have the same scalar type"
    return result
  | .conditional c yes no => do
    unless (← c.resultType) == .predicate do throw "expected a predicate in select"
    let result ← yes.resultType
    unless (← no.resultType) == result do throw "select alternatives must have the same scalar type"
    return result

private def Expression.bindings (p : Precision) (e : Expression) : List (Nat × InputKind) := collect e []
where
  collect : Expression → List (Nat × InputKind) → List (Nat × InputKind)
    | .input i, acc => (i,.fp p) :: acc
    | .convertInput source i, acc => (i,source) :: acc
    | .mathExponent _ a i, acc => collect a ((i,.i32) :: acc)
    | .bits _, acc => acc
    | .neg a, acc | .math1 _ a, acc | .mathInteger _ a, acc | .logicalNot a, acc => collect a acc
    | .binary _ a b, acc | .math2 _ a b, acc | .compare _ a b, acc | .logical _ a b, acc => collect a (collect b acc)
    | .select _ a b yes no, acc => collect a (collect b (collect yes (collect no acc)))
    | .conditional c yes no, acc => collect c (collect yes (collect no acc))

def Expression.inputs (e : Expression) : List Nat := (e.bindings .binary64).map Prod.fst

def Expression.argumentKinds (p : Precision) (first : Expression) (rest : List Expression := []) :
    Except String (Array InputKind) := do
  let uses := (first :: rest).flatMap (·.bindings p)
  let gap := "ambient expression inputs must be numbered consecutively from x0"
  let mut slots := Array.replicate uses.length (none : Option InputKind)
  for (i,kind) in uses do
    if i >= slots.size then throw gap
    if let some known := slots[i]! then
      if known != kind then throw s!"ambient input x{i} has conflicting scalar types"
    else slots := slots.set! i (some kind)
  let mut result := #[]
  for i in [:slots.size] do
    if let some kind := slots[i]! then
      unless i == result.size do throw gap
      result := result.push kind
  return result

def Expression.render (p : Precision) (input : Nat → String) (bits : UInt64 → String) (e : Expression) : String :=
  String.join (tokens e [])
where
  tokens : Expression → List String → List String
    | .input i, rest => input i :: rest
    | .convertInput _ i, rest => ("((" ++ (InputKind.fp p).cType ++ ")(" ++ input i ++ "))") :: rest
    | .bits n, rest => bits n :: rest
    | .neg a, rest => "(-" :: tokens a (")" :: rest)
    | .mathExponent fn a i, rest =>
      (mathSymbol exponentMath[fn] p ++ "(") :: tokens a (", " :: input i :: ")" :: rest)
    | .mathInteger fn a, rest => (mathSymbol integerMath[fn] p ++ "(") :: tokens a (")" :: rest)
    | .math1 fn a, rest => (mathSymbol unaryMath[fn] p ++ "(") :: tokens a (")" :: rest)
    | .math2 fn a b, rest => (mathSymbol binaryMath[fn] p ++ "(") :: tokens a (", " :: tokens b (")" :: rest))
    | .binary op a b, rest => "(" :: tokens a ((" " ++ op.symbol ++ " ") :: tokens b (")" :: rest))
    | .logicalNot a, rest => "(!" :: tokens a (")" :: rest)
    | .compare op a b, rest => "(" :: tokens a ((" " ++ op.symbol ++ " ") :: tokens b (")" :: rest))
    | .logical op a b, rest => "(" :: tokens a ((" " ++ op.symbol ++ " ") :: tokens b (")" :: rest))
    | .select op a b yes no, rest =>
      "(" :: tokens a ((" " ++ op.symbol ++ " ") :: tokens b (" ? " :: tokens yes (" : " :: tokens no (")" :: rest))))
    | .conditional c yes no, rest => "(" :: tokens c (" ? " :: tokens yes (" : " :: tokens no (")" :: rest)))


end Vive.IEEE
