-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Format
import Vive.Analysis.NameIndex

/-! The scalar math symbols shared by formula checking and the native ABI. -/
namespace Vive.IEEE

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

/-- Each positional operand has one native scalar representation. -/
inductive InputKind where
  | fp (p : Precision) | i32 | u32 | i64 | u64
  deriving Repr, Inhabited, BEq

inductive Builtin where
  | convert (kind : InputKind)
  | exponent (fn : Fin exponentMath.size)
  | integer (fn : Fin integerMath.size)
  | unary (fn : Fin unaryMath.size)
  | binary (fn : Fin binaryMath.size)
  | select | bits

def Builtin.spelling : Builtin → String
  | .convert (.fp .binary32) => "from_f32" | .convert (.fp .binary64) => "from_f64"
  | .convert .i32 => "from_i32" | .convert .i64 => "from_i64"
  | .convert .u32 => "from_u32" | .convert .u64 => "from_u64"
  | .integer i => integerMath[i] | .exponent i => exponentMath[i]
  | .unary i => unaryMath[i] | .binary i => binaryMath[i]
  | .select => "select" | .bits => "bits"

-- Build the typed lookup on first use. Most commands read no formulas.
set_option compiler.extract_closed false in
private def symbols := Thunk.mk fun _ =>
  let calls : List Builtin :=
    [.select, .bits, .convert (.fp .binary32), .convert (.fp .binary64),
     .convert .i32, .convert .u32, .convert .i64, .convert .u64] ++
    (List.finRange integerMath.size).map .integer ++ (List.finRange exponentMath.size).map .exponent ++
    (List.finRange unaryMath.size).map .unary ++ (List.finRange binaryMath.size).map .binary
  Analysis.NameIndex.first Builtin.spelling calls

def builtin? (name : String) := symbols.get.get name

def mathSymbol (name : String) (p : Precision) := name ++ (if p == .binary32 then "f" else "")

def mathRuntimeSymbol (symbol : String) : Bool :=
  let known := fun n => n == "fma" || (builtin? n matches
    some (.integer _) | some (.exponent _) | some (.unary _) | some (.binary _))
  known symbol || (symbol.endsWith "f" && known (symbol.dropRight 1))

end Vive.IEEE
