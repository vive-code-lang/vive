-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Format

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

def mathIndex? (names : Array String) (name : String) : Option (Fin names.size) := do
  let i ← names.findIdx? (· == name)
  if h : i < names.size then some ⟨i,h⟩ else none

def mathSymbol (name : String) (p : Precision) := name ++ (if p == .binary32 then "f" else "")

def mathRuntimeSymbol (symbol : String) : Bool :=
  let known := fun n => unaryMath.contains n || binaryMath.contains n || exponentMath.contains n || integerMath.contains n || n == "fma"
  known symbol || (symbol.endsWith "f" && known (symbol.dropRight 1))

end Vive.IEEE
