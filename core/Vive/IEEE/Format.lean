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

/-- A closed expression over positional inputs of one floating precision. -/
inductive Expression where
  | input (index : Nat)
  | neg (arg : Expression)
  | binary (op : Binary) (lhs rhs : Expression)
  deriving Repr, Inhabited

def Expression.inputs (e : Expression) : List Nat := collect e []
where
  collect : Expression → List Nat → List Nat
    | .input i, acc => i :: acc
    | .neg a, acc => collect a acc
    | .binary _ a b, acc => collect a (collect b acc)

def Expression.render (input : Nat → String) : Expression → String
  | .input i => input i
  | .neg a => "(-" ++ render input a ++ ")"
  | .binary op a b => "(" ++ render input a ++ " " ++ op.symbol ++ " " ++ render input b ++ ")"

inductive Comparison where | eq | ne | lt | le | gt | ge
  deriving Repr, Inhabited

def Comparison.symbol : Comparison → String
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

end Vive.IEEE
