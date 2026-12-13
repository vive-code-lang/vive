-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Float
import Vive.Surface.Lanes
import Vive.Surface.Syntax.Tree

/-! Value operations are selected by the unquoted spelling at the call site. -/
namespace Vive.Surface

def Frame.extremum (name : String) := name == "min" || name == "max"

private def wordOperation (name : String) :=
  Frame.extremum name || name == "clz" || name == "ctz" || name == "sext" ||
    name == "sar" || name == "mulhi"

def valueIntrinsic (name : String) :=
  wordOperation name || name == "nameof" || name == "maskof" || name == "static" ||
    (Source.FloatIntrinsic.ofName? name).isSome

def Token.intrinsic (t : Token) (name : String) := t.isIntrinsic && t.text == name

def Token.floatIntrinsic? (t : Token) :=
  if t.isIntrinsic then Source.FloatIntrinsic.ofName? t.text else none

def Token.wordBuiltin (t : Token) :=
  t.isIntrinsic && (wordOperation t.text || (Lanes.parse? t).isSome)

/-- Fold extrema from the left. Each pair keeps its own promotion. -/
def Token.callExpr (t : Token) (args : Array Expr) : Expr :=
  if t.isIntrinsic && Frame.extremum t.text && args.size >= 2 then
    args.foldl (fun x y => .binary t x y) args[0]! 1
  else .call t args

end Vive.Surface
