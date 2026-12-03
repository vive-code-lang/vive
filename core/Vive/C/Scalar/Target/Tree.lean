-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Header

/-! The conditional compilation directives in a scalar worker body.
    A tree contains ordinary lines and balanced groups, each with
    an optional single alternate arm. The target condition queries
    the two predefined optimization macros. -/
namespace Vive.C.Scalar.Preprocessor

abbrev Macros := String → Bool
def speed (macros : Macros) := macros "__OPTIMIZE__" && !macros "__OPTIMIZE_SIZE__"

inductive Directive where
  | simple | grouped | inverted
  deriving Repr, DecidableEq

def Directive.line : Directive → String
  | .simple => "#if defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)"
  | .grouped => "#if (defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__))"
  | .inverted => "#if !(defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__))"

def Directive.takes (fast : Bool) : Directive → Bool
  | .simple | .grouped => fast
  | .inverted => !fast

def opening (s : String) : Option {d : Directive // d.line = s} :=
  if h : Directive.simple.line = s then some ⟨.simple,h⟩
  else if h : Directive.grouped.line = s then some ⟨.grouped,h⟩
  else if h : Directive.inverted.line = s then some ⟨.inverted,h⟩ else none

def condition (fast : Bool) (s : String) := (opening s).map (fun d => d.val.takes fast)

inductive Tree where
  | empty
  | line (text : String) (ordinary : text.startsWith "#" = false)
  | append (a b : Tree)
  | when (d : Directive) (body : Tree)
  | choice (d : Directive) (yes no : Tree)

def Tree.lines : Tree → List String
  | .empty => []
  | .line s _ => [s]
  | .append a b => a.lines ++ b.lines
  | .when d x => d.line :: (x.lines ++ ["#endif"])
  | .choice d a b => d.line :: (a.lines ++ ["#else"] ++ b.lines ++ ["#endif"])

def Tree.active (fast : Bool) : Tree → List String
  | .empty => []
  | .line s _ => [s]
  | .append a b => a.active fast ++ b.active fast
  | .when d x => if d.takes fast then x.active fast else []
  | .choice d a b => if d.takes fast then a.active fast else b.active fast

end Vive.C.Scalar.Preprocessor
