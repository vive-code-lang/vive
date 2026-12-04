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

/-- A balanced directive reader preserves exact opening lines. The
    grammar determines which lines open a group and which are text. -/
structure Grammar where
  chains : Bool
  Key : Type
  line : Key → String
  special : String → Bool
  opening : (s : String) → Option {d : Key // line d = s}

abbrev simple : Grammar := ⟨false,Directive,Directive.line,(·.startsWith "#"),opening⟩

def otherwise (g : Grammar) (d : g.Key) := "#el" ++ (g.line d).drop 1

inductive Tree (g : Grammar := simple) where
  | empty
  | line (text : String) (ordinary : g.special text = false)
  | append (a b : Tree g)
  | when (d : g.Key) (body : Tree g)
  | choice (d : g.Key) (yes no : Tree g)
  | alternative (enabled : g.chains) (first second : g.Key) (left right : Tree g)

def Tree.lines : Tree g → List String
  | .empty => []
  | .line s _ => [s]
  | .append a b => a.lines ++ b.lines
  | .when d x => g.line d :: (x.lines ++ ["#endif"])
  | .choice d a b => g.line d :: (a.lines ++ ["#else"] ++ b.lines ++ ["#endif"])
  | .alternative _ d e a b => g.line d :: (a.lines ++ [otherwise g e] ++ b.lines ++ ["#endif"])

def Tree.active (fast : Bool) : Tree → List String
  | .empty => []
  | .line s _ => [s]
  | .append a b => a.active fast ++ b.active fast
  | .when d x => if d.takes fast then x.active fast else []
  | .choice d a b => if d.takes fast then a.active fast else b.active fast
  | .alternative _ d e a b => if d.takes fast then a.active fast else if e.takes fast then b.active fast else []

end Vive.C.Scalar.Preprocessor
