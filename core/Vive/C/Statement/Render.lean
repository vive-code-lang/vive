-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Statement
import Std.Data.HashMap

namespace Vive.C
namespace Statement

inductive Condition where
  | always
  | flag (test : String) (enabled : Bool)
  | both (x y : Condition)
  | either (x y : Condition)
  deriving DecidableEq

def Condition.under (c : Condition) (test : String) (enabled : Bool) : Condition :=
  if c == .always then .flag test enabled else .both c (.flag test enabled)

def Condition.opposite : Condition → Condition → Bool
  | .flag s a, .flag t b => s == t && a != b
  | _, _ => false

def Condition.union (x y : Condition) : Condition :=
  if x == .always || y == .always || x.opposite y then .always
  else if x == y then x else .either x y

private def Condition.code : Condition → String
  | .always => "1"
  | .flag test yes => (if yes then "(" else "!(") ++ test ++ ")"
  | .both x y => "(" ++ Condition.code x ++ " && " ++ Condition.code y ++ ")"
  | .either x y => "(" ++ Condition.code x ++ " || " ++ Condition.code y ++ ")"

abbrev Targets := Std.HashMap String Condition

def collectTargets (scope : Condition) (uses : Targets) : Statement → Targets
  | .text _ | .mark _ => uses
  | .jump name => uses.alter name fun prior => some (prior.elim scope (Condition.union · scope))
  | .located _ body => collectTargets scope uses body
  | .append l r => collectTargets scope (collectTargets scope uses l) r
  | .whenTarget test y => collectTargets (scope.under test true) uses y
  | .target test y n =>
    collectTargets (scope.under test false) (collectTargets (scope.under test true) uses y) n

def targets (lines : List Statement) : Targets := lines.foldl (collectTargets .always) {}

/-- A checked instruction can expand into several C lines. Every line in
    that expansion belongs to the same Vive statement. -/
def continueAt (loc : String) (code : String) : String :=
  if loc.isEmpty || !code.contains '\n' then code
  else code.replace "\n" ("\n" ++ loc ++ "\n")

def locateText (loc : String) (code : String) : String :=
  if loc.isEmpty then code else loc ++ "\n" ++ continueAt loc code

def write (uses : Targets) (scope : Condition) (loc out : String) : Statement → String
  | .text s => out ++ continueAt loc s
  | .jump name => out ++ "goto " ++ name ++ ";"
  | .mark name => match uses[name]? with
    | none => out
    | some cond =>
      if cond == .always || cond == scope then out ++ name ++ ":"
      else out ++ continueAt loc ("#if " ++ cond.code ++ "\n" ++ name ++ ":\n#endif\n")
  | .located site s =>
    let out := write uses scope site (out ++ "\n" ++ site ++ "\n") s
    if loc.isEmpty then out else out ++ "\n" ++ loc ++ "\n"
  | .append l r => write uses scope loc (write uses scope loc out l) r
  | .whenTarget test y =>
    let out := write uses (scope.under test true) loc (out ++ continueAt loc ("\n#if " ++ test ++ "\n")) y
    out ++ "\n#endif"
  | .target test y n =>
    let out := write uses (scope.under test true) loc (out ++ continueAt loc ("\n#if " ++ test ++ "\n")) y
    write uses (scope.under test false) loc (out ++ continueAt loc "\n#else\n") n ++ "\n#endif"

/-- Each retained jump has a label under exactly the configurations where it
    is referenced. Omitting a label never removes its underlying statement. -/
def renderLines (lines : List Statement) : String :=
  let uses := targets lines
  match lines with
  | [] => ""
  | first :: rest =>
    rest.foldl (fun out line => write uses .always "" (out ++ "\n") line) (write uses .always "" "" first)

end Statement

/-- Labels are resolved over the entire function, including target-specific blocks. -/
def function (signature : String) (body : List Statement) : String :=
  signature ++ " {\n" ++ Statement.renderLines body ++ "\n}"

end Vive.C
