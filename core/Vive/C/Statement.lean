-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap

namespace Vive.C

/-- Keep jumps and target alternatives until all labels in this C function
    are known. Plain statement text carries no control-flow edges. -/
inductive Statement where
  | text (code : String)
  | jump (name : String)
  | mark (name : String)
  | append (left right : Statement)
  | located (directive : String) (body : Statement)
  | whenTarget (test : String) (yes : Statement)
  | target (test : String) (yes no : Statement)
  deriving BEq

namespace Statement

instance : Coe String Statement := ⟨text⟩
instance : Append Statement := ⟨append⟩
instance : HAppend String Statement Statement := ⟨fun s r => append (text s) r⟩
instance : HAppend Statement String Statement := ⟨fun l s => append l (text s)⟩

def mapJumps (rename : String → String) : Statement → Statement
  | .jump name => .jump (rename name)
  | .located loc body => .located loc (mapJumps rename body)
  | .append l r => .append (mapJumps rename l) (mapJumps rename r)
  | .whenTarget test y => .whenTarget test (mapJumps rename y)
  | .target test y n => .target test (mapJumps rename y) (mapJumps rename n)
  | s => s

def retarget (old newName : String) := mapJumps fun name => if name == old then newName else name

def join (sep : String) : List Statement → Statement
  | [] => text ""
  | x :: xs => xs.foldl (fun p q => p ++ sep ++ q) x

private inductive Condition where
  | always
  | flag (test : String) (enabled : Bool)
  | both (x y : Condition)
  | either (x y : Condition)
  deriving DecidableEq

private def Condition.under (c : Condition) (test : String) (enabled : Bool) : Condition :=
  if c == .always then .flag test enabled else .both c (.flag test enabled)

private def opposite : Condition → Condition → Bool
  | .flag s a, .flag t b => s == t && a != b
  | _, _ => false

private def Condition.union (x y : Condition) : Condition :=
  if x == .always || y == .always || opposite x y then .always
  else if x == y then x else .either x y

private def Condition.code : Condition → String
  | .always => "1"
  | .flag test yes => (if yes then "(" else "!(") ++ test ++ ")"
  | .both x y => "(" ++ Condition.code x ++ " && " ++ Condition.code y ++ ")"
  | .either x y => "(" ++ Condition.code x ++ " || " ++ Condition.code y ++ ")"

private abbrev Targets := Std.HashMap String Condition

private def collect (scope : Condition) (uses : Targets) : Statement → Targets
  | .text _ | .mark _ => uses
  | .jump name => uses.alter name fun prior => some (prior.elim scope (Condition.union · scope))
  | .located _ body => collect scope uses body
  | .append l r => collect scope (collect scope uses l) r
  | .whenTarget test y => collect (scope.under test true) uses y
  | .target test y n =>
    collect (scope.under test false) (collect (scope.under test true) uses y) n

private def targets (lines : List Statement) : Targets := lines.foldl (collect .always) {}

/-- A checked instruction can expand into several C lines. Every line in
    that expansion belongs to the same Vive statement. -/
private def continueAt (loc : String) (code : String) : String :=
  if loc.isEmpty || !code.contains '\n' then code
  else code.replace "\n" ("\n" ++ loc ++ "\n")

def locateText (loc : String) (code : String) : String :=
  if loc.isEmpty then code else loc ++ "\n" ++ continueAt loc code

private def write (uses : Targets) (scope : Condition) (loc out : String) : Statement → String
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

private def Condition.holds (features : String → Bool) : Condition → Bool
  | .always => true
  | .flag test enabled => features test == enabled
  | .both l r => Condition.holds features l && Condition.holds features r
  | .either l r => Condition.holds features l || Condition.holds features r

private theorem holds_under (features : String → Bool) (c : Condition) (s : String) (b : Bool) :
    (c.under s b).holds features = (c.holds features && (features s == b)) := by
  cases c <;> simp [Condition.under,Condition.holds]

private theorem holds_union (features : String → Bool) (x y : Condition) :
    (x.union y).holds features = (x.holds features || y.holds features) := by
  unfold Condition.union
  split
  · rename_i h
    rcases Bool.or_eq_true_iff.mp h with hu | ho
    · rcases Bool.or_eq_true_iff.mp hu with hx | hy
      · obtain rfl := beq_iff_eq.mp hx; simp [Condition.holds]
      · obtain rfl := beq_iff_eq.mp hy; simp [Condition.holds]
    · cases x with
      | flag s a =>
        cases y with
        | flag t b =>
          obtain ⟨ht, hb⟩ := Bool.and_eq_true_iff.mp ho
          obtain rfl := beq_iff_eq.mp ht
          change true = ((features s == a) || (features s == b))
          cases a <;> cases b <;> cases features s <;> simp_all
        | always | both | either => simp [opposite] at ho
      | always | both | either => cases y <;> simp [opposite] at ho
  split
  · rename_i h; obtain rfl := beq_iff_eq.mp h; simp
  rfl

/-- Whether a selected target configuration contains a syntactic jump. -/
def hasJump (features : String → Bool) (name : String) : Statement → Bool
  | .text _ | .mark _ => false
  | .jump dest => name == dest
  | .located _ body => hasJump features name body
  | .append l r => hasJump features name l || hasJump features name r
  | .whenTarget test y => features test && hasJump features name y
  | .target test y n => if features test then hasJump features name y else hasJump features name n

private def enabled (features : String → Bool) (m : Targets) (name : String) : Bool :=
  (m[name]?).any (Condition.holds features)

private theorem collect_correct (features : String → Bool) (name : String) (s : Statement)
    (scope : Condition) (m : Targets) :
    enabled features (collect scope m s) name =
      (enabled features m name || (scope.holds features && hasJump features name s)) := by
  induction s generalizing scope m with
  | text | mark => simp [hasJump,collect]
  | jump dest =>
    by_cases eq : name = dest
    · subst dest
      cases prior : m[name]? <;> simp [collect,enabled,prior,hasJump,holds_union,Bool.or_comm]
    · simp [collect,enabled,Std.HashMap.getElem?_alter,hasJump,eq,Ne.symm eq]
  | located loc body ih => simpa only [collect,hasJump] using ih scope m
  | append l r il ir =>
    simp only [collect,ir,il,hasJump]
    cases enabled features m name <;> cases scope.holds features <;> simp
  | whenTarget test y iy =>
    simp only [collect,iy,holds_under,hasJump]
    cases features test <;> simp
  | target test y n iy ih =>
    simp only [collect,ih,iy,holds_under,hasJump]
    cases features test <;> simp

private theorem fold_correct (features : String → Bool) (name : String) (lines : List Statement) (m : Targets) :
    enabled features (lines.foldl (collect .always) m) name =
      (enabled features m name || lines.any (hasJump features name)) := by
  induction lines generalizing m with
  | nil => simp
  | cons s tail ih => simp [ih,collect_correct,Condition.holds,Bool.or_assoc]

/-- Interpret the renderer's condition for a label in a selected target build. -/
def labelEnabled (features : String → Bool) (name : String) (lines : List Statement) : Bool :=
  enabled features (targets lines) name

/-- In every assignment of target flags the function-wide label condition
    is true precisely when its selected statement bodies contain a jump to it. -/
theorem targets_exact (features : String → Bool) (name : String) (lines : List Statement) :
    labelEnabled features name lines = lines.any (hasJump features name) := by
  unfold labelEnabled targets
  rw [fold_correct]
  simp [enabled]

end Statement

def label (pc : Nat) := "L" ++ toString pc

def go (pc : Nat) := Statement.jump (label pc)

/-- Evaluate the condition even if both edges reach the same block. -/
def branch (condition : String) (yes no : Nat) : Statement :=
  "if (" ++ condition ++ ") " ++ go yes ++ " " ++ go no

def mark (pc : Nat) := Statement.mark (label pc)

/-- Labels are resolved over the entire function, including target-specific blocks. -/
def function (signature : String) (body : List Statement) : String :=
  signature ++ " {\n" ++ Statement.renderLines body ++ "\n}"

end Vive.C
