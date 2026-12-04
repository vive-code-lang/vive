-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Preprocessor.Speed
import Vive.C.Scalar.Target.Unit

/-! Partially evaluate balanced worker directives. Conditions determined
    solely by the speed setting select one arm. The other conditions,
    including target attributes and byte order, retain their original
    opening lines and both arms. A selected worker contains no macro
    definitions or includes that could change the incoming environment. -/
namespace Vive.C.Preprocessor.Projection
open Scalar.Preprocessor (Grammar readWith)

inductive Control where
  | expression (text : String)
  | defined (key : String) (positive : Bool)

def control (line : String) : Option Control := do
  let line := line.trim
  guard (line.startsWith "#")
  let (op,body) := identifier (line.drop 1).trimLeft
  match op with
  | "if" => return .expression body.trim
  | "ifdef" => return .defined body.trim true
  | "ifndef" => return .defined body.trim false
  | _ => none

def Control.evaluate (cfg : Settings) (defs : Defines) : Control → Option Bool
  | .expression s => test cfg defs s
  | .defined key positive => some ((defs.lookup key).isSome == positive)

def Control.pick (fast : Bool) : Control → Option Bool
  | .expression s => (Speed.inspect s).map (·.pick fast)
  | .defined .. => none

theorem Control.valid {c : Control} (picked : c.pick (Speed.enabled defs) = some take) : c.evaluate cfg defs = some take := by
  cases c
  · obtain ⟨t,_,rfl⟩ := Option.map_eq_some'.mp picked
    exact t.valid cfg defs
  · contradiction

structure Directive where
  text : String
  test_ : Control
  recognized : control text = some test_

private def opening (line : String) : Option {d : Directive // d.text = line} :=
  match read : control line with
  | some t => some ⟨⟨line,t,read⟩,rfl⟩
  | none => none

abbrev grammar : Grammar := ⟨true,Directive,Directive.text,fun text =>
  let line := text.trimLeft
  line.startsWith "#" && !line.startsWith "#pragma ",opening⟩
abbrev Tree := Scalar.Preprocessor.Tree grammar

def active (cfg : Settings) (defs : Defines) : Tree → Option (List String)
  | .empty => some []
  | .line s _ => some [s]
  | .append a b => do return (← active cfg defs a) ++ (← active cfg defs b)
  | .when key a => do if ← key.test_.evaluate cfg defs then active cfg defs a else return []
  | .choice key a b => do if ← key.test_.evaluate cfg defs then active cfg defs a else active cfg defs b
  | .alternative _ key alt a b => do
    if ← key.test_.evaluate cfg defs then active cfg defs a
    else if ← alt.test_.evaluate cfg defs then active cfg defs b else return []

def reduce (pick : Control → Option Bool) : Tree → Tree
  | .empty => .empty
  | .line s h => .line s h
  | .append a b => .append (reduce pick a) (reduce pick b)
  | .when key a => match pick key.test_ with
    | some true => reduce pick a
    | some false => .empty
    | none => .when key (reduce pick a)
  | .choice key a b => match pick key.test_ with
    | some true => reduce pick a
    | some false => reduce pick b
    | none => .choice key (reduce pick a) (reduce pick b)
  | .alternative _ key alt a b => .alternative rfl key alt (reduce pick a) (reduce pick b)

/-- The selected and original trees produce exactly the same lines
    when all remaining conditions are evaluated on the real target. -/
theorem preserved (t : Tree) (pick : Control → Option Bool)
    (sound : ∀ k take, pick k = some take → k.evaluate cfg defs = some take) :
    active cfg defs (reduce pick t) = active cfg defs t := by
  induction t with
  | empty | line => rfl
  | alternative _ _ _ _ _ ih ih' => simp only [reduce,active,ih,ih']
  | append _ _ ih ih' => simp only [reduce,active,ih,ih']
  | when key a ih =>
    cases h : pick key.test_ with
    | none => simp only [reduce,h,active,ih]
    | some b =>
      have truth := sound _ _ h
      cases b <;> simp [reduce,h,active,truth,ih]
  | choice key a b ih ih' =>
    cases h : pick key.test_ with
    | none => simp only [reduce,h,active,ih,ih']
    | some v =>
      have truth := sound _ _ h
      cases v <;> simp [reduce,h,active,truth,ih,ih']

theorem visible (t : Tree) (cfg : Settings) (defs : Defines) :
    active cfg defs (reduce (Control.pick (Speed.enabled defs)) t) = active cfg defs t :=
  preserved t _ (fun _ _ h => Control.valid h)

def relevantWith (pick : Control → Option Bool) (s : String) :=
  s.contains '#' && (s.splitOn "\n").any fun line => ((control line).bind pick).isSome

def relevant := relevantWith (Control.pick false)

def applyIf (need : String → Bool) (pick : Control → Option Bool) (s : String) : Option String :=
  if need s then
    (readWith grammar (s.splitOn "\n")).map fun t => String.intercalate "\n" (reduce pick t.val).lines
  else some s

theorem parsed (hit : applyIf need pick text = some output) : output = text ∨
    ∃ t : Tree, t.lines = text.splitOn "\n" ∧ String.intercalate "\n" (reduce pick t).lines = output := by
  unfold applyIf at hit
  split at hit
  · obtain ⟨tree,_,eq⟩ := Option.map_eq_some'.mp hit
    exact .inr ⟨tree.val,tree.property,eq⟩
  · exact .inl (Option.some.inj hit.symm)

def applyWith := applyIf relevant

def select (fast : Bool) := applyWith (Control.pick fast)

theorem body (hit : select fast text = some output) : output = text ∨
    ∃ t : Tree, t.lines = text.splitOn "\n" ∧
      String.intercalate "\n" (reduce (Control.pick fast) t).lines = output ∧
      ∀ cfg defs, Speed.enabled defs = fast → active cfg defs (reduce (Control.pick fast) t) = active cfg defs t := by
  rcases parsed hit with same | ⟨tree,source_,output_⟩
  · exact .inl same
  · exact .inr ⟨tree,source_,output_,fun cfg defs h => h ▸ visible tree cfg defs⟩

/-- Evaluate the selected directives directly using the definitions
    and builtin queries supplied to the runtime-header reader. -/
def probe (cfg : Settings) (defs : Defines) (c : Control) : Option Bool :=
  if (c.pick false).isSome then c.evaluate cfg defs else none

theorem probe_eq (cfg : Settings) (defs : Defines) : probe cfg defs = Control.pick (Speed.enabled defs) := by
  funext c
  cases c with
  | defined => rfl
  | expression s =>
    cases h : Speed.inspect s with
    | none => simp [probe,Control.pick,h]
    | some t => simp [probe,Control.pick,h,Control.evaluate,t.valid]

def source (cfg : Settings) (defs : Defines) := Scalar.Preprocessor.compile (applyWith (probe cfg defs))
def specialize (fast : Bool) := Scalar.Preprocessor.compile (select fast)
def sensitive (u : TranslationUnit) := u.definitions.any relevant

theorem selected (cfg : Settings) (defs : Defines) : source cfg defs = specialize (Speed.enabled defs) := by
  rw [source,probe_eq]
  rfl

end Vive.C.Preprocessor.Projection
