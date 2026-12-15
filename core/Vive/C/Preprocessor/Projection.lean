-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Preprocessor.Reader
import Vive.C.TranslationUnit
import Vive.Source.Rows

/-! Partially evaluate balanced worker directives. Conditions determined
    solely by the speed setting select one arm. The other conditions,
    including target attributes and byte order, retain their original
    opening lines and both arms. A selected worker contains no macro
    definitions or includes that could change the incoming environment. -/
namespace Vive.C.Preprocessor.Projection

def active (cfg : Settings) (defs : Defines) : Tree → Option (List String)
  | .empty => some []
  | .plain rows _ => some rows
  | .append a b => do return (← active cfg defs a) ++ (← active cfg defs b)
  | .when key a => do if ← key.test_.evaluate cfg defs then active cfg defs a else return []
  | .choice key a b => do if ← key.test_.evaluate cfg defs then active cfg defs a else active cfg defs b
  | .alternative key alt a b => do
    if ← key.test_.evaluate cfg defs then active cfg defs a
    else if ← alt.test_.evaluate cfg defs then active cfg defs b else return []

def reduce (pick : Control → Option Bool) : Tree → Tree
  | .empty => .empty
  | .plain xs h => .plain xs h
  | .append a b => .append (reduce pick a) (reduce pick b)
  | .when key a => match pick key.test_ with
    | some true => reduce pick a
    | some false => .empty
    | none => .when key (reduce pick a)
  | .choice key a b => match pick key.test_ with
    | some true => reduce pick a
    | some false => reduce pick b
    | none => .choice key (reduce pick a) (reduce pick b)
  | .alternative key alt a b => .alternative key alt (reduce pick a) (reduce pick b)

/-- The selected and original trees produce exactly the same lines
    when all remaining conditions are evaluated on the real target. -/
theorem preserved (t : Tree) (pick : Control → Option Bool)
    (sound : ∀ k take, pick k = some take → k.evaluate cfg defs = some take) :
    active cfg defs (reduce pick t) = active cfg defs t := by
  induction t with
  | empty | plain => rfl
  | alternative _ _ _ _ ih ih' => simp only [reduce,active,ih,ih']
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

def relevantWith (pick : Control → Option Bool) (text : String) :=
  text.contains '#' && Source.Rows.any text (fun row => ((scan row).bind pick).isSome)

def relevant := relevantWith (Control.pick false)

def applyIf (need : String → Bool) (pick : Control → Option Bool) (s : String) : Option String :=
  if need s then
    (read (Source.Rows.fields s).toList).map fun t => String.intercalate "\n" (reduce pick t.val).lines
  else some s

theorem parsed (hit : applyIf need pick text = some output) : output = text ∨
    ∃ t : Tree, t.lines = (Source.Rows.fields text).toList ∧ String.intercalate "\n" (reduce pick t).lines = output := by
  unfold applyIf at hit
  split at hit
  · obtain ⟨tree,_,eq⟩ := Option.map_eq_some'.mp hit
    exact .inr ⟨tree.val,tree.property,eq⟩
  · exact .inl (Option.some.inj hit.symm)

def applyWith := applyIf relevant

def select (fast : Bool) := applyWith (Control.pick fast)

theorem body (hit : select fast text = some output) : output = text ∨
    ∃ t : Tree, t.lines = (Source.Rows.fields text).toList ∧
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

def compile (selectText : String → Option String) (u : TranslationUnit) : Option TranslationUnit := do
  return {u with definitions := ← u.definitions.mapM selectText}

def source (cfg : Settings) (defs : Defines) := compile (applyWith (probe cfg defs))
def specialize (fast : Bool) := compile (select fast)
def sensitive (u : TranslationUnit) := u.definitions.any relevant

theorem selected (cfg : Settings) (defs : Defines) : source cfg defs = specialize (Speed.enabled defs) := by
  rw [source,probe_eq]
  rfl

end Vive.C.Preprocessor.Projection
