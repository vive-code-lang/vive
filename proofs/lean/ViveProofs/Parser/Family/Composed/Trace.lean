-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Composed.Directive
import ViveProofs.Parser.Family.Assembly.Stage
import ViveProofs.Parser.Family.Composed.Block
import ViveProofs.Parser.Family.Projection.Rows
import ViveProofs.Parser.Family.Output.Refusal
import ViveProofs.Parser.Family.Composed.Binding

/-! A composed template alternates between copying its body for
    each tuple and visiting the rows within one copy. Nested tables
    finish before evaluation resumes at the first following sibling.
    Lexical group boundaries appear at the site of the invocation. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (Codes StaticBlock FamilyBody DeclarationFamilies ExpandedRow)
open Vive.Surface.Frame.FamilyOutput (Buffer Writer directive once enter dedent)
open Vive.Surface.Frame.FamilyOutput (InstanceScope catalogEnd)
namespace Composed

def line (body : FamilyBody) (i : Nat) := body.first+i+1

/-- A module may instantiate a family. A family renders its own rows and
    rejects module directives at each newly exposed margin. -/
structure Rules where
  writer : Writer
  accepts : FamilyBody → Prop
  piece : FamilyBody → InstanceScope → Nat → List ExpandedRow → Prop
  check : ∀ {body}, writer.check body = .ok () ↔ accepts body
  emit : ∀ {body env i s t}, writer.put (directive body writer.mask i) body env i s = .ok t ↔
    ∃ rows, piece body env i rows ∧ Output.Flow s rows t

def Action (w : Writer) (body : FamilyBody) (env : InstanceScope) (i : Nat)
    (prev : Option Bool) (d : Option (Nat × Vive.Surface.Frame.FamilyDirective.Action)) :=
  if grouped body w.mask i then d = some (i+1, .rows once none)
  else (Directive.Starts (margin body w.mask i) "static" ∧
      Projection.Choice (env.codes w.codes) w.path body.rows i env.values prev d) ∨
    (¬Directive.Starts (margin body w.mask i) "static" ∧ d = none)

theorem action_iff {w : Writer} (live : i < body.rows.size) :
    w.action (directive body w.mask i) body env i prev = .ok d ↔ Action w body env i prev d := by
  unfold Writer.action Action grouped
  split
  · simp [eq_comm]
  · rw [←start_iff]
    split
    next act =>
      simp only [act,true_and,not_true_eq_false,false_and,or_false,located]
      exact Projection.choice_iff live
    next ordinary => simp [ordinary,eq_comm]

theorem Action.chosen (h : Action w body env i prev (some op)) :
    op = (i+1,.rows once none) ∨ Projection.Choice (env.codes w.codes) w.path body.rows i env.values prev (some op) := by
  unfold Action at h
  split at h
  · exact .inl (Option.some.inj h)
  · rcases h with ⟨_,chosen⟩ | ⟨_,impossible⟩
    · exact .inr chosen
    · cases impossible

theorem Action.progress (h : Action w body env i prev (some (first,op))) (live : i < body.rows.size) :
    i < first := by
  rcases h.chosen with eq | step
  · cases eq; exact Nat.lt_succ_self _
  cases step with
  | loop _ capture _ => exact (capture.range live).1
  | staged => exact (FamilyBody.group_bounds live).1

def Opening (r : Rules) (body : FamilyBody) (env : InstanceScope) (i : Nat) (rows : List ExpandedRow) :=
  if grouped body r.writer.mask i then r.piece body env i rows else rows = []

def closing (group : Bool) (number : Nat) := if group then [dedent number] else []

def sibling (body : FamilyBody) (i : Nat) (previous : Option Bool) :=
  previous.filter fun _ => !Vive.Surface.Frame.FamilyBody.content body.rows[i]!

inductive Task where
  | copies (b : StaticBlock) (env : InstanceScope) (values : List (Array String × Nat))
  | group (body : FamilyBody) (env : InstanceScope)
  | rows (body : FamilyBody) (env : InstanceScope) (pos : Nat) (previous : Option Bool)

def all (b : StaticBlock) (env : InstanceScope) := Task.copies b env b.family.rows.toList.zipIdx

def afterBlock (body : FamilyBody) (sub : StaticBlock) := sub.body.stop-body.first

inductive Trace (r : Rules) : Task → List ExpandedRow → Prop
  | empty : Trace r (.copies b env []) []
  | copy (item : Trace r (.group b.body (extend b env v)) xs)
      (rest : Trace r (.copies b env vs) ys) :
      Trace r (.copies b env (v::vs)) (xs++ys)
  | unmarked (no : r.writer.groupSite? body = none)
      (item : Trace r (.rows body env 0 none) xs) : Trace r (.group body env) xs
  | marked (yes : r.writer.groupSite? body = some n)
      (item : Trace r (.rows body env 0 none) xs) :
      Trace r (.group body env) (([enter n] ++ xs) ++ [dedent n])
  | end_ (outside : i ≥ body.rows.size) : Trace r (.rows body env i prev) []
  | assembly (inside : i < body.rows.size) (plain : Action r.writer body env i prev none)
      (site : Vive.Surface.Frame.FamilyAssembly.leafEnd? body.rows i (directive body r.writer.mask i) = some stop)
      (written : Staged.Output (r.writer.assembly body env i stop) "" xs)
      (rest : Trace r (.rows body env stop none) ys) :
      Trace r (.rows body env i prev) (xs++ys)
  | project (inside : i < body.rows.size) (plain : Action r.writer body env i prev none)
      (single : Vive.Surface.Frame.FamilyAssembly.leafEnd? body.rows i (directive body r.writer.mask i) = none)
      (yes : projected body r.writer.mask i)
      (made : r.writer.project body env i (catalogEnd body i) = .ok xs)
      (rest : Trace r (.rows body env (catalogEnd body i) none) ys) :
      Trace r (.rows body env i prev) (xs.toList ++ ys)
  | emit (inside : i < body.rows.size) (plain : Action r.writer body env i prev none)
      (single : Vive.Surface.Frame.FamilyAssembly.leafEnd? body.rows i (directive body r.writer.mask i) = none)
      (ordinary : ¬projected body r.writer.mask i) (written : r.piece body env i xs)
      (rest : Trace r (.rows body env (afterRow body r.writer.mask i) (sibling body i prev)) ys) :
      Trace r (.rows body env i prev) (xs++ys)
  | local_ (inside : i < body.rows.size) (read : Action r.writer body env i prev (some (stop,.binding name value)))
      (rest : Trace r (.rows body (env.insert name value) stop none) xs) :
      Trace r (.rows body env i prev) xs
  | nest (inside : i < body.rows.size) (yes : Action r.writer body env i prev (some (first,.rows f test)))
      (block : Child body first f sub)
      (allowed : r.accepts sub.body)
      (opening : Opening r body env i before)
      (inner : Trace r (all sub env) xs)
      (rest : Trace r (.rows body env (afterBlock body sub) test) ys) :
      Trace r (.rows body env i prev)
        ((before ++ (xs ++ closing (grouped body r.writer.mask i) (r.writer.site.getD (line body i)))) ++ ys)

/-- The remaining rows decrease on entry to a nested block.
    At equal size, starting or finishing a copy decreases the tuple count. -/
def Task.measure : Task → Nat × Nat
  | .copies b _ vs => (b.body.rows.size,vs.length+1)
  | .group body .. => (body.rows.size,1)
  | .rows body _ i _ => (body.rows.size-i,0)

theorem Child.smaller (h : Child body first f sub) (start : i < first) :
    sub.body.rows.size < body.rows.size-i ∧ body.rows.size-afterBlock body sub < body.rows.size-i := by
  have := h.bounds; unfold afterBlock; omega

end Composed

end ViveProofs.Parser.Family
