-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Composed.Directive
import ViveProofs.Parser.Family.Composed.Block
import ViveProofs.Parser.Family.Output.Source
import ViveProofs.Parser.Family.Composed.Binding

/-! A composed template alternates between copying its body for
    each tuple and visiting the rows within one copy. Nested tables
    finish before evaluation resumes at the first following sibling.
    Each nested block restores its caller's arithmetic mode. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (Codes StaticBlock FamilyBody DeclarationFamilies ExpandedRow)
open Vive.Surface.Frame.FamilyOutput (Buffer Writer directive)
open Vive.Surface.Frame.Substitution renaming Bindings → ScopeMap
namespace Composed
open Vive.Source (ArithmeticMode)
open Output (current marks)

def line (body : FamilyBody) (i : Nat) := body.first+i+1

/-- A module may instantiate a family. A family renders its own rows and
    rejects module directives at each newly exposed margin. -/
structure Rules where
  writer : Writer
  accepts : FamilyBody → Prop
  piece : FamilyBody → ScopeMap → Nat → ArithmeticMode → List ExpandedRow → Prop
  check : ∀ {body}, writer.check body = .ok () ↔ accepts body
  emit : ∀ {body env i s t}, writer.put (directive body writer.mask i) body env i s = .ok t ↔
    ∃ rows, piece body env i s.arithmetic rows ∧ Output.Flow s rows t

inductive Task where
  | copies (b : StaticBlock) (env : ScopeMap) (values : List (Array String))
  | rows (body : FamilyBody) (env : ScopeMap) (pos : Nat)

def all (b : StaticBlock) (env : ScopeMap) := Task.copies b env b.family.rows.toList

def afterBlock (body : FamilyBody) (sub : StaticBlock) := sub.body.stop-body.first

inductive Trace (r : Rules) : Task → ArithmeticMode → List ExpandedRow → Prop
  | empty : Trace r (.copies b env []) prior []
  | copy (item : Trace r (.rows b.body (extend b env v) 0) prior xs)
      (final : current prior xs mid) (rest : Trace r (.copies b env vs) mid ys) :
      Trace r (.copies b env (v::vs)) prior (xs++ys)
  | end_ (outside : i ≥ body.rows.size) : Trace r (.rows body env i) prior []
  | emit (inside : i < body.rows.size) (plain : ¬Select body r.writer.mask i) (written : r.piece body env i prior xs)
      (final : current prior xs mid) (rest : Trace r (.rows body env (i+1)) mid ys) :
      Trace r (.rows body env i) prior (xs++ys)
  | nest (inside : i < body.rows.size) (yes : Select body r.writer.mask i) (block : Child r.writer.codes r.writer.path body env i sub)
      (allowed : r.accepts sub.body)
      (inner : Trace r (all sub env) prior xs) (final : current prior xs mid)
      (rest : Trace r (.rows body env (afterBlock body sub)) prior ys) :
      Trace r (.rows body env i) prior ((xs ++ marks (r.writer.site.getD (line body i)) mid prior) ++ ys)

/-- The remaining rows decrease on entry to a nested block.
    At equal size, starting or finishing a copy decreases the tuple count. -/
def Task.measure : Task → Nat × Nat
  | .copies b _ vs => (b.body.rows.size,vs.length+1)
  | .rows body _ i => (body.rows.size-i,0)

theorem Child.smaller (h : Child codes path body env i sub) (inside : i < body.rows.size) :
    sub.body.rows.size < body.rows.size-i ∧ body.rows.size-afterBlock body sub < body.rows.size-i := by
  have := h.bounds inside; unfold afterBlock; omega

end Composed

end ViveProofs.Parser.Family
