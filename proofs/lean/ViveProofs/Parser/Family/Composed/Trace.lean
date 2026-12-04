-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Composed.Emission
import ViveProofs.Parser.Family.Composed.Binding

/-! A composed template alternates between copying its body for
    each tuple and visiting the rows within one copy. Nested tables
    finish before evaluation resumes at the first following sibling.
    Each nested block restores its caller's arithmetic mode. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (StaticBlock FamilyBody DeclarationFamilies ExpandedRow)
open Vive.Surface.Frame.FamilyOutput (Buffer)
open Vive.Surface.Frame.Substitution renaming Bindings → ScopeMap
namespace Composed
open Vive.Source (WordArithmetic)
open Output (current marks)

inductive Task where
  | copies (b : StaticBlock) (env : ScopeMap) (values : List (Array String))
  | rows (body : FamilyBody) (env : ScopeMap) (pos : Nat)

def all (b : StaticBlock) (env : ScopeMap) := Task.copies b env b.family.rows.toList

def afterBlock (body : FamilyBody) (sub : StaticBlock) := sub.body.stop-body.first

inductive Trace (path : String) (fs : DeclarationFamilies) (mask : Nat → Bool) :
    Task → WordArithmetic → List ExpandedRow → Prop
  | empty : Trace path fs mask (.copies b env []) prior []
  | copy (item : Trace path fs mask (.rows b.body (extend b env v) 0) prior xs)
      (final : current prior xs mid) (rest : Trace path fs mask (.copies b env vs) mid ys) :
      Trace path fs mask (.copies b env (v::vs)) prior (xs++ys)
  | end_ (outside : i ≥ body.rows.size) : Trace path fs mask (.rows body env i) prior []
  | emit (inside : i < body.rows.size) (plain : ¬Select body mask i) (written : Piece path fs mask body env i prior xs)
      (final : current prior xs mid) (rest : Trace path fs mask (.rows body env (i+1)) mid ys) :
      Trace path fs mask (.rows body env i) prior (xs++ys)
  | nest (inside : i < body.rows.size) (yes : Select body mask i) (block : Child path body i sub)
      (inner : Trace path fs mask (all sub env) prior xs) (final : current prior xs mid)
      (rest : Trace path fs mask (.rows body env (afterBlock body sub)) prior ys) :
      Trace path fs mask (.rows body env i) prior ((xs ++ marks (line body i) mid prior) ++ ys)

def Plan (path : String) (fs : DeclarationFamilies) (mask : Nat → Bool)
    (b : StaticBlock) (prior : WordArithmetic) (rows : List ExpandedRow) := Trace path fs mask (all b {}) prior rows

/-- The remaining rows decrease on entry to a nested block.
    At equal size, starting or finishing a copy decreases the tuple count. -/
def Task.measure : Task → Nat × Nat
  | .copies b _ vs => (b.body.rows.size,vs.length+1)
  | .rows body _ i => (body.rows.size-i,0)

theorem Child.smaller (h : Child path body i sub) (inside : i < body.rows.size) :
    sub.body.rows.size < body.rows.size-i ∧ body.rows.size-afterBlock body sub < body.rows.size-i := by
  have := h.bounds inside; unfold afterBlock; omega

end Composed

end ViveProofs.Parser.Family
