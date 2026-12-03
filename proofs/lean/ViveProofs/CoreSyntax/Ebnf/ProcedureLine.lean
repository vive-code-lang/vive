-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Segments
import ViveProofs.CoreSyntax.Header.Physical

/-! Each block of the typed header denotes a whole name, a
    modifier, a clause or the physical newline. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Vive.Source (Procedure)
open Grammar.Rule (ref)

structure ProcedureLine where
  hidden : Bool
  name : String
  cold : Bool
  deadlockFree : Bool
  args : Segments

namespace ProcedureLine

def visibility (hidden : Bool) := if hidden then ["private"] else []

def start (p : ProcedureLine) (kind : String) :=
  visibility p.hidden ++ [kind,p.name] ++ Header.modifiers p.cold p.deadlockFree

def words (p : ProcedureLine) (kind : String) := p.start kind ++ p.args.words
def groups (p : ProcedureLine) (kind : String) := (p.start kind).map (fun w => [w]) ++ p.args.groups

def frame (p : ProcedureLine) (f : Procedure) :=
  p.name = f.name ∧ p.cold = f.cold ∧ p.args.Forms f.frame

theorem flatten (p : ProcedureLine) : (p.groups kind).flatten = p.words kind ++ ["\n"] := by
  unfold groups words
  generalize p.start kind = xs
  induction xs with
  | nil => simpa using p.args.flatten
  | cons x xs ih => simp [ih]

end ProcedureLine

namespace MethodRules

def before (p : ProcedureLine) :=
  (Header.modifiers p.cold p.deadlockFree).map (fun w => [w]) ++ p.args.groups

private theorem modifiers (link : MethodRules g) (p : ProcedureLine) :
    Grouped g (.seq (.optional (.literal "cold")) (.seq (.optional (.literal "deadlock_free"))
      (ref "storage-signature"))) (before p) ↔ Grouped g (ref "storage-signature") p.args.groups := by
  rcases p with ⟨_,_,cold,free,s⟩
  cases cold <;> cases free <;> simp [before,Header.modifiers,Segments.groups,
    Grouped.modifier,Grouped.reference link.signature_,signature,Grouped.word]

theorem header_form (link : MethodRules g) (p : ProcedureLine) :
    Grouped g (ref "storage-header") ([p.name] :: before p) ↔ Generic p.name ∧ ∃ f, p.args.Forms f := by
  rw [Grouped.reference link.header,head,Grouped.next,Grouped.name,link.modifiers,link.form]
  simp

theorem method_form (link : MethodRules g) (p : ProcedureLine) :
    Grouped g (ref "storage-method") (p.groups "method") ↔ Generic p.name ∧ ∃ f, p.args.Forms f := by
  rw [Grouped.reference link.methods,method,← link.header_form]
  simp only [ProcedureLine.groups,ProcedureLine.start,ProcedureLine.visibility,before]
  cases p.hidden <;> simp [Grouped.modifier,Grouped.word]

end MethodRules
end ViveProofs.CoreSyntax.Ebnf
