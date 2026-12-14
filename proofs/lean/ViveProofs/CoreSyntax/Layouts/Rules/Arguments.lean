-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Layouts.Rules.Gather
import ViveProofs.CoreSyntax.Layouts.Inference.Host
import ViveProofs.CoreSyntax.Layouts.Inference.Target
import ViveProofs.CoreSyntax.Body.Label
import ViveProofs.CoreSyntax.Call.Invocation

/-! Inference uses the instruction following the optional label,
    up to its first continuation delimiter. -/
namespace ViveProofs.CoreSyntax.Layouts.Rules
open Vive.Frontend.Layouts
open Vive.Source (Line Module)

private def Textual (words : List String) (args : List String) :=
  ∃ label ws rest, Body.Statement words label ws ∧ ws = args ++ rest ∧
    (∀ w ∈ args, Call.Argument w) ∧ ∀ x xs, rest = x :: xs → ¬Call.Argument x

private def arg (w : String) := w != "else" && w != "->" && w != "?"
private theorem arg_iff : arg w ↔ Call.Argument w := by simp [arg,Call.Argument,and_assoc,and_comm,and_left_comm]

private theorem textual_iff : (Vive.Source.statement words).2.takeWhile arg = args ↔ Textual words args := by
  constructor
  · rintro rfl
    let ws := (Vive.Source.statement words).2
    have c : Cut arg ws (ws.takeWhile arg) (ws.dropWhile arg) := cut_iff.mp (span_eq ..)
    exact ⟨_,_,_,Body.statement_iff.mp rfl,c.source,fun w h => arg_iff.mp (c.items w h),
      fun x xs e ok => Bool.noConfusion ((c.stop x xs e).symm.trans (arg_iff.mpr ok))⟩
  · rintro ⟨mark,ws,rest,form,together,items,stop⟩
    have cut : Cut arg ws args rest := ⟨together,fun x m => arg_iff.mpr (items x m),by
      intro x xs hit
      cases val : arg x
      · rfl
      · exact False.elim (stop x xs hit (arg_iff.mp val))⟩
    rw [Body.statement_iff.mpr form]
    exact (Prod.mk.inj ((span_eq ..).symm.trans cut.read)).1

def Arguments (line : Line) (args : List String) := match line.content with
  | .supplied c => args = c.mode.word :: c.target :: c.inputs
  | _ => Textual line.words args

theorem arguments_iff : arguments line = args ↔ Arguments line args := by
  unfold arguments Arguments
  cases line.content <;> first | exact textual_iff | exact eq_comm

def Row.site (r : Row) : Site := (r.file, Index.stem r.proc.name)
def Row.names (r : Row) := r.proc.frame.formals.map (·.name)

@[simp] theorem Row.place : (r.caller c).site = (r : Row).site := Index.siteOf_eq
@[simp] theorem Row.formals : (r.caller c).formals = (r : Row).names := rfl
@[simp] theorem Row.declared : ((r : Row).caller c).declared = r.names.contains := rfl
@[simp] theorem Row.index : ((r : Row).caller c).index = c := rfl

def Occurs (ms : List Module) (rule : Row → List String → α → Prop) (item : α) :=
  ∃ r args, Has ms r ∧ Arguments r.line args ∧ rule r args item

theorem occurs_iff {ms : List Module} {rule : Row → List String → α → Prop}
    (each : ∀ r args, arguments r.line = args → (item ∈ project (catalog ms) r ↔ rule r args item)) :
    item ∈ facts ms project ↔ Occurs ms rule item := by
  rw [facts_iff]
  constructor
  · rintro ⟨r,mem,data_⟩
    exact ⟨r,_,mem,arguments_iff.mp rfl,(each _ _ rfl).mp data_⟩
  · rintro ⟨r,args,mem,read,data_⟩
    exact ⟨r,mem,(each _ _ (arguments_iff.mpr read)).mpr data_⟩

def ReadElement (r : Row) (args : List String) (edge : Pair) :=
  ∃ dst src i, args = ["get",dst,src,i] ∧ edge = ((r.site,src),(r.site,dst))

theorem reads_iff : Edge (constraints ms).graph.elements x y ↔ Occurs ms ReadElement (x,y) := by
  rw [element_iff]
  apply occurs_iff
  intro r args hit
  simp only [ReadElement,Row.elements,hit,Caller.element?,Row.place]
  split <;> simp_all [and_assoc]

end ViveProofs.CoreSyntax.Layouts.Rules
