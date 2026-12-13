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
def groups (p : ProcedureLine) (kind : String) :=
  (Vive.Source.sourceHeader (p.start kind)).map (fun w => [w]) ++ p.args.groups

def frame (p : ProcedureLine) (f : Procedure) :=
  p.name = f.name ∧ p.cold = f.cold ∧ p.args.Forms f.frame

theorem flatten (p : ProcedureLine) :
    (p.groups "method").flatten = Vive.Source.sourceHeader (p.words "method") ++ ["\n"] := by
  have flat (xs : List String) : (xs.map (fun x => [x])).flatten = xs := by
    induction xs <;> simp_all
  simp only [groups,words,List.flatten_append,flat,Segments.flatten]
  cases h : p.hidden <;>
    simp [start,visibility,h,Vive.Source.sourceHeader,Vive.Source.usesPublicMarker]

def Prefix (kind : String) (ws : List String) := ∃ hidden tail, ws = visibility hidden ++ kind :: tail
def Ordinary (kind : String) := kind = "proc" ∨ kind = "method"

private theorem strip {hidden : Bool} {d : Vive.Source.Declaration} (role : Ordinary k)
    (eq : d.header.words = visibility hidden ++ k :: tail) : d.words = k :: tail := by
  rcases role with rfl | rfl <;> cases hidden <;> simp [Vive.Source.Declaration.words,eq,visibility]

private theorem first (role : Ordinary k) : Header.Head (k::ws) n tail ↔ ws = n :: tail := by
  rcases role with rfl | rfl <;> simp [Header.Head]

theorem line_iff (d : Vive.Source.Declaration) (role : Ordinary k) :
    Prefix k d.header.words ∧ d.parseProcedure = .ok p ↔
      ∃ line : ProcedureLine, line.words k = d.header.words ∧ line.args.canonical ∧ line.frame p := by
  have normal : k ≠ "foreign" := by rcases role with rfl | rfl <;> decide
  constructor
  · rintro ⟨⟨hidden,tail,head⟩,read⟩
    have h := strip role head
    obtain ⟨safe,body,initial,fr⟩ := (Header.ordinary_iff (d := d) (by simp [h,normal])).mp read
    rw [h,first role] at initial
    obtain ⟨args,canon,form,rfl⟩ := Segments.frame_iff.mp fr
    refine ⟨⟨hidden,p.name,p.cold,safe,args⟩,?_,canon,rfl,rfl,form⟩
    simp [words,start,head,initial]
  · rintro ⟨line,eq,canon,name,cold,form⟩
    have shape : d.header.words = visibility line.hidden ++ k :: p.name ::
        (Header.modifiers p.cold line.deadlockFree ++ line.args.words) := by
      simp [←eq,words,start,name,cold]
    have h := strip role shape
    refine ⟨⟨_,_,shape⟩,(Header.ordinary_iff (d := d) (by simp [h,normal])).mpr ?_⟩
    exact ⟨line.deadlockFree,_,by rw [h,first role],Segments.frame canon form⟩

end ProcedureLine

namespace MethodRules

def before (p : ProcedureLine) :=
  (Header.modifiers p.cold p.deadlockFree).map (fun w => [w]) ++ p.args.groups

private theorem modifiers (link : MethodRules g) (p : ProcedureLine) :
    Grouped g (.seq (.optional (.literal "cold")) (.seq (.optional (.literal "deadlock_free"))
      (ref "storage-signature"))) (before p) ↔ Grouped g (ref "storage-signature") p.args.groups := by
  rcases p with ⟨_,_,cold,free,s⟩
  cases cold <;> cases free <;> cases kind : s.grouped <;> simp [before,Header.modifiers,Segments.groups,kind,
    Grouped.modifier,Grouped.reference link.signature_,signature,Grouped.choice,Grouped.reassoc,Grouped.word]

theorem header_form (link : MethodRules g) (p : ProcedureLine) :
    Grouped g (ref "storage-header") ([p.name] :: before p) ↔ Generic p.name ∧ ∃ f, p.args.Forms f := by
  rw [Grouped.reference link.header,head,Grouped.next,Grouped.name,link.modifiers,link.form]
  simp

theorem method_form (link : MethodRules g) (p : ProcedureLine) :
    Grouped g (ref "storage-method") (p.groups "method") ↔ Generic p.name ∧ ∃ f, p.args.Forms f := by
  rw [Grouped.reference link.methods,method,← link.header_form]
  simp only [ProcedureLine.groups,ProcedureLine.start,ProcedureLine.visibility,before]
  cases p.hidden <;> simp [Grouped.modifier,Grouped.word,Vive.Source.sourceHeader,Vive.Source.usesPublicMarker]

end MethodRules
end ViveProofs.CoreSyntax.Ebnf
