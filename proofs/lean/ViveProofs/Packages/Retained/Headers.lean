-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Memo

/-! The additional safety views preserve lookup and the exact
    declaration of every original worker. The package producer
    retains the source arity in both its header and its body. -/
namespace ViveProofs.Packages.Retained
open Vive.Core Vive.Compiler.Package
open Inputs (Distinct)

def Keeps (p g : Checked) := ∀ n x, p.findProc? n = some x → ∃ y, g.findProc? n = some y ∧ y.decl = x.decl

private theorem extends_ (old : Distinct p)
    (ran : AdmissionInstances.prepare p insts sources = .ok (g,seen,tokens)) : Keeps p g := by
  have new := augmented old ran
  intro n x m
  unfold AdmissionInstances.prepare at ran
  dsimp only at ran
  split at ran
  · cases ran
    exact ⟨_,m,rfl⟩
  simp only [pure_bind] at ran
  obtain ⟨more,_,done⟩ := Result.bind_ok ran
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Except.ok.inj done)
  let y := AdmissionInstances.bindCalls (AdmissionInstances.dispatchFor p (AdmissionInstances.nameInstances p insts)) [] x
  exact ⟨y,new.find.mpr ⟨List.mem_append_left _ (List.mem_map.mpr ⟨_,(old.find.mp m).1,rfl⟩),(old.find.mp m).2⟩,rfl⟩

theorem keeps (old : Distinct p) (ran : publicationGraph p = .ok s) : Keeps p s := by
  unfold publicationGraph at ran
  dsimp only at ran
  split at ran
  · cases ran; exact fun _ _ r => ⟨_,r,rfl⟩
  obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  obtain ⟨⟨_,_,_⟩,use_,done⟩ := Result.bind_ok ran
  cases done
  exact extends_ old use_

def Frame (local_ stated : Proc) :=
  local_.args.length = stated.args.length ∧ local_.nativeLeaf = stated.nativeLeaf

private theorem callable (e : Admission.contract a = Admission.declaredContract rs b) : Frame a b := by
  have match_ := congrArg (fun q : Proc => (q.args.length,q.nativeLeaf)) e
  unfold Admission.declaredContract at match_
  split at match_ <;> simpa [Frame,Admission.contract,Admission.uses] using match_

def Captured (g : Checked) (m : Member) :=
  (∃ q, g.findProc? m.signature.name = some q ∧ Frame q.decl m.signature) ∧
    ∀ b, m.body = some b → Frame b.decl m.signature

private theorem signature (q : Proc) : Frame q (Publication.mark flag (Publication.header q)) := by
  cases flag <;> simp [Frame,Publication.mark,Publication.header,Admission.header]

private theorem stored {q : CheckedProc} : Frame (Body.pack (Publication.markBody flag q)).decl q.decl := by
  cases flag <;> simp [Frame,Body.pack,Publication.markBody,Publication.mark]

theorem Frame.then_ (x : Frame a b) (y : Frame b c) : Frame a c := ⟨x.1.trans y.1,x.2.trans y.2⟩

theorem captured (init : Distinct snap.checked) (selected : publicationGraph snap.checked = .ok g)
    (h : Memo.Corresponds snap g rs m row) (pub : Publication.FromRow snap g units hidden row m) : Captured g m := by
  obtain ⟨q,read,c⟩ := h.checked
  obtain ⟨y,source,e⟩ := keeps init selected _ _ read
  have old : Frame row.member.signature m.signature := by rw [pub.signature]; exact signature _
  refine ⟨⟨_,source,by rw [e]; exact (callable c).then_ old⟩,?_⟩
  intro b m'
  rw [pub.body] at m'
  cases Option.some.inj m'
  exact stored.then_ ((callable h.localBody).then_ old)

end ViveProofs.Packages.Retained
