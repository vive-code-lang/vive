-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Assembly.Declaration
import ViveProofs.CoreSyntax.Linked.Ordinary

/-! Connect a located private assembly declaration to its exact
    entry in the frontend's raw procedure inventory. -/
namespace ViveProofs.CoreSyntax.Physical.Assembly
open Vive.Core.Syntax (RawProc)
open Vive.Frontend (parseModule locatedLine)
open Vive.Frontend.Inputs (classify worker)
open Header (bind_iff)

def body (path : String) (d : Vive.Source.Declaration) := d.body.map (locatedLine path)

def Authored (path : String) (d : Vive.Source.Declaration) (raw : RawProc) :=
  ∃ args, d.header.words = "private"::"asm"::args ∧ Declaration (locatedLine path d.header) args (body path d).toList raw

private theorem private_worker (d : Vive.Source.Declaration) (head : d.header.words = "private"::"asm"::args) :
    worker path d = .ok raw ↔ Declaration (locatedLine path d.header) args (body path d).toList raw := by
  have located : (locatedLine path d.header).words = "private"::"asm"::args := head
  simp [worker,head,located,body,Linked.problem_iff,declaration_iff]

private theorem private_head (d : Vive.Source.Declaration) (head : d.header.words = "private"::"asm"::args) :
    classify path d = (do return .proc (← worker path d)) := by
  have located : (locatedLine path d.header).words = "private"::"asm"::args := head
  simp [classify,Vive.Source.Declaration.words,head,located]
  intro impossible; cases impossible

theorem classify_iff (d : Vive.Source.Declaration) (head : d.header.words = "private"::"asm"::args) :
    classify path d = .ok (.proc raw) ↔ Declaration (locatedLine path d.header) args (body path d).toList raw := by
  rw [private_head d head]
  simp [bind_iff,pure,Except.pure,private_worker d head]

theorem Authored.classified (a : Authored path d raw) : classify path d = .ok (.proc raw) :=
  let ⟨_,hd,proc⟩ := a
  (classify_iff d hd).mpr proc

theorem inventory (h : parseModule m = .ok file) (member : d ∈ m.declarations.toList)
    (head : d.header.words = "private"::"asm"::args) :
    ∃ raw ∈ file.procs.toList, Authored file.path d raw := by
  obtain ⟨item,hit⟩ := Linked.classified h member
  rw [private_head d head] at hit
  simp [bind_iff,pure,Except.pure] at hit
  obtain ⟨raw,ok,rfl⟩ := hit
  have src : Authored file.path d raw := ⟨args,head,(private_worker d head).mp ok⟩
  exact ⟨_,(Linked.raw_member h).mpr ⟨d,member,src.classified⟩,src⟩

end ViveProofs.CoreSyntax.Physical.Assembly
