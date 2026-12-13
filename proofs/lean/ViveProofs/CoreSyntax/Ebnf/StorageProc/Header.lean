-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Header.Dispatch
import ViveProofs.CoreSyntax.Ebnf.ProcedureLine
import ViveProofs.CoreSyntax.Ebnf.StorageProc.Alignment
import ViveProofs.CoreSyntax.Ebnf.StorageProc.Shapes

/-! A public, private or policy procedure header carries the
    declaration name and both parsed continuation signatures.
    All its terminals retain the physical source words. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageProc
open Vive.Source (Declaration Procedure visibleHeader sourceHeader usesPublicMarker)
open Vive.Core (ProcedureName declaredProc)
open Header (Visible Ordinary)

def Start (ws : List String) (p : Procedure) (n : ProcedureName) :=
  ∃ bare, Visible ws bare ∧ bare.head? = some "proc" ∧ Header.Ordinary bare p ∧ Types.Declaration p.name n

theorem start_iff (d : Declaration) :
    d.words.head? = some "proc" ∧ d.parseProcedure = .ok p ∧ declaredProc p.name = .ok n ↔
      Start d.header.words p n := by
  constructor
  · rintro ⟨op,sig,id⟩
    exact ⟨d.words,Header.declaration_visible _,op,(Header.ordinary_iff (by simp [op])).mp sig,Types.declaredProc_iff.mp id⟩
  · rintro ⟨bare,mark,kind,sig,id⟩
    have same := (Header.ProcedureGrammar.kind (.inl sig)).strip mark
    have op : d.words.head? = some "proc" := same ▸ kind
    exact ⟨op,(Header.ordinary_iff (by simp [op])).mpr (same ▸ sig),Types.declaredProc_iff.mpr id⟩

private theorem lead (h : Header.Head bare name args) (tag : bare.head? = some "proc") : bare = "proc" :: name :: args := by
  rcases h with rfl | rfl | rfl <;> simp_all

private theorem line (s : Link g) (p : ProcedureLine) (name : Generic p.name) (f : p.args.Forms sig) :
    Represented g first (("proc" :: p.name :: (Header.modifiers p.cold p.deadlockFree ++ p.args.words)) ++ ["\n"]) := by
  have typed := (s.methods.header_form p).mpr ⟨name,_,f⟩
  have prefixed : Grouped g first (["proc"]::[p.name]::MethodRules.before p) :=
    .seq (Grammar.Derives.literal (beq_self_eq_true ["proc"])) typed
  have present := Represented.ofGroups prefixed
  have flatten (xs : List String) : (xs.map (fun w => [w])).flatten = xs := (atoms_spec xs).2
  simpa [MethodRules.before,Segments.flatten,flatten] using present

theorem Link.head (s : Link g) (h : Start (visibleHeader ws) p n) : Represented g head_ (ws ++ ["\n"]) := by
  obtain ⟨bare,mark,kind,⟨free,args,id,f⟩,name⟩ := h
  have full := lead id kind
  obtain ⟨c,_,sig,rfl⟩ := Segments.frame_iff.mp f
  have parsed : Represented g first (bare ++ ["\n"]) := by
    rw [full]
    exact line s ⟨false,p.name,p.cold,free,c⟩ (.inr ⟨_,name⟩) sig
  refine Represented.ref (s.forms "storage-proc-header" header (by simp [shapes])) ?_
  have valid : (visibleHeader ws).take 2 ≠ ["private","private"] := by
    rcases mark with e | e | e <;> simp [e,full]
  rw [←Header.source_header ws valid]
  have yes : usesPublicMarker bare := by simp [usesPublicMarker,full]
  rcases mark with mark | mark | mark <;> rw [mark]
  · have public_ : sourceHeader bare = "pub" :: bare := by simp [sourceHeader,yes,kind]
    rw [public_]
    exact (Represented.ofWords ((Written.lit "pub").seq Written.absent).present).seq parsed
  · have hidden : sourceHeader ("private" :: bare) = bare := by simp [sourceHeader,yes]
    rw [hidden]
    exact (Represented.ofWords Written.absent).seq parsed
  · have policy : sourceHeader ("policy" :: bare) = "pub" :: "policy" :: bare := by
      simp [sourceHeader,usesPublicMarker,full]
    rw [policy]
    exact (Represented.ofWords ((Written.lit "pub").seq (Written.lit "policy").present).present).seq parsed

end ViveProofs.CoreSyntax.Ebnf.StorageProc
