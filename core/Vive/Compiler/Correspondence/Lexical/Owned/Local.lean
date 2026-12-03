-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Meaning

/-! Effect of a primitive between two source requests. The supported
plain operations change frame slots. A release updates the memory at
its recorded position. Clearing a temporary word has no such effect. -/
namespace Vive.Compiler.Correspondence.Lexical.Owned
open Core Reference

def plain : Op → Bool
  | .host (.textEq ..) => false
  | .clear .. | .scalar .. | .set .. | .bin .. | .divmod .. | .cmp .. | .call ..
  | .caseOf .. | .inject .. | .unpack .. | .pack .. | .borrow .. | .move ..
  | .select .. | .len .. | .openWindow .. | .host .. => true
  | _ => false

private theorem noEvents (allow : plain op) : Marked.effects q op s out = [] := by
  cases op <;> first | rfl | contradiction | (rename_i h; cases h <;> first | rfl | contradiction)

private theorem noWrite (allow : plain op) (ran : runOp policy s m op = .ok out) : out.mem = m := by
  cases op <;> try contradiction
  case host => exact (host_frame ran).1
  case' openWindow w => cases w
  all_goals simp only [runOp] at ran
  all_goals repeat' first
    | solve | cases ran <;> rfl
    | obtain ⟨_,_,ran⟩ := Result.bind_ok ran
    | split at ran

def wordAt (q : CheckedProc) (i : Nat) := q.decl.slots[i]!.ty == .word

def Words (q : CheckedProc) (s : Slots) := ∀ i v, wordAt q i → liveAt s i = .ok v → ∃ w, v = .word w

def allowed (q : CheckedProc) : Op → Bool
  | .drop i => (Marked.releaseAt q (.drop i)).isSome || wordAt q i
  | .host (.textEq ..) => true
  | op => plain op

def prepared (q : CheckedProc) :=
  q.decl.nativeLeaf.isNone && q.decl.locals.all (·.byteSource.isNone) &&
  q.code.all fun
    | .step op .. => allowed q op
    | _ => true

theorem Effects.operation (allow : allowed q op) (words : Words q s) (ran : runOp policy s m op = .ok out)
    (after_ : Effects p reply out.mem h rest n k) :
    Effects p reply m h (Marked.effects q op s out ++ rest) n k := by
  unfold allowed at allow
  split at allow
  · rename_i i
    cases mark : Marked.releaseAt q (.drop i) with
    | some j =>
      obtain ⟨v,one,_,_,mem⟩ := Marked.release_effect mark ran
      rw [mem] at after_
      simpa [Marked.effects,one,Marked.interactions,Marked.items] using Effects.release after_
    | none =>
      have word : wordAt q i := by simpa [mark] using allow
      obtain ⟨v,read,done⟩ := Result.bind_ok ran
      obtain ⟨w,rfl⟩ := words _ _ word read
      cases done
      simpa [Marked.effects,Marked.releases,Marked.interactions,Marked.items,mark,Reference.release] using after_
  · obtain ⟨eq,_,same⟩ := Marked.comparedText ran
    rw [same] at after_
    exact .text eq after_
  · simpa [noEvents allow,noWrite allow ran] using after_

end Vive.Compiler.Correspondence.Lexical.Owned

