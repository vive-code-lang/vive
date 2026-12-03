-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Meaning

/-! Effect of a primitive between two source requests. The supported
plain operations change frame slots. A release updates the memory at
its recorded position. Dropping a temporary word or byte-view descriptor preserves memory. -/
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

private theorem noRelease (allow : plain op) : Marked.releaseAt q op = none := by
  cases op <;> first | rfl | contradiction

private theorem noWrite (allow : plain op) (ran : runOp policy s m op = .ok out) : out.mem = m := by
  cases op <;> try contradiction
  case host => exact (host_frame ran).1
  case' openWindow w => cases w
  all_goals simp only [runOp] at ran
  all_goals repeat' first
    | solve | cases ran <;> rfl
    | obtain ⟨_,_,ran⟩ := Result.bind_ok ran
    | split at ran

def borrowedOrWord (q : CheckedProc) (i : Nat) :=
  let ty := q.decl.slots[i]!.ty
  decide (ty = .word ∨ ty = .bytes ∨ ty = .mutbytes)

def Inert (q : CheckedProc) (s : Slots) :=
  ∀ i v, borrowedOrWord q i → liveAt s i = .ok v → ∀ m, Reference.release v m = m

def allowed (q : CheckedProc) : Op → Bool
  | .drop i => (Marked.releaseAt q (.drop i)).isSome || borrowedOrWord q i
  | .host (.textEq ..) => true
  | op => plain op

def prepared (q : CheckedProc) :=
  q.decl.nativeLeaf.isNone && q.decl.locals.all (·.byteSource.isNone) &&
  q.code.all fun
    | .step op .. => allowed q op
    | _ => true

/-- Primitive completion and its contribution to the invocation trace. -/
inductive Change (q : CheckedProc) (s : Slots) (m : Memory) (out : Effect) : Op → Prop where
  | silent (absent : Marked.releaseAt q op = none) (events : Marked.effects q op s out = []) (same : out.mem = m) :
      Change q s m out op
  | release (site : Marked.releaseAt q op = some i) (live : liveAt s i = .ok v)
      (events : Marked.effects q op s out = [Marked.Exchange.release (some v)]) (mem : out.mem = Reference.release v m) :
      Change q s m out op
  | text (eq : Marked.equalText m s[x]! s[y]! = some out.ok) (same : out.mem = m) :
      Change q s m out (.host (.textEq x y))

theorem changed (allow : allowed q op) (inert : Inert q s) (ran : runOp policy s m op = .ok out) : Change q s m out op := by
  unfold allowed at allow
  split at allow
  · rename_i i
    cases mark : Marked.releaseAt q (.drop i) with
    | some j =>
      obtain ⟨v,one,live,_,mem⟩ := Marked.release_effect mark ran
      exact .release mark live (by simp [Marked.effects,one,Marked.interactions,Marked.items]) mem
    | none =>
      have harmless : borrowedOrWord q i := by simpa [mark] using allow
      obtain ⟨v,read,done⟩ := Result.bind_ok ran
      have no := inert _ _ harmless read m
      cases done
      exact .silent mark (by simp [Marked.effects,Marked.releases,Marked.interactions,Marked.items,mark])
        no
  · obtain ⟨eq,_,same⟩ := Marked.comparedText ran
    exact .text eq same
  · exact .silent (noRelease allow) (noEvents allow) (noWrite allow ran)

theorem Effects.operation (allow : allowed q op) (inert : Inert q s) (ran : runOp policy s m op = .ok out)
    (after_ : Effects p reply out.mem h rest n k) :
    Effects p reply m h (Marked.effects q op s out ++ rest) n k := by
  cases changed allow inert ran with
  | silent _ no same => simpa [no,same] using after_
  | release _ _ hit mem =>
    rw [mem] at after_
    rw [hit]
    exact .release after_
  | text eq same =>
    rw [same] at after_
    exact .text eq after_

end Vive.Compiler.Correspondence.Lexical.Owned

