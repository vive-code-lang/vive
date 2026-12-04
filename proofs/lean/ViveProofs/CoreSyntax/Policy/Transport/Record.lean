-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Transport.Resolution

/-! An instruction and the plan for the same position form a
    single record. New calls start beyond the existing records. -/
namespace ViveProofs.CoreSyntax.Policy.Transport
open Vive.Core Check Elaboration

abbrev Table := Std.TreeMap Nat (Op × Continuation)
abbrev Stream := Array Line × Table
def stream (b : Builder) : Stream := (b.lines,b.calls)

structure Recorded (s : Stream) (pc : Nat) (src : Line) (op : Op) (edge : Continuation) : Prop where
  row : ∃ line, s.1[pc]? = some line ∧ metadata line = metadata src
  plan : s.2[pc]? = some (op,edge)

structure Extends (a b : Stream) : Prop where
  size : a.1.size ≤ b.1.size
  record_ : ∀ {i ln op e}, Recorded a i ln op e → Recorded b i ln op e

theorem Extends.refl (a) : Extends a a := ⟨Nat.le_refl _,fun h => h⟩
theorem Extends.trans (h : Extends a b) (k : Extends b c) : Extends a c :=
  ⟨Nat.le_trans h.size k.size,fun x => k.record_ (h.record_ x)⟩

theorem Recorded.bound (h : Recorded s i ln op edge) : i < s.1.size := by
  obtain ⟨_,hit,_⟩ := h.row
  exact (Array.getElem?_eq_some_iff.mp hit).1

def Stream.append (s : Stream) (rows : Array Line) : Stream := (s.1 ++ rows,s.2)
def Stream.push (s : Stream) (line : Line) : Stream := (s.1.push line,s.2)
def Stream.add (s : Stream) (line : Line) (op : Op) (e : Continuation) : Stream :=
  (s.1.push line,s.2.insert s.1.size (op,e))

theorem Stream.appending (s : Stream) (rows) : Extends s (s.append rows) := by
  refine ⟨by simp [append],fun h => ⟨?_,h.plan⟩⟩
  unfold append
  rw [Array.getElem?_append_left h.bound]
  exact h.row

theorem Stream.pushing (s : Stream) (ln) : Extends s (s.push ln) := by
  simp only [push,Array.push_eq_append]
  exact s.appending #[ln]

theorem Stream.adding (s : Stream) (ln op e) : Extends s (s.add ln op e) := by
  have grow := s.pushing ln
  refine ⟨grow.size,fun h => ⟨(grow.record_ h).row,?_⟩⟩
  simp [add,Std.TreeMap.getElem?_insert,Nat.ne_of_gt h.bound,h.plan]

theorem Stream.fresh (s : Stream) (ln op e) : Recorded (s.add ln op e) s.1.size ln op e := by
  exact ⟨⟨ln,by simp [add],rfl⟩,by simp [add]⟩

def Issued (a b : Stream) (ln : Line) (op : Op) :=
  Extends a b ∧ ∃ i e, a.1.size ≤ i ∧ Recorded b i ln op e

theorem Issued.appended (h : Issued a b ln op) (tail_ : Extends b c) : Issued a c ln op := by
  obtain ⟨first,i,e,le,rec_⟩ := h
  exact ⟨first.trans tail_,i,e,le,tail_.record_ rec_⟩

theorem added (s : Stream) (before) (line : Line) (content : Vive.Source.Instruction) (op edge) :
    Issued s ((s.append before).add {line with content} op edge) line op := by
  let ln := {line with content}
  let b := s.append before
  have start := s.appending before
  have head := b.adding ln op edge
  have at_ := b.fresh ln op edge
  exact ⟨start.trans head,_,_,start.size,at_.row,at_.plan⟩

end ViveProofs.CoreSyntax.Policy.Transport
