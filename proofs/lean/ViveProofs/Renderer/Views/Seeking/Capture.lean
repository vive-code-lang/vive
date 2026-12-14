-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Lanes.Storing
import ViveProofs.Renderer.Views.Seeking.Library
import ViveProofs.Renderer.Views.Seeking.State

/-! A positive search has the same final writes as a single
    accepted byte followed by the entire remaining search.
    The stopping byte remains available for the scalar test
    or a direct mismatch exit. -/
namespace ViveProofs.Renderer.Views.Seeking
open Vive C.Views C.Views.Seeking
variable {w : Worker} {p : Plan} {s t : Slots} {i end_ len key : UInt64} {a : Descriptor} {heap : Heap}

variable {k : Shape w p} (h : At k s a i end_ key)
include h

private theorem empty (live : Lanes.Readable a heap) (done_ : p.query.scan key a heap i (space i end_ a) = some 0) :
    p.capture w.vars s heap = some (0,s) := by
  simp [Plan.capture,h.toAt.descriptor,integer h.toAt.index,integer h.toAt.stopAt,integer h.argument,find_eq live,done_]

private theorem more (live : Lanes.Readable a heap) (done_ : p.query.scan key a heap i (space i end_ a) = some (n+1))
    (read : a.load? heap (i+n.toUInt64) = some x) :
    p.capture w.vars s heap = some (n+1,written k s x (i+(n+1).toUInt64)) := by
  simp only [Plan.capture,h.toAt.descriptor,integer h.toAt.index,integer h.toAt.stopAt,integer h.argument,find_eq live,done_,bind,Option.bind,read,advanced,h.toAt.commit]
  rfl

omit h in
private theorem address (idx : UInt64) (n : Nat) : idx + (n+1).toUInt64 = idx+1+n.toUInt64 := by
  exact (congrArg (fun x => Lanes.cursor idx x) (Nat.add_comm n 1)).trans (Lanes.cursor_add idx 1 n)

theorem captured (live : Lanes.Readable a heap) :
    (p.capture w.vars s heap = some (0,s) ∧ p.query.scan key a heap i (space i end_ a) = some 0) ∨
    ∃ n out x, i < end_ ∧ i < a.len ∧ a.load? heap i = some x ∧ p.query.permit key x = some true ∧
      p.capture w.vars s heap = some (n+1,out) ∧
      p.capture w.vars (written k s x (i+1)) heap = some (n,out) := by
  have room := guarded (i:=i) (end_:=end_) (a:=a)
  obtain ⟨amount,run_,ok⟩ := complete (key:=key) k.defined live room
  cases amount with
  | zero => exact .inl ⟨empty h live run_,run_⟩
  | succ n =>
    right
    have fit := room (by omega)
    obtain ⟨before_,inside_⟩ := Lanes.bound fit (by omega)
    obtain ⟨x,read,accept,tail_⟩ := peel run_
    have next := h.wrote x (i+1)
    cases n with
    | zero =>
      have first := more h live run_ (x:=x) (by simpa using read)
      exact ⟨0,_,x,before_,inside_,read,accept,first,empty next live tail_⟩
    | succ n =>
      obtain ⟨y,find⟩ := last live ok
      have first := more h live run_ find
      refine ⟨n+1,_,x,before_,inside_,read,accept,first,?_⟩
      have second := more next live tail_ (x:=y) (by rw [←address]; exact find)
      unfold written at second
      rw [h.toAt.replaced,←address] at second
      exact second

omit h in
theorem different (exit_ : p.query.exit? = some l) (room : i < end_ ∧ i < a.len)
    (zero : p.query.scan key a heap i (space i end_ a) = some 0) (read : a.load? heap i = some x) :
    x.toUInt64 ≠ key := by
  cases q : p.query <;> simp [q,Query.exit?] at exit_
  have hi := UInt64.lt_iff_toNat_lt.mp room.1
  have lo := UInt64.lt_iff_toNat_lt.mp room.2
  cases count : space i end_ a with
  | zero => unfold space at count; omega
  | succ n =>
    rw [count,Query.scan,read] at zero
    intro same
    simp [q,Query.permit,same,Option.bind_eq_some] at zero

end ViveProofs.Renderer.Views.Seeking
