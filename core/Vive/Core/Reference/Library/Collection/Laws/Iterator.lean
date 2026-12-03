-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Iterator
import Vive.Core.Reference.Library.Collection.Laws.Sequence

/-! An iterator step observes the nth item of the remaining window
    from either end. Every success advances beyond the loan, and
    an excessive skip exhausts the interval at its former stop. -/
namespace Vive.Core.Reference.Library.Collection

namespace Iterator
open Laws
open Adapter (Diagram)

structure Window where
  first : Nat
  stop : Nat
def current (r : Input) : Window := ⟨index r low,index r high⟩
def distance (r : Input) (nth : Bool) := if nth then (r.scalar "skip").toNat else 0
def Window.valid (w : Window) (size : Nat) := w.first ≤ w.stop ∧ w.stop ≤ size
def Window.remaining (w : Window) := w.stop-w.first
def Window.pick (w : Window) (back : Bool) (n : Nat) := if back then w.stop-n-1 else w.first+n
def Window.done (w : Window) : Window := ⟨w.stop,w.stop⟩
def Window.trim (w : Window) (back : Bool) (i : Nat) := if back then {w with stop:=i} else {w with first:=i+1}
def Window.move (w : Window) (back : Bool) (n : Nat) :=
  if n<w.remaining then w.trim back (w.pick back n) else w.done
def Window.get (w : Window) (s : Source) (r : Input) (back : Bool) (n : Nat) :=
  if n<w.remaining then s.get r (w.pick back n) else none

theorem Window.within (w : Window) (lt : n < w.remaining) :
    w.first ≤ w.pick back n ∧ w.pick back n < w.stop := by
  unfold remaining at lt; unfold pick; split <;> omega
theorem Window.moves (w : Window) (h : w.valid total) (back n) :
    (w.move back n).valid total ∧ (w.move back n).remaining=w.remaining-(n+1) := by
  unfold valid at h
  cases back <;> unfold move <;> split <;> simp [valid,trim,done,remaining,pick] at * <;> omega
theorem Window.loaded (w : Window) (h : dense s) (v : w.valid (s.len r)) :
    (w.get s r back n).isSome = decide (n<w.remaining) := by
  unfold get
  split
  · rename_i lt
    rw [Laws.isSome r h,decide_eq_true lt,decide_eq_true (Nat.lt_of_lt_of_le (w.within lt).2 v.2)]
  · simp_all

def encode (k : Kind) (w : Window) :=
  let t := Value.record [.word w.first.toUInt64,.word w.stop.toUInt64]
  if k.wrapped then Value.record [t] else t
def fields (r : Input) (k : Kind) (nth : Bool) (w : Window) (result : Option Value) :=
  let parts := [some (value r k.receiver),some (encode k w)]
  (parts ++ (if nth then [some (Value.word (r.scalar "skip"))] else []) ++ [result]).toArray
def expected (k : Kind) (back nth : Bool) (r : Input) : Adapter.Call :=
  let w := current r
  let n := distance r nth
  let got := w.get k.source r back n
  ⟨fields r k nth w none,r.mem,r.policy,0,got.isSome,fields r k nth (w.move back n) (got.map Value.reference),r.mem⟩

@[simp] theorem tuple_value (r : Input) (ps) : value r (tuple ps)=Value.record (ps.map (value r)) :=
  Adapter.Payload.value_tuple ..
theorem token_eq (r : Input) : value r (token k a b)=encode k ⟨index r a,index r b⟩ := by
  unfold token encode
  cases k.wrapped <;> simp [index]
theorem slot_eq (r : Input) (h : value r t=encode k w) :
    interpret r (frame_ k nth t res) = fields r k nth w (res.map (value r)) := by
  cases nth <;> simp [frame_,fields,fill,interpret,h]
theorem updated (r : Input) (lt : index r i<index r high) :
    value r (update k back i) = encode k ((current r).trim back (index r i)) := by
  have h : index r i + index r 1 < 2^64 := by
    have hi : index r high < 2^64 := (evaluate r high).toNat_lt
    rw [atOne]; omega
  cases back <;> simp [update,Window.trim,current,token_eq,Laws.add r h]

variable {k : Kind} {r : Input} {back nth : Bool}
abbrev valid (k : Kind) (r : Input) := (current r).valid (k.source.len r)
private theorem plans (d : dense k.source) (h : valid k r)
    (test : Question.test r q = decide (distance r nth < (current r).remaining))
    (target : distance r nth < (current r).remaining → index r i=(current r).pick back (distance r nth))
    (done : ¬distance r nth < (current r).remaining → value r e=encode k (current r).done) :
    (plan k back nth q i e).spec r = expected k back nth r := by
  have pre : value r (pos k) = encode k (current r) := token_eq r
  unfold Contract.spec Contract.answer plan expected Window.move Window.get
  by_cases lt : distance r nth < (current r).remaining
  · have hit : index r i < index r high := by rw [target lt]; exact ((current r).within lt).2
    obtain ⟨v,eq⟩ := Sequence.present d (Nat.lt_of_lt_of_le hit h.2)
    simp [Diagram.eval,test,lt,advance,←target lt,eq,success,slot_eq r pre,slot_eq r (updated r hit)]
  · simp [Diagram.eval,test,lt,refuse,slot_eq r pre,slot_eq r (done lt)]

private theorem dist : index r (if nth then arg "skip" else 0)=distance r nth := by cases nth <;> rfl
theorem skip_exact (d : dense k.source) (h : valid k r) :
    (skip k back nth).spec r = expected k back nth r := by
  have order : index r low ≤ index r high := h.1
  unfold skip
  apply plans d h
  · rw [Laws.lt,dist,left,Laws.sub r order]; rfl
  · intro lt
    let n : Scalar := if nth then arg "skip" else 0
    rw [←dist] at lt ⊢
    change index r n < index r high - index r low at lt
    have sub : index r (high-n)=index r high-index r n := Laws.sub r (by omega)
    have after : index r 1 ≤ index r (high-n) := by rw [sub,atOne]; omega
    have fit : index r low + index r n < 2^64 := by
      have hi : index r high < 2^64 := (evaluate r high).toNat_lt
      omega
    cases back
    · exact Laws.add r fit
    · exact (Laws.sub r after).trans (by rw [sub,atOne]; rfl)
  · intro _; exact token_eq r

theorem step_exact (d : dense k.source) (h : valid k r) :
    (step k back).spec r = expected k back false r := by
  have order : index r low ≤ index r high := h.1
  unfold step
  apply plans d h
  · simp [distance,current,Window.remaining]; omega
  · intro lt
    change 0 < index r high - index r low at lt
    cases back
    · rfl
    · exact Laws.sub r (by rw [atOne]; omega)
  · intro empty
    change ¬ 0 < index r high - index r low at empty
    rw [pos,token_eq,show index r low=index r high by omega]; rfl
def all (k : Kind) (r : Input) : Window := ⟨0,k.source.len r⟩
theorem create_exact (h : bounded k.source r) : (create k).spec r =
    observed r [k.receiver] 1 (some [encode k (all k r)]) := by
  unfold create
  rw [read]
  simp [yes,Diagram.eval,token_eq,all,atLength _ _ h]
theorem size_exact (h : valid k r) : (size k).spec r =
    observed r (args k) 1 (some [Value.word (current r).remaining.toUInt64]) := by
  have le : index r low ≤ index r high := h.1
  have word : evaluate r left = (current r).remaining.toUInt64 := by
    have eq := congrArg Nat.toUInt64 (Laws.sub r le)
    simpa [index,left,current,Window.remaining] using eq
  unfold size Sequence.count
  rw [read]; simp [yes,Diagram.eval,word]
theorem clone_exact : (clone k).spec r = observed r (args k) 1 (some [encode k (current r)]) := by
  unfold clone; rw [read]; simp [yes,Diagram.eval,pos,current,token_eq]
theorem rest_exact (d : dense k.source) (h : valid k r) :
    (rest k).spec r = observed r (args k) 1 (some [descriptor k.source r (current r).first (current r).stop]) := by
  have le : index r low ≤ index r high := h.1
  have lt : index r high ≤ k.source.len r := h.2
  unfold rest; rw [read]
  simp [Sequence.openAt,Diagram.eval,Laws.length r d,left,Laws.sub _ le,Nat.add_sub_of_le le,lt,current,yes]
end Iterator

end Vive.Core.Reference.Library.Collection
