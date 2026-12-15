-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Arrays.Effects

namespace Vive.Core.Native.ObjectC.Arrays
open Reference
open Machine (Scope Cells Match Packed Segment)
open Locals (Bound Frozen)
open C.Objects.Arrays (Elements)
open C.Objects.Machine (Loan)
variable {p : Loan} {t : ObjectShape} {ctx : Scope} {s : Slots} {c : Cells} {cells next : Subarray Value} {e : Elements}
open Locals (free)
open C.Objects.Arrays (Action)
variable (st : Match ctx base m s c) (pins_ : Frozen passed need ctx c outer pins) (access : (ctx.kind e.source.slot).points → need e.source.slot) (shape : Matches reg ctx e t)
variable (write : free pins (some dst))

include st pins_ access shape write in
theorem whole (dst_ : ctx.kind dst = .slice t) (count : e.count = some k) (size : 0 < k)
    (ran : runOp policy s m (.object (.reborrow dst e.source.slot)) = .ok out) :
    Follows passed need ctx base m c outer pins (.object (.reborrow dst e.source.slot)) (.whole dst e y) out y n := by
  obtain ⟨v,live,done⟩ := Result.bind_ok ran
  cases done
  obtain ⟨p,cells,source,read,root,view⟩ := resolve st pins_ access shape live
  have full : v.whole = .slice cells.array cells.start cells.stop := by
    cases source <;> simp [Value.whole,Value.referent,Array.toSubarray]
  have positive : 0 < p.length := by
    simp [Elements.fetch,count,Option.bind_eq_some] at read
    obtain ⟨_,_,rfl⟩ := read
    exact size
  have form : Machine.Holds ctx.alignments base m (ctx.kind dst) v.whole (.loan p) := by
    rw [dst_,full]
    exact .slice view (Nat.ne_of_gt positive)
  have put := assigned st pins_ (by simp [dst_,Machine.Kind.points]) write (root positive) form
  exact ⟨_,rfl,by simp [Action.eval,read,C.Objects.Locals.write,st.size,Machine.Scope.named dst_],put⟩

include st pins_ access shape write in
theorem opening {count : Arg} (dst_ : ctx.kind dst = .slice t) (fst : ctx.words.arg i = some x) (snd : ctx.words.arg count = some a)
    (ran : runOp policy s m (.openSlice dst e.source.slot i count) = .ok out) :
    Follows passed need ctx base m c outer pins (.openSlice dst e.source.slot i count) (.window dst e x a y n) out y n := by
  obtain ⟨_,live,_⟩ := Result.bind_ok ran
  obtain ⟨p,cells,source,read,root,view⟩ := resolve st pins_ access shape live
  obtain ⟨first,len,had,got⟩ := openReads source live ran
  have i_ := Machine.Eval.word (base := base) (st.arg had fst)
  have n_ := Machine.Eval.word (base := base) (st.arg got snd)
  have issued := C.Objects.Arrays.issued_exact (i := first) (n := len) (width := e.width) view.bound.1 (by rw [shape.extent]; exact view.bound.2)
  rw [openSlice source live had got] at ran
  cases hit : Span.project cells first.toNat len.toNat
  case none =>
    have missed : first.toNat > p.length ∨ len.toNat > p.length-first.toNat := by
      simp only [Span.project] at hit
      have := view.length
      split at hit <;> first | contradiction | omega
    rw [hit] at ran
    cases ran
    exact ⟨c,rfl,by simp [Action.eval,read,i_,n_,issued,C.Objects.Arrays.slice,missed,window],st,pins_,Locals.silent rfl,.same⟩
  case some selected =>
    have fits : ¬(first.toNat > p.length ∨ len.toNat > p.length-first.toNat) := by
      have := (projects hit).1
      have := view.length
      omega
    have fresh := restrict view hit
    rw [hit] at ran
    cases ran
    have length := projects hit
    by_cases empty : len.toNat = 0
    · have zero : Machine.Holds ctx.alignments base m (ctx.kind dst) (.slice selected.array selected.start selected.stop) .emptySlice := by
        rw [dst_]; exact .empty (length.2.1.trans empty)
      have code : C.Objects.Arrays.slice p first.toNat len.toNat e.width = some .emptySlice := by
        unfold C.Objects.Arrays.slice
        rw [if_neg fits,if_pos empty]
      refine ⟨_,rfl,?_,st.updated (Machine.Scope.named dst_) zero,noLoan pins_ write trivial⟩
      simp [Action.eval,read,i_,n_,issued,code,window,C.Objects.Locals.write,st.size,Machine.Scope.named dst_]
    have old := root (by omega)
    have form : Machine.Holds ctx.alignments base m (ctx.kind dst) (.slice selected.array selected.start selected.stop)
        (.loan (C.Objects.Arrays.narrow p first.toNat len.toNat t.layout.size)) := by rw [dst_]; exact .slice fresh empty
    have put := assigned st pins_ (by simp [dst_,Machine.Kind.points]) write (src := e.source.slot) (p := C.Objects.Arrays.narrow p first.toNat len.toNat t.layout.size) old form
    rw [shape.extent] at issued
    exact ⟨_,rfl,by simp [Action.eval,read,i_,n_,issued,C.Objects.Arrays.slice,fits,empty,window,shape.extent,
      C.Objects.Locals.write,st.size,Machine.Scope.named dst_],put⟩

include st pins_ access shape write in
theorem selecting (dst_ : ctx.kind dst = .reference t) (arg : ctx.words.arg idx = some x)
    (ran : runOp policy s m (.borrowCell dst e.source.slot idx) = .ok out) :
    Follows passed need ctx base m c outer pins (.borrowCell dst e.source.slot idx) (.item dst e x y (some n)) out y n := by
  obtain ⟨j,got,tail⟩ := Result.bind_ok ran
  obtain ⟨_,live,_⟩ := Result.bind_ok tail
  obtain ⟨p,cells,source,read,root,view⟩ := resolve st pins_ access shape live
  have pos := Machine.Eval.word (base := base) (st.arg got arg)
  rw [select source live got] at ran
  by_cases hit : j.toNat < p.length
  · obtain ⟨v,idx_,item⟩ := selectItem (root (by omega)) view hit
    rw [idx_] at ran
    cases ran
    have form : Machine.Holds ctx.alignments base m (ctx.kind dst) (.reference v)
        (.loan (C.Objects.Arrays.item p j.toNat t.layout.size)) := by rw [dst_]; exact .loan item.extent item.fields
    have put := assigned st pins_ (by simp [dst_,Machine.Kind.points]) write item.origin form
    exact ⟨_,rfl,by simp [Action.eval,read,pos,hit,occurrence,shape.extent,C.Objects.Locals.write,st.size,Machine.Scope.named dst_],put⟩
  · rw [getElem?_neg cells j.toNat (by rwa [←view.length])] at ran
    cases ran
    exact ⟨c,rfl,by simp [Action.eval,read,pos,hit,occurrence],st,pins_,Locals.silent rfl,.same⟩

end Vive.Core.Native.ObjectC.Arrays
