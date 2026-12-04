-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Arrays.Effects

namespace Vive.Core.Native.ObjectC.Arrays
open Reference
open Machine (Scope Cells Match Packed)
open Locals (Frozen free)
open C.Objects.Arrays (Elements Action windowValue window_incoming)
variable {t : ObjectShape} {ctx : Scope} {s : Slots} {c : Cells} {e : Elements}

/-- A successful slice window preserves the input allocation and every selected
    element. A zero count publishes the C runtime's null, empty slice. -/
theorem incomingWindow {count : Arg} (st : Match ctx base m s c) (pins_ : Frozen ctx c outer pins)
    (src : ctx.kind e.source.slot = .external origin t) (kind : e.count = none)
    (width : e.width = t.layout.size) (write : free pins (some dst))
    (dst_ : ctx.kind dst = .section t) (fst : ctx.words.arg i = some x) (snd : ctx.words.arg count = some a)
    (ran : runOp policy s m (.openSlice dst e.source.slot i count) = .ok out) :
    Follows ctx base m c outer pins (.openSlice dst e.source.slot i count) (.window dst e x a y n) out y n := by
  obtain ⟨_,live,_⟩ := Result.bind_ok ran
  obtain ⟨_,cell,img⟩ := st.live (Machine.Scope.named src) live
  rw [src] at img
  cases img with
  | @external d _ _ cells storage _ _ count_ fields =>
    obtain ⟨first,len,had,got⟩ := openReads (.slice cells) live ran
    have i_ := Machine.Eval.word (base := base) (st.arg had fst)
    have n_ := Machine.Eval.word (base := base) (st.arg got snd)
    rw [openSlice (.slice cells) live had got] at ran
    cases hit : Span.project cells first.toNat len.toNat
    case none =>
      have missed : first > d.length ∨ len > d.length-first := by
        by_cases inside : first ≤ d.length
        · right
          simp only [Span.project] at hit
          rw [GT.gt, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ inside]
          have := UInt64.le_iff_toNat_le.mp inside
          split at hit <;> first | contradiction | omega
        · left
          simp only [GT.gt,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le] at *
          omega
      rw [hit] at ran
      cases ran
      refine ⟨c,rfl,?_,st,pins_,.same⟩
      rw [window_incoming kind cell i_ n_]
      simp [window,C.Objects.View.opening,missed]
    case some selected =>
      rw [hit] at ran
      cases ran
      obtain ⟨fit,length,pick⟩ := projects hit
      have inside : first ≤ d.length := UInt64.le_iff_toNat_le.mpr (by omega)
      have fits : ¬(first > d.length ∨ len > d.length-first) := by
        simp only [GT.gt,UInt64.lt_iff_toNat_lt,UInt64.toNat_sub_of_le _ _ inside]
        omega
      let child : C.Objects.View := ⟨d.region,if len == 0 then d.start else d.position first e.width,len⟩
      have sig_ : Frozen ctx (c.set! dst (some (windowValue child))) outer (e.source.slot::pins) := by
        unfold windowValue; split <;>
          exact pins_.update (.set trivial) write (fun _ h => .tail _ h) (Locals.silent rfl)
      have form : Machine.Holds ctx.alignments base m (ctx.kind dst)
          (.slice selected.array selected.start selected.stop) (windowValue child) := by
        rw [dst_]
        by_cases empty : len = 0
        · simp only [windowValue,child,empty,if_true]
          exact .sectionEmpty (by simpa [empty] using length)
        have ne : len.toNat ≠ 0 := fun h => empty (UInt64.toNat_inj.mp h)
        have lt : first < d.length := UInt64.lt_iff_toNat_lt.mpr (by omega)
        have at_ : child.start.toNat = d.start.toNat+first.toNat*t.layout.size := by
          simpa [child,empty,width,ObjectCodec.address,logical] using storage.resident.position lt
        have extent := Nat.mul_le_mul_right t.layout.size fit
        rw [Nat.add_mul,←count_] at extent
        have here : Machine.Live ctx.alignments base m child t.layout.size true := by
          apply storage.derived (next := child) rfl
          refine ⟨storage.resident.valid.1,?_,storage.resident.valid.2.2⟩
          · have room : d.start.toNat + d.length.toNat*t.layout.size ≤ m.regions[d.region]!.size :=
              storage.resident.valid.2.1
            change child.start.toNat + len.toNat*t.layout.size ≤ m.regions[d.region]!.size
            omega
        rw [windowValue,if_neg (show child.length ≠ 0 from empty)]
        refine .section here length.symm ?_
        intro k small
        obtain ⟨val,read,packed⟩ := fields (first.toNat+k) (by omega)
        refine ⟨val,(pick k (by omega)).trans read,?_⟩
        simpa [ObjectCodec.address,logical,show child.region = d.region from rfl,at_,Nat.add_mul,Nat.add_assoc] using packed
      refine ⟨_,rfl,?_,st.updated (Machine.Scope.named dst_) form,sig_,.first⟩
      rw [window_incoming kind cell i_ n_]
      simp [window,C.Objects.View.opening,fits,child,C.Objects.Locals.write,st.size,Machine.Scope.named dst_]

end Vive.Core.Native.ObjectC.Arrays
