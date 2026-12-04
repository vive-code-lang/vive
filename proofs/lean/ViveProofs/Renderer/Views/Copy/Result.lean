-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import ViveProofs.Renderer.Views.Copy.Trace

/-! A completed bulk transfer publishes the counters. In the machine
    that charges every residual step the two private slots record
    the last byte. -/
namespace ViveProofs.Renderer.Views.ByteCopy
open Vive C.Views C.Views.Copy
open Program (Passage Saved Resolver)
variable {find : Resolver} {w : Worker} {p : Plan} {s : Slots} {j : Job} {ks : List Saved}
variable (c : Check find w p) (a : Inputs w s j)

def origin (n : Nat) (s : Slots) : Locals := ⟨0,0,s[n+5]!,s[n+6]!⟩

private theorem at_word (h : readWord s i = some x) : s[i]? = some (atom x) := by
  unfold readWord at h
  split at h <;> cases h; assumption

theorem initial (rd : readWord s (n+3) = some 0) (wr : readWord s (n+4) = some 0) :
    cells n s (origin n s) = s := by
  apply Array.ext (by simp)
  intro i _ live
  simp only [cells,Array.getElem_ofFn,Locals.at,origin]
  split
  · subst i; exact (Array.getElem?_eq_some_iff.mp (at_word rd)).2.symm
  split
  · subst i; exact (Array.getElem?_eq_some_iff.mp (at_word wr)).2.symm
  split
  · subst i; exact getElem!_pos s _ live
  split
  · subst i; exact getElem!_pos s _ live
  rfl

theorem scratch : scratch? p w = some c.route.scratch := by
  simp [scratch?,c.path.1,row c 0 (by decide),row c 1 (by decide),row c 2 (by decide),Route.row]

include c a in
theorem counts (t : Locals) (x : UInt64) :
    p.counters x w.vars (board w s t) = some (board w s (t.after x none)) := by
  simp [Plan.counters,board,writeRd c.layout.read a.room,writeWr c.layout.written a.room,Locals.after]

include a in
theorem filled (t : Locals) (x : UInt64) (last : Option UInt8) :
    c.route.scratch.complete w.vars (board w s (t.after x none)) last = some (board w s (t.after x last)) := by
  cases last <;> simp [Scratch.complete,board,writeSample c.layout.sample a.room,writeElement c.layout.element a.room,Locals.after]

include c a in
theorem replay (rd : readWord s (w.params.length+3) = some 0) (wr : readWord s (w.params.length+4) = some 0)
    (live : Holds j heap) (sep : j.disjoint) :
    ∃ out, p.finish j w ⟨loc,s,heap⟩ = some out ∧ Passage find Packed.portable (j.count.toNat*14+1)
      (.go w ⟨p.fallback,s,heap⟩ ks) (.go w out ks) := by
  let base := origin w.params.length s
  have first : board w s (base.after 0 none) = s := initial rd wr
  obtain ⟨result,ok,path⟩ := trace (ks:=ks) c a base (i:=0) ⟨heap,none⟩ live j.count.toNat (by simp)
  change j.copy heap = some result at ok
  have write := counts c a (base.after 0 none) j.count
  rw [first] at write
  change p.counters _ _ _ = some (board w s (base.after j.count none)) at write
  refine ⟨⟨p.exit,board w s (base.after j.count result.last),result.heap⟩,?_,?_⟩
  · simp [Plan.finish,guard,sep,ok,write,scratch c,filled c a]
  · simpa only [Steps,point,first,c.path.1,c.path.2.1] using path

end ViveProofs.Renderer.Views.ByteCopy
