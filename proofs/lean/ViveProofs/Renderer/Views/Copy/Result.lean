-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import ViveProofs.Renderer.Views.Copy.Suffix
import ViveProofs.Renderer.Views.Copy.Trace

/-! A completed bulk transfer publishes the counters. The live formal
    cells coincide with those from the residual path. -/
namespace ViveProofs.Renderer.Views.ByteCopy
open Vive C.Views C.Views.Copy
open Program (Passage Saved Resolver PrefixEq leave)
variable {find : Resolver} {w : Worker} {p : Plan} {s : Slots} {j : Job} {ks : List Saved}
variable (c : Check find w p) (a : Inputs w s j)

def origin (n : Nat) (s : Slots) : Locals := ⟨0,0,s[n+5]!,s[n+6]!,s[n+8]?.join⟩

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
  split
  · subst i; simp [live]
  rfl

theorem scratch : scratch? p w = some c.route.scratch := by
  simp [scratch?,c.path.1,row c 0 (by decide),row c 1 (by decide),row c 2 (by decide),Route.row]

include c a in
theorem counts (t : Locals) (x : UInt64) :
    p.counters x w.vars (board w s t) = some (board w s (t.after x none)) := by
  simp [Plan.counters,board,writeRd c.layout.read a.room,writeWr c.layout.written a.room,Locals.after]

include c a in
theorem replay (rd : readWord s (w.params.length+3) = some 0) (wr : readWord s (w.params.length+4) = some 0)
    (live : Holds j heap) (sep : j.disjoint) :
    ∃ out values, p.finish j w ⟨loc,s,heap⟩ = some out ∧
      Passage find Packed.portable (j.count.toNat*14+3) (.go w ⟨p.fallback,s,heap⟩ ks) (leave true values out.heap ks) ∧
      PrefixEq w.params.length values out.slots := by
  let base := origin w.params.length s
  have first : board w s (base.after 0 none) = s := initial rd wr
  obtain ⟨result,ok,path⟩ := trace (ks:=ks) c a base (i:=0) ⟨heap,none⟩ live j.count.toNat (by simp)
  change j.copy heap = some result at ok
  have write := counts c a (base.after 0 none) j.count
  rw [first] at write
  let physical := base.after j.count none
  let logical := base.after j.count result.last
  change p.counters _ _ _ = some (board w s physical) at write
  have perform : p.perform j w ⟨loc,s,heap⟩ = some ⟨p.exit,board w s physical,result.heap⟩ := by simp [Plan.perform,guard,sep,ok,write]
  have loop : Passage find Packed.portable (j.count.toNat*14+1) (.go w ⟨p.fallback,s,heap⟩ ks)
      (.go w ⟨p.exit,board w s logical,result.heap⟩ ks) := by simpa only [Steps,point,first,c.path.1,c.path.2.1] using path
  refine ⟨ending c s physical result.heap,publish w s logical,?_,?_,same_outputs (by simp [logical,physical])⟩
  · simp only [Plan.finish,perform,Option.bind_eq_bind,Option.some_bind,result_step c a,ret_step]
    rfl
  · have pass := loop.then_ (suffix c a logical)
    rw [show 2+(j.count.toNat*14+1) = j.count.toNat*14+3 by omega] at pass
    exact pass

end ViveProofs.Renderer.Views.ByteCopy
