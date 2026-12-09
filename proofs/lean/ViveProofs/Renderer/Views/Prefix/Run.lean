-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Prefix.Publish

namespace ViveProofs.Renderer.Views.Prefix
open Vive C.Views C.Views.Prefix
open Relocate (Covered)
open Lanes (cursor Space)
variable {p : Plan} {a : Shape w p} {s : Slots} {d : Descriptor} {m : Heap} {i hi z : UInt64}

private theorem joined (p : Plan) (w : Worker) (i : UInt64) (m n : Nat) :
    p.elapsed w i (m+n) = p.elapsed w (cursor i m) n + p.elapsed w i m := by
  induction n with
  | zero => simp [Plan.elapsed_zero]
  | succ n ih =>
    rw [Nat.add_succ,Plan.elapsed_next,Plan.elapsed_next,ih]
    have idx := Lanes.cursor_add i m n
    unfold cursor at idx ⊢
    rw [idx]; omega

theorem elapsed (p : Plan) (w : Worker) (i : UInt64) (more : 0 < n) : 0 < p.elapsed w i n := by
  cases n with
  | zero => omega
  | succ n => rw [Plan.elapsed_next]; unfold Plan.cost; repeat' first | omega | split | dsimp only

theorem runTiles (allow : p.eligible i z) (valid : Covered d q m) (room : Space i hi d.len (n*16)) (h : At a s d hi i z) :
    ∃ t out v, p.tiles d m i z n = some (out,cursor i (n*16),v) ∧
      Covered d q out ∧ At a t d hi (cursor i (n*16)) v ∧
      ExceptAt (marks a) t s ∧ Circuit a (p.elapsed w i (n*16)) s t m out := by
  induction n generalizing s i z m with
  | zero => simpa [Plan.tiles,cursor,Plan.elapsed_zero] using
      (show ∃ t out v, (m,i,z) = (out,i,v) ∧ Covered d q out ∧ At a t d hi i v ∧
        ExceptAt (marks a) t s ∧ Circuit a 0 s t m out from ⟨s,m,z,rfl,valid,h,.refl,.done⟩)
  | succ n ih =>
    have le : 16 ≤ (n+1)*16 := by omega
    obtain ⟨u,data,pass,live,now,changes,trail⟩ := tile allow (Lanes.smaller room le) valid h
    have next : Space (i+16) hi d.len (n*16) := by
      have rem := Lanes.tail room le
      rw [show (n+1)*16-16 = n*16 by omega] at rem
      exact rem
    obtain ⟨t,out,v,done,alive,final_,ed,trace⟩ := ih now.2 live next now.1
    rw [show (n+1)*16 = 16+n*16 by omega,Lanes.cursor_add,joined]
    exact ⟨t,out,v,by rw [Plan.tiles,pass]; exact done,alive,final_,ed.trans changes,trail.then_ trace⟩

end ViveProofs.Renderer.Views.Prefix
