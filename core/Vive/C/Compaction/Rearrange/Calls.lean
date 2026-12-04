-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Rearrange.Reverse
import Vive.Core.Reference.Library.Rearrange.RotateCalls

/-! The buffer descriptor passes by address. Both interval endpoints
pass by value. Only the buffer can change in the caller on return. -/
namespace Vive.C.Compaction.Rearrange
open Scalar (Place)
variable {w : Worker} {s : State α} {b : Buffer α} {lookup : Lookup}

def passing (x y : Place) : List Route := [⟨a0,a0,true⟩,⟨x,a1,false⟩,⟨y,a2,false⟩]

def params (s : State α) (x y : Place) := send s (passing x y)
def returned (s : State α) (b : Buffer α) := s.write a0 (.buffer b)

private theorem binds (h : Rotation lookup w e) (s : State α) (x y : Place) :
    routes s (half x y) h.child.params = some (passing x y) := by rw [h.reverses.params]; rfl

private theorem restored (s : State α) (live : ready post b) : receive s post (passing x y) = returned s b := by
  funext p
  unfold ready at live
  simp [receive,passing,returned,State.write,live]

theorem arguments (live : ready s b) (first : holds s x i) (last : holds s y j) : Pair (params s x y) b i j := by
  constructor <;> simp [params,send,passing,holds,ready,a0,a1,a2] at * <;> assumption

private theorem assembled (h : Rotation lookup w e) (hit : w.fetch pc = some (.apply_ h.child.name (half x y) yes no))
    (child : Publishes h.child lookup h.child.entry (params s x y) true m b)
    (tail : Publishes w lookup yes (returned s b) true n result) :
    Publishes w lookup pc s true (n+(m+1)) result := by
  obtain ⟨t,ran,live⟩ := child
  rw [← restored (x := x) (y := y) s live] at tail
  obtain ⟨post,last,out⟩ := tail
  exact ⟨post,Worker.Completes.apply_ hit h.link (binds h s x y) ran last,out⟩

structure Triple (s : State α) (b : Buffer α) (i k j : Nat) : Prop where
  live : ready s b
  first : holds s a1 i
  middle : holds s a2 k
  last : holds s a3 j

theorem Triple.returned (h : Triple s b i k j) (t : Buffer α) : Triple (returned s t) t i k j := by
  obtain ⟨_,x,y,z⟩ := h
  constructor <;> simp [ready,holds,Rearrange.returned,a0,a1,a2,a3] at * <;> assumption

abbrev cost := Core.Reference.Library.Rearrange.Rotate.cost

theorem Rotation.calls (h : Rotation lookup w e) (pre lo hi post : List α)
    (m : b.Models cap (pre++lo++hi++post).toArray) (bound : b.len < UInt64.size)
    (init : Triple s b pre.length (pre.length+lo.length) (pre.length+lo.length+hi.length)) :
    ∃ t, Publishes w lookup "L6" s true (cost lo.length hi.length) t ∧
      t.Models cap (pre++hi++lo++post).toArray ∧ Frame pre.length (pre.length+lo.length+hi.length) b t := by
  have l := arguments init.live init.first init.middle
  obtain ⟨one,lrun,lmodel,lframe⟩ := h.reverses.block (lookup := lookup) pre lo (hi++post) bound (by simpa using m) l
  let u := returned s one
  have next := init.returned one
  have r : Pair (params u a2 a3) one (pre++lo.reverse).length ((pre++lo.reverse).length+hi.length) := by
    simpa using arguments next.live next.middle next.last
  obtain ⟨two,rrun,rmodel,rframe⟩ := h.reverses.block (lookup := lookup) (pre++lo.reverse) hi post
    (by rw [lframe.len]; exact bound) (by simpa using lmodel) r
  let v := returned u two
  have last := next.returned two
  let both := lo.reverse++hi.reverse
  have size : both.length = lo.length+hi.length := by simp [both]
  have p : Pair (params v a1 a3) two pre.length (pre.length+both.length) := by
    simpa [size,Nat.add_assoc] using arguments last.live last.first last.last
  obtain ⟨t,run_,model,frame_⟩ := h.reverses.block (lookup := lookup) pre both post
    (by rw [rframe.len,lframe.len]; exact bound) (by simpa [both] using rmodel) p
  rw [size,← Nat.add_assoc] at frame_
  rw [size] at run_
  have ret : Publishes w lookup "L9" (returned v t) true 1 t := .ret h.form.fetch (State.here _)
  have third := assembled (pc := "L8") h h.form.fetch run_ ret
  have second := assembled (pc := "L7") h h.form.fetch rrun third
  have first := assembled (pc := "L6") h h.form.fetch lrun second
  refine ⟨t,?_,by simpa [both] using model,?_⟩
  · let c := Core.Reference.Library.Rearrange.Reverse.cost
    have total : cost lo.length hi.length = 1+(c (lo.length+hi.length)+5+1)+(c hi.length+5+1)+(c lo.length+5+1) := by
      dsimp only [cost,Core.Reference.Library.Rearrange.Rotate.cost,c]
      omega
    rw [total]
    exact first
  · exact ((lframe.widen (by omega) (by omega)).trans (rframe.widen (by simp) (by simp))).trans frame_

end Vive.C.Compaction.Rearrange
