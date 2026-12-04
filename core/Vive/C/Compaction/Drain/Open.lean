-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Drain.Reader
import Vive.C.Compaction.Rearrange.Rotate

/-! Opening a drain rotates the selected interval behind its suffix in
the same allocation, then sets both cursor positions to the size of the
kept prefix. The checked position always fits after successful rotation. -/
namespace Vive.C.Compaction.Drain
open Rearrange (a0 a1 a2 a3 s4 ready holds write load Triple Pair Widths Publishes returned)
open Core.Reference.Library.Rearrange (rotated)
variable {s : State α} {b t : Buffer α} {w : Worker} {lookup : Lookup}

private def args : List Route := [⟨a0,a0,true⟩,⟨a1,a1,false⟩,⟨a2,a2,false⟩,⟨s6,a3,false⟩]
private def measured (s : State α) (b : Buffer α) := write s s6 b.len

private theorem bind (h : Begins lookup w types e) (s : State α) :
    routes s splitArgs h.rot.worker.params = some args := by rw [h.child.form.params]; rfl

private theorem restore (s : State α) (out : ready post b) : receive s post args = returned s b := by
  funext p
  unfold ready at out
  simp [receive,args,returned,State.write,out]

private theorem sent (input : Pair s b i j) : Triple (send (measured s b) args) b i j b.len := by
  obtain ⟨_,_,_⟩ := input
  constructor <;> simp [args,send,measured,write,ready,holds,a0,a1,a2,a3,s6] at * <;> assumption

private theorem source (input : Pair s b i j) : Pair (returned (measured s b) t) t i j := by
  obtain ⟨_,_,_⟩ := input
  constructor <;> simp [measured,write,returned,ready,holds,a0,a1,a2,s6] at * <;> assumption

private theorem called (h : Begins lookup w types e) (start : ready s b)
    (helper : Publishes h.rot.worker lookup h.rot.worker.entry (send (measured s b) args) ok cost t)
    (rest : w.Completes lookup (if ok then "L2" else "L8") (returned (measured s b) t) ⟨ok,post,n,[]⟩) :
    w.Completes lookup w.entry s ⟨ok,post,n+(cost+1)+1,[]⟩ := by
  obtain ⟨u,run_,out⟩ := helper
  rw [← restore (measured s b) out] at rest
  have point : w.fetch "L1" = some (.apply_ h.rot.worker.name splitArgs "L2" "L8") := h.form.fetch
  have invoke := Worker.Completes.apply_ point h.rot.found (bind h (measured s b)) run_ rest
  rw [h.form.entry]
  exact invoke.test h.form.fetch (Rearrange.size start)

theorem Begins.refuses (h : Begins lookup w types e) (input : Pair s b i j) (fit : Widths b.len i j b.len)
    (bad : ¬(i ≤ j ∧ j ≤ b.len)) :
    ∃ post, w.Completes lookup w.entry s ⟨false,post,Rearrange.refusal i j b.len + 3,[]⟩ ∧
      post a0 = some (.buffer b) ∧ post output = s output := by
  have run_ := h.child.refuses (sent input) fit (fun g => bad ⟨g.1,g.2.1⟩)
  let post := returned (measured s b) b
  have ret : w.Completes lookup "L8" post ⟨false,post,1,[]⟩ := .ret h.form.fetch
  refine ⟨post,?_,(source input).live,by simp [post,returned,measured,write,output,a0,a3,s6,project]⟩
  rw [show Rearrange.refusal i j b.len+3 = 1+(Rearrange.refusal i j b.len+1)+1 by omega]
  exact called h input.live run_ ret

private theorem sub (l : holds s x i) (r : holds s y j) (le : j ≤ i) :
    (Operation.binary dst .sub (load x) (load y)).step s yes no = some (.go yes (write s dst (i-j)) []) := by
  simp [Operation.step,Rearrange.read l,Rearrange.read r,arithmetic,write,Core.Reference.Library.word_sub le]

private theorem readyAt (start : ready s t) (val : holds s s7 keep) (size : keep ≤ t.len) (fits : keep < UInt64.size) :
    openBlock.apply s = some ("L5",s.write s4 (.cursor (t.openAt keep))) := by
  unfold ready at start
  unfold holds at val
  simp [openBlock,load,Block.apply,Transfer.inputs,position,val,start,UInt64.toNat_ofNat_of_lt' fits,
    Block.run,Move.accepts,guard,NativeCall.apply,size,Reply.success,Transfer.write]

private theorem wrap (h : Begins lookup w types e) (start : ready s t) (val : holds s s7 keep)
    (le : keep ≤ t.len) (fit : t.len < UInt64.size) :
    ∃ post, w.Completes lookup "L4" s ⟨true,post,4,[]⟩ ∧ post output = some (.cursor (t.openAt keep)) := by
  let x := Local.cursor (t.openAt keep)
  let a := s.write s4 x
  let b := a.write inside x
  let post := b.write output x
  have ret : w.Completes lookup "L7" post ⟨true,post,1,[]⟩ := .ret h.form.fetch
  have outer := ret.copy (pc := "L6") h.form.fetch (State.here _)
  have inner := outer.copy (pc := "L5") h.form.fetch (State.here _)
  exact ⟨post,inner.transfer h.form.fetch (readyAt start val le (by omega)),State.here _⟩

private theorem finishOpen (h : Begins lookup w types e) (input : Pair s t i j) (n : holds s s6 t.len)
    (le : i ≤ j) (size : j ≤ t.len) (fit : t.len < UInt64.size) :
    ∃ post, w.Completes lookup "L2" s ⟨true,post,6,[]⟩ ∧ post output = some (.cursor (t.openAt (t.len-(j-i)))) := by
  let u := write s s8 (j-i)
  let keep := t.len - (j-i)
  let v := write u s7 keep
  have live : ready v t := by simpa [v,u,ready,write,a0,s7,s8] using input.live
  have top : holds u s6 t.len := by simpa [u,write,holds,s6,s8] using n
  obtain ⟨post,run_,out⟩ := wrap (keep := keep) h live (State.here _) (by unfold keep; omega) fit
  have rhs := sub (dst := s7) (y := s8) (yes := "L4") (no := "L4") top (show holds u s8 (j-i) from State.here _) (by omega)
  have second := run_.test (pc := "L3") h.form.fetch rhs
  exact ⟨post,second.test h.form.fetch (sub input.right input.left le),out⟩

theorem Begins.accepts (h : Begins lookup w types e) (input : Pair s b i j)
    (model : b.Models cap xs.toArray) (bounds : i ≤ j ∧ j ≤ b.len) (fit : b.len < UInt64.size) :
    ∃ post t, w.Completes lookup w.entry s ⟨true,post,Rearrange.labels (j-i) (b.len-j) + 8,[]⟩ ∧
      post output = some (.cursor (t.openAt (b.len-(j-i)))) ∧
      t.Models cap (rotated xs i j b.len).toArray ∧ Rearrange.Frame i b.len b t := by
  have last : b.len = xs.length := by simpa using model.size
  obtain ⟨t,ran,contents,frame_⟩ := h.child.accepts (sent input) model ⟨bounds.1,bounds.2,by omega⟩ fit
  have eq := frame_.len
  have n : holds (returned (measured s b) t) s6 t.len := by simp [holds,returned,measured,write,eq,a0,s6]
  obtain ⟨post,run_,out⟩ := finishOpen h (source input) n bounds.1 (by omega) (by omega)
  rw [eq] at out
  refine ⟨post,t,?_,out,contents,frame_⟩
  rw [show Rearrange.labels (j-i) (b.len-j) + 8 = 6 + (Rearrange.labels (j-i) (b.len-j)+1)+1 by omega]
  exact called h input.live ran run_

end Vive.C.Compaction.Drain
