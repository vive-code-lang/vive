-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Write.Install
import Vive.Core.Reference.Library.WordMap.Intern.Row.Frame
import Vive.Core.Reference.Library.WordMap.Write.Growth.Reserve

namespace Vive.Core.Reference.Library.WordMap.Intern.Row
open Adapter Machine Collection.Dense
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]

private def probe : Lookup Mark Part := ⟨.cells,.mask,.atom .query,.atom .key,.hash,.pos,.word (.ref .resident)⟩

private theorem describes (y : Run (K:=K) b) : probe.Describes (world b y) b.hit K := by
  refine ⟨y.x.t,y.x.query,wordValue,y.x.valid,Nat.le_max_left ..,rfl,y.hit,?_⟩
  rw [←y.hit]
  change _ = #[_,_,_,_,_,y.x.resident.map _]
  cases e : y.x.resident
  · rfl
  · rename_i n
    have value : y.x.selected=n := by simp [Input.selected,e]
    rw [←value];rfl

private def room (on : b.reserve) (c : Insert.RoomWorker p q) :
    Summary (world (K:=K) b) p (entry (world b) q #[atom .rows]) 0 :=
  ⟨b.space,#[atom .room],1,⟨11,0⟩,false,fun y => by
    have run := c.executes y.x.rows
    have fresh : y.x.room=Insert.room y.x.rows := by rw [Input.room,y.reserve,if_pos on]
    rw [←fresh,y.room] at run
    change Returns _ _ (11+0*_) _ _ _ _ _
    rw [Nat.zero_mul,Nat.add_zero]
    exact run,by intro z;contradiction⟩

private def before : Frame := #[atom .cells,reg .mask,reg .pos,reg .hash,atom .query,reg .count]
private def added : Frame := #[atom .written,reg .newMask,reg .dest,.vacant,.vacant,.vacant]
private def stage (b : Phase) := if b.reserve then 1 else 0

private theorem memory (y : Run (K:=K) b) : (world b y).memory (stage b)=y.x.write.mem := by
  unfold stage
  cases h : b.reserve
  · change y.x.rows.mem=y.x.room.mem
    rw [y.prev (by simp [h])]
  · rfl

private def insert (entered : b=.entered align s)
    (c : Implementation (fun x : Write.Sample s K => Write.Install.spec x.r) p q) :
    Summary (world (K:=K) b) p (entry (world b) q before) (stage b) :=
  ⟨b.ok,if b.ok then added else before,2,c.cost,false,fun y => by
    obtain ⟨w,eq⟩ := y.step _ _ entered
    have run := c.executes w
    rw [eq] at run
    have ok : y.x.write.allocation.ok=b.ok := by rw [←eq,w.ok,entered];rfl
    dsimp only
    rw [memory y]
    simp only [Write.Install.spec,ok] at run
    cases yes : b.ok <;>simp only [yes,Bool.false_eq_true,↓reduceIte] at run <;>exact run,
    by intro z;contradiction⟩

def worker [Home.Select K] [QueryKey.Reader K] [DecidableEq Instr] (p : Checked) (b : Phase) :
    Summarize (world (K:=K) b) p := fun q f m => do
  if h : f=#[atom .rows] ∧ m=0 ∧ b.reserve then
    let c ← Insert.RoomWorker.read? p q
    return h.1 ▸ h.2.1 ▸ room h.2.2 c
  if h : f=before ∧ m=stage b then
    match b with
    | .denied => none
    | .entered _ s =>
      if fresh : s≠.hit then
        let c ← Write.Install.certify? (K:=K) s fresh p q
        return h.1 ▸ h.2 ▸ insert rfl c
      else none
  else probe.worker? p describes q f m

namespace Fresh

private def before : Frame := #[atom .cells,reg .mask,reg .pos,reg .hash]
private def ready : Frame := #[atom .reserved,reg .newMask,reg .dest,reg .hash]

private def prepare (entered : b=.entered align s)
    (c : Implementation (fun x : Write.Sample s K => Write.Growth.spec binding x.r) p q) :
    Summary (world (K:=K) b) p (entry (world b) q before) (stage b) :=
  ⟨b.ok,if b.ok then ready else before,2,c.cost,false,fun y => by
    obtain ⟨w,eq⟩ := y.step _ _ entered
    have run := c.executes w
    rw [eq] at run
    have ok : y.x.write.allocation.ok=b.ok := by rw [←eq,w.ok,entered];rfl
    have out : (world b y).slots (if b.ok then ready else before)=
        Write.Growth.args (binding wordValue) y.x.write.next y.x.key := by
      cases yes : b.ok
      · have stayed : y.x.write.next=y.x.t := Rehash.unchanged (ok.trans yes)
        rw [stayed];rfl
      · change #[_,word (mask (y.x.write.final .copyOrInsert).width),_,_]=_
        rw [y.x.write.final_width];rfl
    dsimp only
    rw [memory y,out]
    simp only [Write.Growth.spec,ok] at run
    exact run,
    by intro z;contradiction⟩

def reserve? [Home.Select K] [DecidableEq Instr] (p : Checked) (b : Phase) :
    Summarize (world (K:=K) b) p := fun q f m => do
  if h : f=before ∧ m=stage b then
    match b with
    | .denied => none
    | .entered _ s =>
      let c ← Write.Growth.reserve? (K:=K) binding s p q
      return h.1 ▸ h.2 ▸ prepare rfl c
  else none

end Fresh

end Vive.Core.Reference.Library.WordMap.Intern.Row
