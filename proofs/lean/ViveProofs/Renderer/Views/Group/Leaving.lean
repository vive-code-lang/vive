-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Projection
import ViveProofs.Renderer.Views.Projection.Return

/-! The C caller regains each directly addressed object. The
    Reference restoration additionally copies retained values and
    restores the parents of temporary windows. The native transfer
    theorem identifies both operations at every active position. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views.Call (Site Route)
variable {p : Checked} {texts : List String} {f : Member p texts} {g : Endpoint p}
variable {site : Site} {xs : List Nat} {ws : List CallWindow} {yes no i : Nat}
variable {s out : Reference.Slots} {m : Memory} {c dest : C.Views.Slots}
variable (b : Bridge f g site xs ws yes no)

def restored (s : Slots) (xs : List Nat) (parents : List (Nat × ByteView)) (out : Slots) :=
  restoreArgs (moveArgs s xs) xs (restoreParents parents out)

private def pointer (i : Nat) (x : Route × Nat) := x.1.slot == i && x.1.writes
private def address (i : Nat) (x : Argument × Nat) := x.1.slot == i && x.1.writes

private theorem absent (no : b.routes.zipIdx.find? (pointer i) = none) :
    b.plan.zipIdx.find? (address i) = none := by
  refine List.find?_eq_none.mpr ?_
  rintro ⟨a,j⟩ used
  obtain ⟨r,pos,slot,wr,_⟩ := partner b (List.mem_zipIdx_iff_getElem?.mp used)
  have off := List.find?_eq_none.mp no (r,j) (List.mem_zipIdx_iff_getElem?.mpr pos)
  simpa [pointer,address,slot,wr] using off

private theorem localSlot (bound : i < c.size) :
    (C.Views.Call.restore c dest b.routes)[i]? = some
      (match b.routes.zipIdx.find? (pointer i) with
       | some (_,j) => dest[j]!
       | none => c[i]) := by
  rw [C.Views.Call.restore,Array.getElem?_ofFn,dif_pos bound]
  rfl

variable (prep : prepareCall s xs ws = .ok (some (Transfers.enter s b.plan,parents)))
variable (keep : Transfers.Holds (Transfers.demands xs b.plan) (Transfers.enter s b.plan) out)
variable (parent : FrameStore f.worker m s c) (child : Projection.Shared g.params.length m out dest)

include prep keep parent child in
private theorem resolution (sl : i < s.size) :
    let src := (restored s xs parents out)[i]?
    let tgt := (C.Views.Call.restore c dest b.routes)[i]?
    (src = s[i]? ∧ tgt = c[i]?) ∨ ∃ (j : Nat), j < g.params.length ∧ src = out[j]? ∧ tgt = dest[j]? ∧
      (editable f.worker.vars i → editable g.vars j) := by
  dsimp only
  cases found : b.routes.zipIdx.find? (pointer i) with
  | none =>
    have eq := b.layout.leave prep keep
    have none_ := absent b found
    unfold address at none_
    left
    constructor
    · rw [restored,←eq,Transfers.leave,Array.getElem?_ofFn,dif_pos sl,none_]
      exact (getElem?_pos s _ sl).symm
    · by_cases cl : i < c.size
      · rw [localSlot b cl,found,getElem?_pos c _ cl]
      · simp [C.Views.Call.restore,cl,Array.getElem?_eq_none (Nat.le_of_not_gt cl)]
  | some pair =>
    right
    obtain ⟨r,j⟩ := pair
    have pos := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some found)
    obtain ⟨a,src,eq,wr,idx,_,_,mutual_,_⟩ := origin b pos
    change r.slot = a.slot at eq
    change r.writes = a.writes at wr
    have link := List.find?_some found
    have dest_ : a.slot = i ∧ a.writes := by simpa [pointer,eq,wr] using link
    have cl : i < c.size := parent.physical_bound (dest_.1 ▸ idx)
    rw [localSlot b cl,found]
    have arg : j < g.params.length := (size b) ▸ (List.getElem?_eq_some_iff.mp src).1
    have got := Nat.lt_of_lt_of_le arg child.left
    have val := Nat.lt_of_lt_of_le arg child.right
    refine ⟨j,arg,?_,by simp [val,getElem!_pos dest j val],?_⟩
    · have returned := b.layout.resultAt prep keep src (by rwa [dest_.1])
      simpa [restored,dest_.1,dest_.2,got,getElem!_pos out j got] using returned
    · intro mode
      have valid := mutual_ dest_.2 (dest_.1.symm ▸ mode)
      simpa only [editable,C.Scalar.Worker.vars,List.getElem?_append_left arg] using valid

include prep keep parent child in
theorem regainWith (saved : Within (footprint f.worker.vars c) scope) (permitted : Within (footprint g.vars dest) scope) :
    let after := C.Views.Call.restore c dest b.routes
    FrameStore f.worker m (restored s xs parents out) after ∧ Within (footprint f.worker.vars after) scope := by
  have source_size : (restored s xs parents out).size = s.size := by
    simp [restored,restoreArgs_size,moveArgs_size]
  have target_size : f.worker.vars.length ≤ (C.Views.Call.restore c dest b.routes).size := by
    simpa [C.Views.Call.restore] using parent.physical
  refine ⟨⟨by rw [source_size]; exact parent.width,target_size,?_⟩,?_⟩
  · intro i v found need
    have inside := source_size ▸ (Array.getElem?_eq_some_iff.mp found).1
    rcases resolution b prep keep parent child inside with ⟨a,d⟩ | ⟨_,param,a,d,_⟩
    · rw [a] at found; rw [d]; exact parent.paired found need
    · rw [a] at found; rw [d]; exact child.has param found
  · rintro r k ⟨i,v,mode,hit,present⟩
    have inside := parent.inside (by
      obtain ⟨v,found,_⟩ := Option.map_eq_some'.mp mode
      exact (List.getElem?_eq_some_iff.mp found).1)
    rcases resolution b prep keep parent child inside with ⟨_,d⟩ | ⟨j,_,_,d,valid⟩
    · exact saved _ _ ⟨i,v,mode,d.symm.trans hit,present⟩
    · exact permitted _ _ ⟨j,v,valid mode,d.symm.trans hit,present⟩

variable (whole : Resident g.params.length g.vars m out dest)

include prep keep parent whole in
theorem regain (saved : Within (footprint f.worker.vars c) scope) (permitted : Within (footprint g.vars dest) scope) :
    let after := C.Views.Call.restore c dest b.routes
    FrameStore f.worker m (restored s xs parents out) after ∧ Within (footprint f.worker.vars after) scope :=
  regainWith b prep keep parent (Projection.fromResident whole (by simp [Endpoint.vars])) saved permitted

end ViveProofs.Renderer.Views.Group
