-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frame.WordGraph
import Vive.System.Variants
import Vive.Core.Reference.Primitive.Execution

namespace Vive.System.Projected
open Vive.Core Vive.Core.Reference Vive.Frame.WordGraph

def represented (v : Variant) : Value := .record (.word v.tag :: v.payload.map .word)

private theorem opened (v : Variant) (fields : List Nat) (s : Slots)
    (live : liveAt s src = .ok (represented v)) :
    runOp policy s m (.caseOf src k fields false) =
      .ok (if v.tag.toNat = k then
        ⟨true,(fields.zip (v.payload.map Value.word)).foldl (fun x (i,n) => x.set! i (some n)) (s.set! src none),m⟩
      else ⟨false,s,m⟩) := by
  simp [runOp,variantAt,live,represented,bind,Except.bind,pure,Except.pure]
  split <;> simp_all

def cell : Val → Option Value
  | .vacant => none
  | .word w => some (.word w)
  | .variant c => some (represented c)
  | .owner id xs => some (.owner id xs)

def frame (x : State) : Slots := (x.map (cell ∘ Row.val)).toArray

private theorem put (x : State) (v : Val) : frame (putValue x i v) = (frame x).set! i (cell v) := by
  let _ : Inhabited Row := ⟨Row.empty 0⟩
  simp [frame,putValue,List.modify_eq_set,List.map_set,Array.set!_eq_setIfInBounds,List.setIfInBounds_toArray]

private theorem frame_overwrite (writes : List (Nat × Val)) (x : State) :
    frame (overwrite writes x) = writes.foldl (fun row (i,v) => row.set! i (cell v)) (frame x) := by
  induction writes generalizing x with
  | nil => rfl
  | cons e tail ih =>
    rcases e with ⟨i,v⟩
    change frame (overwrite tail (putValue x i v)) = _
    rw [ih,put]
    rfl

private theorem live (read : x[i]? = some r) (got : cell r.val = some v) : liveAt (frame x) i = .ok v := by
  simp [liveAt,frame,read,got]

private theorem words {ids : List Nat} (read : ids.mapM (getWord? x) = some xs) :
    ids.mapM (liveAt (frame x)) = .ok (xs.map .word) := by
  induction ids generalizing xs with
  | nil => cases read; rfl
  | cons i ids ih =>
    rw [List.mapM_cons] at read
    obtain ⟨w,v,rest⟩ := Option.bind_eq_some.mp read
    obtain ⟨r,seen,tagged⟩ := Option.bind_eq_some.mp v
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some.mp rest
    cases eq
    have value : cell r.val = some (.word w) := by
      cases e : r.val <;> simp [e] at tagged
      simp [cell,tagged]
    simp [List.mapM_cons,live seen value,ih tail,bind,Except.bind,pure,Except.pure]

private theorem fill (s : Slots) (ids : List Nat) (ws : List Word) :
    (ids.zip (ws.map Val.word)).foldl (fun row (i,v) => row.set! i (cell v)) s =
    (ids.zip (ws.map Value.word)).foldl (fun row (i,v) => row.set! i (some v)) s := by
  induction ids generalizing s ws with
  | nil => rfl
  | cons i ids ih =>
    cases ws with
    | nil => rfl
    | cons n ws => exact ih _ ws

private theorem inject (h : (VariantOp.inject dst arms tag ids).exec x = some (ok,y)) :
    runOp policy (frame x) m (.inject dst tag.toNat ids) = .ok ⟨ok,frame y,m⟩ := by
  obtain ⟨⟨_,_⟩,writes,eq⟩ := Option.map_eq_some'.mp h
  cases eq
  obtain ⟨ws,src,rest⟩ := Option.bind_eq_some.mp writes
  obtain ⟨v,tagged,done⟩ := Option.bind_eq_some.mp rest
  unfold variant? at tagged
  split at tagged <;> try contradiction
  cases Option.some.inj tagged
  cases done
  rw [frame_overwrite]
  simp [runOp,bind,Except.bind,pure,Except.pure,words src,cell,represented,List.foldl_map]

private theorem openArm (h : (VariantOp.openArm src tag ids).exec x = some (ok,y)) :
    runOp policy (frame x) m (.caseOf src tag ids false) = .ok ⟨ok,frame y,m⟩ := by
  obtain ⟨⟨_,_⟩,writes,eq⟩ := Option.map_eq_some'.mp h
  cases eq
  obtain ⟨r,read,branch⟩ := Option.bind_eq_some.mp writes
  cases hit : r.val <;> simp only [hit] at branch <;> try contradiction
  rename_i v
  have got := live read (show cell r.val = some (represented v) by rw [hit];rfl)
  rw [opened v ids _ got]
  by_cases selected : v.tag.toNat = tag
  · simp only [selected,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at branch
    by_cases len : ids.length = v.payload.length <;> simp [guard,len] at branch <;> try contradiction
    obtain ⟨rfl,rfl⟩ := branch
    rw [if_pos selected,frame_overwrite,List.foldl_cons,fill]
    rfl
  · simp [selected] at branch
    obtain ⟨rfl,rfl⟩ := branch
    simp [selected,overwrite]

private theorem copy (h : (VariantOp.copy i d).exec x = some (ok,y)) (active : (shape x)[i]? ≠ some .vacant) :
    runOp policy (frame x) m (.scalar d (.copy i)) = .ok ⟨ok,frame y,m⟩ := by
  obtain ⟨⟨_,_⟩,writes,eq⟩ := Option.map_eq_some'.mp h
  cases eq
  obtain ⟨r,read,done⟩ := Option.bind_eq_some.mp writes
  cases done
  have some_ : (cell r.val).isSome := by
    cases hit : r.val <;> simp [cell]
    simp [shape,read,hit,Val.kind] at active
  obtain ⟨v,value⟩ := Option.isSome_iff_exists.mp some_
  rw [frame_overwrite]
  simp [runOp,scalarResult,bind,Except.bind,pure,Except.pure,live read value,value]

theorem clear (ids : List Nat) (x : State) :
    ((VariantOp.clear ids).exec x).map (fun (b,t) => (b,frame t)) =
    some (true,ids.foldl (fun s i => s.set! i none) (frame x)) := by
  simp [VariantOp.exec,VariantOp.writes,frame_overwrite,cell,List.foldl_map]

private theorem exec_agrees (site : variantOp? q rs src = some op) (admitted : op.check (shape x) = some outs)
    (ran : op.exec x = some (ok,y)) :
    runOp policy (frame x) m src = .ok ⟨ok,frame y,m⟩ := by
  unfold variantOp? at site
  split at site
  · obtain ⟨_,_,more⟩ := Option.bind_eq_some.mp site
    obtain ⟨_,guarded,done⟩ := Option.bind_eq_some.mp more
    cases done
    have tag : _ := guarded
    simp [guard] at tag
    simpa [tag] using (inject (m:=m) (policy:=policy) ran)
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some'.mp site
    exact openArm ran
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some'.mp site
    apply copy ran
    obtain ⟨k,get,m⟩ := Option.bind_eq_some.mp admitted
    obtain ⟨_,required,_⟩ := Option.bind_eq_some.mp m
    simp [guard] at required
    simp [get,required]
  · contradiction

/-- For an admitted variant instruction, the scheduler's bank step and
    the source operation agree on the edge, values and unchanged memory. -/
theorem step (site : variantOp? q rs src = some v) (rep : Rep d t x)
    (ok : checkOp (.variant v) t = some outs) :
    ∃ b y u, exec (.variant v) x env = some (b,y) ∧ Language.pick outs b = some u ∧
      Rep d u y ∧ runOp policy (frame x) m src = .ok ⟨b,frame y,m⟩ := by
  change v.check t = some outs at ok
  obtain ⟨b,y,u,ran,side,next⟩ := VariantOp.sound rep ok
  exact ⟨b,y,u,ran,side,next,exec_agrees site (rep.typed ▸ ok) ran⟩

end Vive.System.Projected
