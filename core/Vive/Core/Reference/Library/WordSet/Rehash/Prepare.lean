-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Rehash.Tests
import Vive.Core.Reference.Library.WordSet.Alloc.Reader

/-! The selected staging code either retains the old table
    or acquires all required storage before visiting any key.
    The dense path releases its new directory on row denial. -/
namespace Vive.Core.Reference.Library.WordSet.Rehash
variable {K : Type} [Key K]

open Adapter
open WordDeque (Image)
private def allocate (s : Status) (f : Frame) (dense : s.dense) (arg : f.number? a=some (.ref .size)) :
    Adapter.Effect (startEnv K s) (.alloc i a) f 0 :=
  ⟨s.granted,if s.granted then f.set! i (obj .dir) else f,1,fun x => by
    have h := Alloc.alloc (i:=i) x.val.job ((startEnv K s x).arg arg)
    have dom : (startEnv K s x).object .dir=(Alloc.dir x.val.job).owner := by
      change (x.val.first s.dense).dir.owner=_
      rw [dense]; rfl
    have own : (startEnv K s x).value (obj .dir)=some (Alloc.dir x.val.job).owner := congrArg some dom
    rw [(known x).first dense] at h
    dsimp only; split <;> simp_all only [↓reduceIte,Env.put] <;> exact h⟩
private def reserve (s : Status) (f : Frame) (dense : s.dense) (grant : s.granted)
    (before : f.object? i=some .old) (arg : f.number? a=some (.ref .cap)) :
    Adapter.Effect (startEnv K s) (.reserve i a) f 1 :=
  ⟨s.moves,if s.moves then f.set! i (obj .src) else f,2,fun x => by
    have own : liveAt ((startEnv K s x).slots f) i=.ok x.val.t.row.storage := (startEnv K s x).held before
    have w : Image.Address ((startEnv K s x).slots f) a x.val.cap := .ofWord ((startEnv K s x).arg arg) (cap_fit x.val.fits)
    have v := Image.grow (m:=x.val.directory) (policy:=x.val.policy) own w (more x dense)
    change runOp _ _ _ _ = .ok ⟨x.val.grow.1,if x.val.grow.1 then _ else _,x.val.grow.2⟩ at v
    have mem : (startEnv K s x).memory 2=x.val.grow.2 := by change x.val.staged s.dense=_; rw [dense]; rfl
    rw [(known x).second grant] at v
    dsimp only; rw [mem]; split <;> simp_all only [↓reduceIte,Env.put] <;> exact v⟩
private def load (s : Status) (f : Frame) (p : f.object? i=some .old) (m) :
    Adapter.Effect (startEnv K s) (.scap j i) f m :=
  ⟨true,f.set! j (reg .oldCap),m,fun x => by
    have h : Image.Holds ((startEnv K s x).slots f) i x.val.t.row := .inl ((startEnv K s x).held p)
    dsimp only; rw [h.capacity,Env.put]; rfl⟩
private def drop (f : Frame) (h : f.object? i=some .dir) : Adapter.Effect (startEnv K .row) (.drop i) f 2 :=
  ⟨true,f.set! i .vacant,3,fun x => by
    have l : liveAt ((startEnv K .row x).slots f) i=.ok x.val.dir.owner := (startEnv K .row x).held h
    dsimp only; rw [runOp,l,Env.put]; rfl⟩
private def prim (s : Status) (op : Op) (f : Frame) (m) : Option (Adapter.Effect (startEnv K s) op f m) :=
  match s,op,m with
  | .row,.drop i,2 => if h : f.object? i=some .dir then some (drop f h) else none
  | s,.scap _ i,m => if h : f.object? i=some .old then some (load s f h m) else none
  | s,.alloc _ a,0 => if h : s.dense ∧ f.number? a=some (.ref .size) then some (allocate s f h.1 h.2) else none
  | s,.reserve i a,1 =>
    if h : s.dense ∧ s.granted ∧ f.object? i=some .old ∧ f.number? a=some (.ref .cap) then
      some (reserve s f h.1 h.2.1 h.2.2.1 h.2.2.2) else none
  | _,_,_ => none

private def params : Frame := #[.vacant,.vacant,reg .cap,.vacant]
private def outputs : Frame := #[obj .cells,obj .dir,reg .cap,reg .mask]
private def allocateBoth (c : Alloc.Worker p q) (s : Status) (m : s≠.keep) (d : s.dense=false) :
    Summary (startEnv K s) p (entry (startEnv K s) q params) 0 :=
  ⟨s.moves,if s.moves then outputs else params,2,c.cost,false,fun x => by
    have h := c.executes x.val.job
    unfold Call.runs Alloc.spec Alloc.output at h
    rw [(known x).sparse m d] at h
    cases s <;> first | contradiction | exact h | (rename_i a; cases a <;> first | exact h | contradiction)
    ,by intro no; contradiction⟩
def prepare (p : Checked) (s : Status) : Reader (startEnv K s) p where
  compare := compareEnter s
  calculate := calcEnter s
  primitive := prim s
  worker q f m := do
    if h : f=params ∧ m=0 then
      if k : s≠.keep ∧ s.dense=false then
        let c ← Alloc.raw? p q
        return h.1 ▸ h.2 ▸ allocateBoth c s k.1 k.2
    none

end Vive.Core.Reference.Library.WordSet.Rehash
