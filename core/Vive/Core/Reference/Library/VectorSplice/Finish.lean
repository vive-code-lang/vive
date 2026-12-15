-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDrain.Finish
import Vive.Core.Reference.Library.VectorSplice.Model
import Vive.Core.Reference.Library.VectorSplice.Install

namespace Vive.Core.Reference.Library.VectorSplice.Finish
open Machine
open Collection.Dense

def code (drain append rotate : ProcInstance) : List Instr :=
  [.step (.unpack 0 [3,4,5,6]) 1 1,.step (callOp drain [3,2]) 2 13,
   .step (.cmp .eq (.reg 6) (.lit 0)) 3 6,.step (.move 4 1) 4 4,.step (.move 2 4) 5 5,.jump 11,
   .step (.move 2 1) 7 7,.step (.len 7 1) 8 8,.step (callOp append [1,4]) 9 8,
   .step (.len 8 1) 10 10,.step (callOp rotate [1,5,7,8]) 11 10,
   .step (.releaseEmpty 4) 12 11,.ret true,.step (.pack 0 [3,4,5,6]) 14 14,.ret false]

structure Certificate (p : Checked) (q : CheckedProc) where
  drain : Worker p (fun k => PLift (VectorDrain.Finishes k))
  append : Appender p
  rotate : Rotator p
  body : Body q (code drain.target append.target rotate.target) 7

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate p q) := do
  let drain ← Worker.find? p q 1 (fun k => body? k VectorDrain.finishCode 2)
  let append ← Worker.find? p q 8 (Append.read? p)
  let rotate ← Worker.find? p q 10 (Rearrange.Rotate.Certificate.read? p)
  let body ← body? q (code drain.target append.target rotate.target) 7
  return ⟨drain,append,rotate,body.down⟩

def Certificate.cost (h : Certificate p q) : Adapter.Cost := ⟨46+h.append.cert.cost.fixed,6+h.append.cert.cost.rate⟩

private def opened (w : Window) (cap : Nat) : Slots :=
  #[none,none,none,some (VectorDrain.drain cap w.removed),owned w.other,word w.cut,word w.install,none,none]

private def arrived (w : Window) (cap : Nat) : Slots :=
  #[none,none,owned ⟨cap,w.removed.kept⟩,none,owned w.other,word w.cut,word w.install,none,none]

private def stage (w : Window) (v donor : Buffer) (i j : Option Value := none) : Slots :=
  #[none,owned v,none,none,owned donor,word w.cut,word w.install,i,j]

private theorem release_ (h : Certificate p q) (w : Window) (v : Buffer) (cap : Nat) :
    Returns p policy 2 ⟨q,11,stage w v ⟨cap,#[]⟩ i j⟩ m true #[none,owned v]
      {m with held:=m.held-cap} := by
  let f := stage w v ⟨cap,#[]⟩ i j
  let t := f.set! 4 none
  have freed : runOp policy f m (.releaseEmpty 4) = .ok ⟨true,t,{m with held:=m.held-cap}⟩ := rfl
  exact ⟨t,(step (h.body.site 11) freed).trans (ret (h.body.site 12)),rfl⟩

private theorem installed (h : Certificate p q) (w : Window) (ready : Ready cap w) (done : w.install=0) :
    Returns p policy 5 ⟨q,3,arrived w cap⟩ m true (output cap w) (w.free cap m) := by
  let a := arrived w cap
  let b := #[none,owned w.other,owned ⟨cap,w.removed.kept⟩,none,none,word w.cut,word w.install,none,none]
  let c := stage w w.other ⟨cap,#[]⟩
  have take : runOp policy a m (.move 4 1) = .ok ⟨true,b,m⟩ := rfl
  have empty : runOp policy b m (.move 2 4) = .ok ⟨true,c,m⟩ := by
    unfold b;rw [ready.installed done];rfl
  have end_ := release_ (i:=none) (j:=none) (policy:=policy) (m:=m) h w w.other cap
  simp only [output,Window.result,Window.free,done,↓reduceIte]
  exact ((end_.before (jump (h.body.site 5))).before
    (step (h.body.site 4) empty)).before (step (h.body.site 3) take)

private theorem pending (h : Certificate p q) (w : Window) (ready : Ready cap w) (todo : w.install≠0) :
    Returns p policy (38+h.append.cert.cost.fixed+h.cost.rate*w.size) ⟨q,6,arrived w cap⟩
      m true (output cap w) (w.free cap m) := by
  obtain ⟨inside,room,bound⟩ := ready.pending todo
  let src : Buffer := ⟨cap,w.removed.kept⟩
  let empty : Buffer := ⟨w.other.cap,#[]⟩
  let xs := w.removed.kept.toList
  let tail_ := w.other.items.toList
  let full := extend src tail_
  let out := w.result cap
  let i := word xs.length.toUInt64
  let j := word (xs.length+tail_.length).toUInt64
  let a := stage w src w.other
  let b := stage w src w.other i
  let c := stage w full empty i
  let d := stage w full empty i j
  let t := stage w out empty i j
  have start : runOp policy (arrived w cap) m (.move 2 1) = .ok ⟨true,a,m⟩ := rfl
  have middle : runOp policy a m (.len 7 1) = .ok ⟨true,b,m⟩ := rfl
  have length : runOp policy c m (.len 8 1) = .ok ⟨true,d,m⟩ := by
    unfold d j;rw [←List.length_append];rfl
  have fits : xs.length+tail_.length < UInt64.size :=
    Nat.lt_of_le_of_lt room (Nat.lt_of_le_of_lt bound (by decide))
  have rotate_ := Rotator.install (m:=m) (policy:=policy) h.rotate xs tail_ cap w.cut inside fits
  have end_ := release_ (i:=i) (j:=j) (policy:=policy) (m:=m) h w out w.other.cap
  have turn := h.rotate.call (s:=d) (h.body.site 10) rfl rotate_ (Nat.le_refl 4)
    (by unfold out Window.result;rw [if_neg todo];rfl) end_
  have valid : Valid src := ⟨Nat.le_trans (Nat.le_add_right _ _) room,bound⟩
  let r : Append.Request := ⟨src,w.other,valid,ready.other,policy,m⟩
  have add := Appender.reserved h.append r room
  have join := h.append.call (s:=b) (h.body.site 8) rfl add (Nat.le_refl 2) rfl
    (turn.before (step (h.body.site 9) length))
  have reached := (join.before (step (h.body.site 7) middle)).before (step (h.body.site 6) start)
  simp only [Window.free,if_neg todo]
  apply reached.extend
  simp only [r,xs,tail_,Array.length_toList,Window.size,Adapter.Cost.bound,Certificate.cost,
    Collection.Capacity.State.len,Nat.add_mul,Nat.mul_add]
  omega

private theorem route (h : Certificate p q) (w : Window) (ready : Ready cap w) :
    Returns p policy (39+h.append.cert.cost.fixed+h.cost.rate*w.size) ⟨q,2,arrived w cap⟩
      m true (output cap w) (w.free cap m) := by
  let f := arrived w cap
  have cmp : runOp policy f m (.cmp .eq (.reg 6) (.lit 0)) = .ok ⟨w.install==0,f,m⟩ := rfl
  by_cases done : w.install=0
  · rw [beq_iff_eq.mpr done] at cmp
    exact ((installed h w ready done).before (step (h.body.site 2) cmp)).extend (by omega)
  · rw [show (w.install==0)=false by simp [done]] at cmp
    exact ((pending h w ready done).before (step (h.body.site 2) cmp)).extend (by omega)

private def packed (w : Window) (cap : Nat) : Slots :=
  #[some (w.wrap cap),none,none,none,none,none,none,none,none]

/-- Refusal reassembles the entire splice. Success releases exactly the
    emptied allocation after returning or constructing the new vector. -/
theorem Certificate.executes (h : Certificate p q) (x : Finishing) :
    (finish x).runs p q (h.cost.bound x.val.value.size) := by
  let r := x.val
  let w := r.value
  let req : VectorInto.Sized := ⟨⟨r.cap,w.removed,r.mem,r.policy⟩,x.property.2⟩
  let f := packed w r.cap
  let a := opened w r.cap
  have split_ : runOp r.policy f r.mem (.unpack 0 [3,4,5,6]) = .ok ⟨true,a,r.mem⟩ := rfl
  have worker := h.drain.cert.down.executes (p:=p) req
  dsimp only [Adapter.Call.runs,VectorDrain.finish,req] at worker
  dsimp only [Adapter.Call.runs,finish]
  rw [frame,entry_vacant_locals h.body.vacant]
  cases done : x.val.value.removed.pending.size == 0 with
  | false =>
    rw [show (w.removed.pending.size==0)=false from done] at worker
    have restore : runOp r.policy a r.mem (.pack 0 [3,4,5,6]) = .ok ⟨true,f,r.mem⟩ := rfl
    have no : Returns p r.policy 2 ⟨q,13,a⟩ r.mem false (pair r.cap w) r.mem :=
      ⟨f,(step (h.body.site 13) restore).trans (ret (h.body.site 14)),rfl⟩
    have stop := h.drain.call (s:=a) (h.body.site 1) rfl worker (Nat.le_refl 2) rfl no
    exact (stop.before (step (h.body.site 0) split_)).extend (by unfold cost Adapter.Cost.bound;dsimp;omega)
  | true =>
    rw [show (w.removed.pending.size==0)=true from done] at worker
    have tail_ := route (policy:=r.policy) (m:=r.mem) h w x.property.1
    have recover := h.drain.call (s:=a) (h.body.site 1) rfl worker (Nat.le_refl 2) rfl tail_
    exact (recover.before (step (h.body.site 0) split_)).extend (by
      simp only [w,r,cost,Adapter.Cost.bound];omega)

def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation finish p q) := do
  let proof ← certify? p q
  return ⟨proof.cost,proof.executes⟩

end Vive.Core.Reference.Library.VectorSplice.Finish
