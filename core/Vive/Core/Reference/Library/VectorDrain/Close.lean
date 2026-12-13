-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorInto.Endpoints
import Vive.Core.Reference.Library.VectorDrain.Finish

/-! Closing a partially consumed drain visits each remaining item from
the front. The reference release effects occur in that exact order. -/
namespace Vive.Core.Reference.Library.VectorDrain
open Machine
open VectorInto (Cursor Request visit)

def closeCode (next finish : String) : List Instr :=
  [.step (.call next [] [0,2] []) 1 3,.step (.drop 2) 2 2,.jump 0,.step (.call finish [] [0,1] []) 4 5,.ret true,.ret false]

structure Closes (p : Checked) (q : CheckedProc) where
  next : Worker p (fun q => PLift ((VectorInto.Query.pop false).Certificate q))
  finish : Worker p (fun q => PLift (Finishes q))
  body : Body q (closeCode next.name finish.name) 1

def Closes.read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Closes p q) := do
  let next ← Worker.find? p q 0 (fun q => body? q (VectorInto.Query.pop false).code 1)
  let finish ← Worker.find? p q 3 (fun q => body? q finishCode 2)
  let body ← body? q (closeCode next.name finish.name) 1
  return ⟨next,finish,body.down⟩

private def slots (cap : Nat) (c : Cursor) (item : Option Value := none) : Slots := #[some (drain cap c),none,item]

private theorem transfer (h : Closes p q) (c d : Cursor) (reply : visit false c = (d,item))
    (tail : Returns p policy n ⟨q,if item.isSome then 1 else 3,slots cap d item⟩ m true out final) :
    Returns p policy (4+1+n) ⟨q,0,slots cap c⟩ m true out final := by
  have run_ : (pop false ⟨cap,c,m,policy⟩).runs p h.next.proc 4 :=
    VectorInto.Query.Certificate.executes h.next.cert.down _
  simp only [pop,Adapter.Call.runs,reply] at run_
  have pass : ([0,2].map fun i => (slots cap c)[i]!).toArray = pair cap c := rfl
  have ready : restoreArgs (slots cap c) [0,2] (pair cap d item) = slots cap d item := rfl
  have site : q.code[0]? = some (.step (.call h.next.name [] [0,2] []) 1 3) := h.body.site 0
  exact h.next.call site pass run_ (by change 2 ≤ 2; decide) ready tail

private theorem empty (h : Closes p q) (c : Cursor) (stop : c.pending.size = 0) :
    Returns p policy 7 ⟨q,3,slots cap c⟩ m true (restored cap c.kept) m := by
  let result := restored cap c.kept
  let done_ : Slots := #[none,some (.buffer cap c.kept),none]
  have callee := Finishes.empty (p:=p) h.finish.cert.down ⟨cap,c,m,policy⟩ stop
  have pass : ([0,1].map fun i => (slots cap c)[i]!).toArray = pair cap c := rfl
  have ready : restoreArgs (slots cap c) [0,1] result = done_ := rfl
  have site : q.code[3]? = some (.step (.call h.finish.name [] [0,1] []) 4 5) := h.body.site 3
  have tail : Returns p policy 1 ⟨q,4,done_⟩ m true result m := ⟨done_,ret (h.body.site 4),rfl⟩
  exact h.finish.call site pass callee (by change 2 ≤ 2; decide) ready tail

private theorem retire (h : Closes p q) (c : Cursor) (v : Value) :
    run p policy q m (n+2) 1 (slots cap c (some v)) = run p policy q (Reference.release v m) n 0 (slots cap c) := by
  have drop : runOp policy (slots cap c (some v)) m (.drop 2) = .ok ⟨true,slots cap c,Reference.release v m⟩ := rfl
  rw [step (h.body.site 1) drop,if_pos rfl,jump (h.body.site 2)]

private theorem walk (h : Closes p q) (kept : Array Value) (holes : Nat) (xs : List Value) :
    Returns p policy (12+7*xs.length) ⟨q,0,slots cap ⟨kept,holes,xs⟩⟩ m true (restored cap kept) (discard m xs) := by
  induction xs generalizing holes m with
  | nil =>
    let c : Cursor := ⟨kept,holes,([] : List Value)⟩
    exact transfer (item := none) h c c rfl (empty h c rfl)
  | cons v vs ih =>
    let c : Cursor := ⟨kept,holes,v::vs⟩
    let d : Cursor := ⟨kept,holes+1,vs⟩
    have go := (ih (m := Reference.release v m) (holes+1)).before (retire h d v)
    have all := transfer (item := some v) h c d rfl go
    exact all.extend (by simp only [List.length_cons]; omega)

theorem Closes.executes (h : Closes p q) (r : Request) : (close r).runs p q (12+7*r.value.unread.length) := by
  dsimp only [close,Adapter.Call.runs]
  rw [frame,entry_vacant_locals h.body.vacant]
  obtain ⟨kept,holes,xs,shape⟩ := r.value.as_mk
  rw [shape,Core.Compaction.unread_mk]
  exact walk h kept holes xs

def close? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation close p q) := do
  let h ← Closes.read? p q
  return ⟨⟨12,7⟩,h.executes⟩

private def disposal (name : String) : List Instr :=
  [.step (.call name [] [0,1] []) 1 0,.step (.drop 1) 2 2,.ret true]

structure Discards (p : Checked) (q : CheckedProc) where
  child : Worker p (Closes p)
  body : Body q (disposal child.name) 1

def Discards.read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Discards p q) := do
  let c ← Worker.find? p q 0 (Closes.read? p)
  let h ← body? q (disposal c.name) 1
  return ⟨c,h.down⟩

theorem Discards.executes (worker : Discards p q) (r : Request) :
    (discardAll r).runs p q (15+7*r.value.unread.length) := by
  obtain ⟨c,h⟩ := worker
  let m := (close r).final
  let s := restored r.cap r.value.kept
  let final := (discardAll r).final
  have drop : runOp r.policy s m (.drop 1) = .ok ⟨true,#[none,none],final⟩ := rfl
  have tail : Returns p r.policy 2 ⟨q,1,s⟩ m true #[none] final :=
    ⟨_,(step (h.site 1) drop).trans (ret (h.site 2)),rfl⟩
  have run : Returns p r.policy (12+7*r.value.unread.length+1+2) ⟨q,0,pair r.cap r.value⟩ r.mem true #[none] final :=
    c.call (h.site 0) rfl (c.cert.executes r) (by change 2 ≤ 2; decide) rfl tail
  dsimp only [discardAll,Adapter.Call.runs]
  rw [frame,entry_vacant_locals h.vacant]
  exact run.extend (by omega)

def discard? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation discardAll p q) := do
  let worker ← Discards.read? p q
  return ⟨⟨15,7⟩,worker.executes⟩

end Vive.Core.Reference.Library.VectorDrain
