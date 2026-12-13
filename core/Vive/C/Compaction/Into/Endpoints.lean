-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Into.Reader
import Vive.C.Compaction.Worker.Actions

/-! Front and back access leave the backing cells in place. Success
updates the cursor's range and writes the selected item. On exhaustion
the result pointer keeps its incoming value. -/
namespace Vive.C.Compaction.Into
variable {w : Worker} {t : Types} {s : State α} {c : Cursor α} {lookup : Lookup}

abbrev loaded (s : State α) (c : Cursor α) := s.write tmp (.cursor c)
def started (s : State α) (b : Buffer α) := (loaded s (b.openAt 0)).write initial (.cursor (b.openAt 0))
def delivered (direct : Bool) (s : State α) (c : Cursor α) (x : Local α) :=
  if direct then (s.write resident (.cursor c)).write dst x
  else ((loaded s c).write dst x).write resident (.cursor c)
def returned (direct : Bool) (s : State α) (c : Cursor α) :=
  if direct then s else (loaded s c).write resident (.cursor c)
def positionAt (c : Cursor α) (back : Bool) := if back then c.storage.len-1 else c.read
def advanced (c : Cursor α) (back : Bool) := if back then c.retreat else c.advance

theorem delivered_places (direct : Bool) (s : State α) (c : Cursor α) (v : Local α) :
    delivered direct s c v resident = some (.cursor c) ∧ delivered direct s c v dst = some v ∧
      ∀ i, i ≠ tmp → i ≠ dst → i ≠ resident → delivered direct s c v i = s i := by
  have ne : resident ≠ dst := by decide
  cases direct <;> simp only [delivered,Bool.false_eq_true,↓reduceIte,State.here,State.away _ ne,
    State.away _ ne.symm,true_and]
  all_goals intro i a b d; simp [loaded,a,b,d]

theorem returned_places (direct : Bool) (ready : s resident = some (.cursor c)) (ne : i ≠ tmp) :
    returned direct s c i = s i := by
  cases direct
  · by_cases h : i = resident <;> simp [returned,loaded,h,ready,ne]
  · rfl

private theorem begin_apply (ready : s src = some (.buffer b)) :
    beginBlock.apply s = some ("L1",loaded s (b.openAt 0)) := by
  simp [beginBlock,zero,Block.apply,Transfer.inputs,position,ready,Block.run,Move.accepts,guard,NativeCall.apply,
    Reply.success,Transfer.write]

theorem Form.start (f : Form w t .begin_) (ready : s src = some (.buffer b)) :
    w.Completes lookup w.entry s ⟨true,started s b,3,[]⟩ := by
  have ret : w.Completes lookup "L2" (started s b) ⟨true,started s b,1,[]⟩ := .ret f.fetch
  have store := ret.copy (pc := "L1") f.fetch (State.here _)
  rw [f.entry]
  exact store.transfer f.fetch (begin_apply ready)

private theorem stored (x : Local α) : ((loaded s c).write dst x) tmp = some (.cursor c) := by
  simp [loaded,tmp,dst]

private theorem take_apply {home : Scalar.Place} (ready : s home = some (.cursor c))
    (lt : c.read < c.storage.len) (room : c.storage.len ≤ c.storage.cap)
    (cell : c.storage.data (positionAt c back) = some x) :
    (takeBlock t back home).apply s = some ("L2",(s.write home (.cursor (advanced c back))).write dst (.item x)) := by
  have front : c.read < c.storage.cap := by omega
  have last : c.storage.len-1 < c.storage.cap := by omega
  cases back <;> simp only [positionAt,Bool.false_eq_true,↓reduceIte] at cell
  all_goals simp [takeBlock,Block.apply,Transfer.inputs,State.cursor,ready,Block.run,Move.accepts,guard,
    NativeCall.apply,Buffer.load,lt,front,last,cell,Reply.success,Transfer.write,advanced]

private theorem Form.atStep (f : Form w t (.take back)) (layout : w.locals.isEmpty = direct) :
    w.fetch label = (blocks t (.take back) direct).lookup label := by rw [f.fetch,layout]

theorem Form.take (f : Form w t (.take back)) (ready : s resident = some (.cursor c))
    (lt : c.read < c.storage.len) (room : c.storage.len ≤ c.storage.cap)
    (cell : c.storage.data (positionAt c back) = some x) :
    w.Completes lookup w.entry s ⟨true,delivered w.locals.isEmpty s (advanced c back) (.item x),4,[]⟩ := by
  let moved := advanced c back
  rw [f.entry]
  cases layout : w.locals.isEmpty
  · let post := delivered false s moved (.item x)
    have ret : w.Completes lookup "L3" post ⟨true,post,1,[]⟩ := .ret (f.atStep layout)
    have save := ret.copy (pc:="L2") (f.atStep layout) (stored (s:=s) (c:=moved) (.item x))
    have run_ := take_apply (t:=t) (s:=loaded s c) (home:=tmp) (State.here _) lt room cell
    simp only [loaded,State.overwrite] at run_
    have step := save.transfer (pc:="L1") (f.atStep layout) run_
    exact step.copy (f.atStep layout) ready
  · let post := delivered true s moved (.item x)
    have ret : w.Completes lookup "L3" post ⟨true,post,1,[]⟩ := .ret (f.atStep layout)
    have save := ret.jump (pc:="L2") (f.atStep layout)
    have step := save.transfer (pc:="L1") (f.atStep layout) (take_apply ready lt room cell)
    exact step.jump (f.atStep layout)

private theorem empty_apply {home : Scalar.Place} (ready : s home = some (.cursor c)) (done : c.read = c.storage.len) :
    (takeBlock t back home).apply s = some ("L4",s) := by
  cases back <;> simp [takeBlock,Block.apply,Transfer.inputs,State.cursor,ready,Block.run,
    Move.accepts,guard,NativeCall.apply,done,Reply.success,Transfer.write]

theorem Form.exhausted (f : Form w t (.take back)) (ready : s resident = some (.cursor c))
    (done : c.read = c.storage.len) :
    w.Completes lookup w.entry s ⟨false,returned w.locals.isEmpty s c,4,[]⟩ := by
  rw [f.entry]
  cases layout : w.locals.isEmpty
  · let post := returned false s c
    have ret : w.Completes lookup "L5" post ⟨false,post,1,[]⟩ := .ret (f.atStep layout)
    have save := ret.copy (pc:="L4") (f.atStep layout) (State.here _)
    have step := save.transfer (pc:="L1") (f.atStep layout) (empty_apply (State.here _) done)
    exact step.copy (f.atStep layout) ready
  · have ret : w.Completes lookup "L5" s ⟨false,s,1,[]⟩ := .ret (f.atStep layout)
    have save := ret.jump (pc:="L4") (f.atStep layout)
    have step := save.transfer (pc:="L1") (f.atStep layout) (empty_apply ready done)
    exact step.jump (f.atStep layout)

end Vive.C.Compaction.Into
