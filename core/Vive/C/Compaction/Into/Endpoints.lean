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
def delivered (s : State α) (c : Cursor α) (x : Local α) := ((loaded s c).write dst x).write resident (.cursor c)
def returned (s : State α) (c : Cursor α) := (loaded s c).write resident (.cursor c)
def positionAt (c : Cursor α) (back : Bool) := if back then c.storage.len-1 else c.read
def advanced (c : Cursor α) (back : Bool) := if back then c.retreat else c.advance

theorem delivered_places (s : State α) (c : Cursor α) (v : Local α) :
    delivered s c v resident = some (.cursor c) ∧ delivered s c v dst = some v ∧
      ∀ i, i ≠ tmp → i ≠ dst → i ≠ resident → delivered s c v i = s i := by
  refine ⟨State.here _,?_,?_⟩
  · simp [delivered,dst,resident]
  · intro i a b d; simp [delivered,loaded,a,b,d]

theorem returned_places (ready : s resident = some (.cursor c)) (ne : i ≠ tmp) : returned s c i = s i := by
  by_cases h : i = resident <;> simp [returned,loaded,h,ready,ne]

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

theorem Form.length (f : Form w t .count) (ready : s resident = some (.cursor c)) :
    w.Completes lookup w.entry s ⟨true,delivered s c (.word c.count.toUInt64),4,[]⟩ := by
  let x := Local.word (α := α) c.count.toUInt64
  let post := delivered s c x
  have ret : w.Completes lookup "L3" post ⟨true,post,1,[]⟩ := .ret f.fetch
  have save := ret.copy (pc := "L2") f.fetch (stored (s := s) (c := c) x)
  have from_ : (loaded s c).loadCursor tmp = some c := by simp [State.loadCursor,State.cursor,tmp,loaded]
  have measure := save.measure (pc := "L1") f.fetch from_
  rw [f.entry]
  exact measure.copy f.fetch ready

private theorem take_apply (lt : c.read < c.storage.len) (room : c.storage.len ≤ c.storage.cap)
    (cell : c.storage.data (positionAt c back) = some x) :
    (takeBlock t back).apply (loaded s c) = some ("L2",(loaded s (advanced c back)).write dst (.item x)) := by
  have front : c.read < c.storage.cap := by omega
  have last : c.storage.len-1 < c.storage.cap := by omega
  cases back <;> simp only [positionAt,Bool.false_eq_true,↓reduceIte] at cell
  all_goals simp [takeBlock,Block.apply,Transfer.inputs,State.cursor,loaded,Block.run,Move.accepts,guard,
    NativeCall.apply,Buffer.load,lt,front,last,cell,Reply.success,Transfer.write,advanced]

theorem Form.take (f : Form w t (.take back)) (ready : s resident = some (.cursor c))
    (lt : c.read < c.storage.len) (room : c.storage.len ≤ c.storage.cap)
    (cell : c.storage.data (positionAt c back) = some x) :
    w.Completes lookup w.entry s ⟨true,delivered s (advanced c back) (.item x),4,[]⟩ := by
  let post := delivered s (advanced c back) (.item x)
  have ret : w.Completes lookup "L3" post ⟨true,post,1,[]⟩ := .ret f.fetch
  have save := ret.copy (pc := "L2") f.fetch (stored (s := s) (c := advanced c back) (.item x))
  have step := save.transfer (pc := "L1") f.fetch (take_apply lt room cell)
  rw [f.entry]
  exact step.copy f.fetch ready

private theorem empty_apply (done : c.read = c.storage.len) :
    (takeBlock t back).apply (loaded s c) = some ("L4",loaded s c) := by
  cases back <;> simp [takeBlock,Block.apply,Transfer.inputs,State.cursor,loaded,Block.run,
    Move.accepts,guard,NativeCall.apply,done,Reply.success,Transfer.write]

theorem Form.exhausted (f : Form w t (.take back)) (ready : s resident = some (.cursor c))
    (done : c.read = c.storage.len) :
    w.Completes lookup w.entry s ⟨false,returned s c,4,[]⟩ := by
  have ret : w.Completes lookup "L5" (returned s c) ⟨false,returned s c,1,[]⟩ := .ret f.fetch
  have save := ret.copy (pc := "L4") f.fetch (State.here _)
  have step := save.transfer (pc := "L1") f.fetch (empty_apply done)
  rw [f.entry]
  exact step.copy f.fetch ready

end Vive.C.Compaction.Into
