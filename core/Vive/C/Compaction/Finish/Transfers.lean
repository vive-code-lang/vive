-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Finish.Reader
import Vive.C.Compaction.Finish.Contents

/-! One transfer through the declared C parameter or local object. -/
namespace Vive.C.Compaction.Finish.Plan
variable {p : Plan} {s : State α}

def saved (p : Plan) (s : State α) (c : Cursor α) (x : α) :=
  (s.write p.cursor (.cursor c.advance)).write p.element (.item x)

def carried (p : Plan) (s : State α) (c : Cursor α) (x : α) :=
  (p.saved s c x).write p.cursor (.cursor (c.advance.keep x))

theorem open_close (live : s.cursor p.cursor = some c) :
    p.close.apply s =
      if c.kept = c.read ∨ c.read = c.storage.len then
        some ("L4",s.write p.output (.buffer c.close))
      else some ("L1",s) := by
  simp only [close,Block.apply,Transfer.inputs,live]
  by_cases test : c.kept = c.read ∨ c.read = c.storage.len <;>
    simp [Block.run,Move.accepts,guard,NativeCall.apply,test,Reply.success,Transfer.write]

theorem stop (live : s.cursor p.cursor = some c) :
    p.exhausted.apply s = some ("L4",s.write p.output (.buffer c.finish)) := by
  simp only [exhausted,Block.apply,Transfer.inputs,live]
  rfl

theorem empty (live : s.cursor p.cursor = some c) (done : c.read = c.storage.len) :
    p.next.apply s = some ("L3",s) := by
  simp only [next,Block.apply,Transfer.inputs,live]
  simp [Block.run,Move.accepts,guard,NativeCall.apply,done,Reply.success,Transfer.write]

theorem take (live : s.cursor p.cursor = some c) (lt : c.read < c.storage.len)
    (room : c.storage.len ≤ c.storage.cap) (cell : c.storage.data c.read = some x) :
    p.next.apply s = some ("L2",p.saved s c x) := by
  simp only [next,Block.apply,Transfer.inputs,live]
  simp [Block.run,Move.accepts,guard,NativeCall.apply,lt,Buffer.load,Nat.lt_of_lt_of_le lt room,cell,
    Reply.success,Transfer.write,saved]

theorem save (inside : c.kept < c.storage.cap) :
    p.keep.apply (p.saved s c x) = some ("L1",p.carried s c x) := by
  have found : (p.saved s c x).cursor p.cursor = some c.advance := by
    have ne : p.cursor ≠ p.element := by intro bad; cases bad
    simp [State.cursor,saved,ne]
  have value : p.saved s c x p.element = some (.item x) := State.here _
  simp only [keep,Block.apply,Transfer.inputs,value,found]
  have ok : c.advance.kept < c.advance.storage.cap := inside
  simp [Block.run,Move.accepts,guard,NativeCall.apply,ok,Reply.success,Transfer.write,carried]

end Vive.C.Compaction.Finish.Plan
