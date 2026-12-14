-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Into.View

/-! Empty release consumes a backing allocation with no live elements.
If unread elements remain the caller retains its exact cursor. -/
namespace Vive.C.Compaction.Into
variable {w : Worker} {t : Types} {s : State α} {c : Cursor α} {lookup : Lookup}

def counted (s : State α) (c : Cursor α) := (s.write tmp (.cursor c)).write count (.word c.count.toUInt64)
def retained (s : State α) (c : Cursor α) := (counted s c).write resident (.cursor c)
def released (s : State α) (c : Cursor α) := (counted s c).write backing (.buffer .empty)
def receipt (c : Cursor α) : Receipt := ⟨c.storage.base,c.storage.cap⟩

def dispose (s : State α) (c : Cursor α) : Exit α :=
  if c.count = 0 then ⟨true,released s c,6,[.release (receipt c)]⟩ else ⟨false,retained s c,5,[]⟩

private theorem loaded (s : State α) (c : Cursor α) : counted s c tmp = some (.cursor c) := by
  simp [counted,show tmp ≠ count by decide]

private theorem checked (f : Form w t .release) (ready : s resident = some (.cursor c))
    (rest : w.Completes lookup (if c.count.toUInt64 = 0 then "L3" else "L9") (counted s c) post) :
    w.Completes lookup w.entry s (post.after 3 []) := by
  have test := rest.zero (pc := "L2") f.fetch (State.here _)
  have at_ : (s.write tmp (.cursor c)).loadCursor tmp = some c := by simp [State.loadCursor,State.cursor,tmp]
  have measure := test.measure (pc := "L1") f.fetch at_
  rw [f.entry]
  exact measure.copy f.fetch ready

private theorem close (done : c.read = c.storage.len) :
    closeBlock.apply (counted s c) = some ("L4",(counted s c).write backing (.buffer c.close)) := by
  simp [closeBlock,Block.apply,Transfer.inputs,State.cursor,loaded,Block.run,
    Move.accepts,guard,NativeCall.apply,done,Reply.success,Transfer.write]

private theorem free (kept : c.kept = 0) (empty_ : c.read = c.storage.len) :
    (Operation.release backing).step ((counted s c).write backing (.buffer c.close)) "L5" "L6" =
      some (.go "L5" (released s c) [.release (receipt c)]) := by
  simp [Operation.step,Cursor.close,kept,empty_,released,receipt]

theorem Form.release (f : Form w t .release) (ready : s resident = some (.cursor c))
    (inside : c.read ≤ c.storage.len) (kept : c.kept = 0) (fit : c.count < 2^64) :
    w.Completes lookup w.entry s (dispose s c) := by
  let pc := if c.count.toUInt64 = 0 then "L3" else "L9"
  by_cases n : c.count = 0
  · have empty_ : c.read = c.storage.len := by unfold Cursor.count at n; omega
    let post := released s c
    have ret : w.Completes lookup "L5" post ⟨true,post,1,[]⟩ := .ret f.fetch
    have give := ret.test (pc := "L4") f.fetch (free (s := s) kept empty_)
    have stop : w.Completes lookup pc (counted s c) ⟨true,post,3,[.release (receipt c)]⟩ := by
      rw [show pc = "L3" by simp [pc,n]]
      exact give.transfer f.fetch (close empty_)
    rw [dispose,if_pos n]
    exact checked f ready stop
  · have nz : c.count.toUInt64 ≠ 0 := by
      intro eq
      have nat := word_eq fit
      rw [eq] at nat
      exact n nat.symm
    let post := retained s c
    have ret : w.Completes lookup "L10" post ⟨false,post,1,[]⟩ := .ret f.fetch
    have save : w.Completes lookup pc (counted s c) ⟨false,post,2,[]⟩ := by
      rw [show pc = "L9" by simp only [pc,if_neg nz]]
      exact ret.copy f.fetch (loaded s c)
    rw [dispose,if_neg n]
    exact checked f ready save

theorem dispose_slots (ready : s resident = some (.cursor c)) :
    (dispose s c).state resident = s resident ∧
      ∀ i, i ≠ tmp → i ≠ backing → i ≠ count → (dispose s c).state i = s i := by
  have away (i : Scalar.Place) (a : i ≠ tmp) (b : i ≠ backing) (d : i ≠ count) :
      (dispose s c).state i = s i := by
    unfold dispose
    split
    · simp [released,counted,a,b,d]
    · by_cases h : i = resident <;> simp [retained,h,counted,ready,a,d]
  exact ⟨away resident (by decide) (by decide) (by decide),away⟩

end Vive.C.Compaction.Into
