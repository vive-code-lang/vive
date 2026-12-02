-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Examples.DurableKV.Stream

namespace Vive.Examples.DurableKV
open Core Reference Provider Requires

def journalCommit (pending sync : String) : List Instr := [
  .step (.borrow 3 0 first) 1 1,
  .step (.call pending [] [3,1,4,5] []) 2 7, .step (.call sync [] [3,4,6,5] []) 3 9,
  .step (.pack 2 [6]) 4 4, .jump 11, .ret true, .ret false,
  .step (.endLoans [3]) 8 8, .jump 6, .step (.endLoans [3]) 10 10, .jump 6,
  .step (.endLoans [3]) 12 12, .jump 5]

/-- Resolve actual linked targets, including private generated names.
    The proof is conditional on these specific checked control flows. -/
structure Journal (p : Checked) (name : String) (writer sync : NativeLeaf) where
  pending : String
  issue : String
  full : String
  writeRaw : String
  syncRaw : String
  commit : Body p name (journalCommit pending issue) 4
  write : Body p pending (writePending full) 2
  flush : Body p issue (syncWritten syncRaw) 1
  loop : Body p full (writeLoop writeRaw) 5
  writeLeaf : Binding p writeRaw writer
  syncLeaf : Binding p syncRaw sync

private def target? (p : Checked) (name : String) (pc : Nat) : Option String := do
  let proc ← p.findProc? name
  let some (.step (.call target ..) ..) := proc.code[pc]? | none
  return target

def journal? [DecidableEq Instr] (p : Checked) (name writer sync : String) :
    Option (Journal p name (.external writer) (.external sync)) := do
  let pending ← target? p name 1
  let issue ← target? p name 2
  let full ← target? p pending 2
  let writeRaw ← target? p full 5
  let syncRaw ← target? p issue 2
  return ⟨pending,issue,full,writeRaw,syncRaw,
    ← body? p name _ 4, ← body? p pending _ 2, ← body? p issue _ 1, ← body? p full _ 5,
    ← external? p writeRaw writer, ← external? p syncRaw sync⟩

/-- The successful sync of the stored descriptor is the final reply,
    immediately after positive, consecutive writes of the entire packet. -/
def Committed (writer sync : NativeLeaf) (store : Option Value) (view : ByteView) (log : List Reply) :=
  ∃ file fd writes last, field store = .ok file ∧ field (some (.reference file)) = .ok fd ∧
    Chunks writer fd view view.length writes ∧ Synced sync fd last ∧ log = writes ++ last

namespace Journal

def invariant (w sy : NativeLeaf) (store : Option Value) (v : ByteView) : Assertion := fun pc s log =>
  match pc with
  | 0 => 3 < s.size ∧ s[0]! = store ∧ s[1]! = some (.byteView v) ∧ log = []
  | 1 => 3 < s.size ∧ s[0]! = store ∧ s[1]! = some (.byteView v) ∧ log = [] ∧
      ∃ file, field store = .ok file ∧ s[3]! = some (.reference file)
  | 2 => s[0]! = store ∧ ∃ file, field store = .ok file ∧ s[3]! = some (.reference file) ∧
      WrittenAll w (some (.reference file)) v log
  | 3 | 4 | 5 | 11 | 12 => s[0]! = store ∧ Committed w sy store v log
  | _ => True

private theorem rules (j : Journal p name w sy) (fits : v.length < 2^64) :
    Rules p policy (BoundedCount w) (invariant w sy store v) 0 (journalCommit j.pending j.issue) := by
  refine ⟨.op rfl ?_,.call ?_,.call ?_,.op rfl ?_,.jump (fun _ _ h => h),.ret,.ret,
    .op rfl (by intros; split <;> trivial),.jump (by intros; trivial),
    .op rfl (by intros; split <;> trivial),.jump (by intros; trivial),
    .op rfl ?_,.jump (fun _ _ h => h),trivial⟩
  · intro s log m out initial run
    obtain ⟨size,root,view,rfl⟩ := initial
    obtain ⟨x,read,frame⟩ := borrow run
    rw [root] at read
    rw [ite_self,frame]
    exact ⟨by simpa,(Loop.other (by decide : 3 ≠ 0)).trans root,(Loop.other (by decide : 3 ≠ 1)).trans view,
      rfl,x,read,Loop.write_at size _⟩
  · intro s log child status slots replies initial found call valid
    cases status
    · trivial
    obtain ⟨size,root,view,rfl,file,read,shared⟩ := initial
    let xs := [3,1,4,5]
    have input : (gather s xs)[0]! = some (.reference file) := (gather_at s xs rfl).trans shared
    obtain ⟨same,done⟩ := Stream.written j.write j.loop j.writeLeaf found call valid (by simp [gather])
      ((gather_at s xs rfl).trans view) fits
    rw [input] at same done
    exact ⟨(putBack_other s slots xs (i := 0) (by simp [xs])).trans root,file,read,
      (putBack_at s slots xs (j := 0) rfl (by simp [xs]) size).trans same,done⟩
  · intro s log child status slots replies initial found call _
    cases status
    · trivial
    obtain ⟨root,file,read,shared,fd,key,written⟩ := initial
    let xs := [3,4,6,5]
    have input : field (gather s xs)[0]! = .ok fd := by rw [gather_at (i := 3) s xs rfl,shared]; exact key
    have last := Stream.synced j.flush j.syncLeaf found call (by simp [gather]) input
    exact ⟨(putBack_other s slots xs (i := 0) (by simp [xs])).trans root,file,fd,_,_,read,key,written,last,rfl⟩
  all_goals
    intro s log m out h run
    rw [ite_self]
    exact ⟨(untouched run rfl).trans h.1,h.2⟩

theorem successful (j : Journal p name w sy) (found : p.findProc? name = some q)
    (result : Returned p policy q args true slots log) (reports : ∀ r ∈ log, BoundedCount w r)
    (size : args.size = 3) (packet : args[1]! = some (.byteView v)) (fits : v.length < 2^64) :
    slots[0]! = args[0]! ∧ Committed w sy args[0]! v log := by
  have initial : invariant w sy args[0]! v 0 (entrySlots j.commit.proc args) [] := by
    have space := j.commit.space
    exact ⟨by simp [entrySlots,size]; omega,entry_at _ _ (by omega),(entry_at _ _ (by omega)).trans packet,rfl⟩
  exact j.commit.apply found result reports (rules j fits) initial (pc := 5) rfl

end Journal
end Vive.Examples.DurableKV
