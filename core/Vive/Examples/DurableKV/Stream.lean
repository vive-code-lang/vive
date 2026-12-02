-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Examples.DurableKV.Loop

namespace Vive.Examples.DurableKV
open Core Reference Provider Requires
open Loop (write_at other)

def first : PlacePath := {indirect := true,fieldsRev := [0]}
def field (root : Option Value) := readPlace #[root] 0 first

private theorem field_eq (s : Slots) : readPlace s 0 first = field s[0]! := by
  unfold field readPlace
  change ((do let v ← liveAt s 0; _) >>= _) = ((do let v ← liveAt #[s[0]!] 0; _) >>= _)
  simp [liveAt,CallInventory.value_eq_join]

theorem borrow (run : runOp policy s m (.borrow dst 0 first) = .ok out) :
    ∃ v, field s[0]! = .ok v ∧ out.slots = s.set! dst (some (.reference v)) := by
  obtain ⟨v,read,rest⟩ := Result.bind_ok run
  cases rest
  exact ⟨v,(field_eq s).symm.trans read,rfl⟩

private theorem project (run : runOp policy s m (.scalar dst (.project 0 first)) = .ok out) :
    ∃ v, field s[0]! = .ok v ∧ out.slots = s.set! dst (some v) := by
  obtain ⟨_,made,rest⟩ := Result.bind_ok run
  obtain ⟨v,read,done⟩ := Result.bind_ok made
  cases done; cases rest
  exact ⟨v,(field_eq s).symm.trans read,rfl⟩

theorem untouched (run : runOp policy s m op = .ok out) (safe : Range.preservesSlot i op = true) :
    out.slots[i]! = s[i]! := by
  obtain ⟨_,writes,away⟩ := Range.preservesSlot_on_edge safe out.ok
  rw [CallInventory.value_eq_join,Range.reference_writes run writes i away,← CallInventory.value_eq_join]

def writePending (loop : String) : List Instr := [
  .step (.scalar 4 (.project 0 first)) 1 1,
  .step (.scalar 5 (.project 0 {indirect := true,fieldsRev := [1]})) 2 2,
  .step (.call loop [] [4,5,1,3] []) 3 5, .step (.pack 2 []) 4 4, .ret true, .ret false]

def syncWritten (sync : String) : List Instr := [
  .step (.drop 1) 1 1, .step (.scalar 4 (.project 0 first)) 2 2,
  .step (.call sync [] [4,3] []) 3 5, .step (.pack 2 []) 4 4, .ret true, .ret false]

def WrittenAll (w : NativeLeaf) (file : Option Value) (v : ByteView) (log : List Reply) :=
  ∃ fd, field file = .ok fd ∧ Chunks w fd v v.length log

def Synced (sync : NativeLeaf) (fd : Value) (log : List Reply) :=
  ∃ r, log = [r] ∧ r.leaf = sync ∧ r.ok = true ∧ r.args[0]! = some fd

namespace Stream

/-- The two wrappers read the same first field. A successful write
    also returns the unchanged stream reference to its caller. -/
def writing (writer : NativeLeaf) (file : Option Value) (v : ByteView) : Assertion := fun pc s log =>
  match pc with
  | 0 => 5 < s.size ∧ s[0]! = file ∧ s[1]! = some (.byteView v) ∧ log = []
  | 1 | 2 => s[0]! = file ∧ s[1]! = some (.byteView v) ∧ log = [] ∧
      ∃ fd, field file = .ok fd ∧ s[4]! = some fd
  | 3 | 4 => s[0]! = file ∧ WrittenAll writer file v log
  | _ => True

private theorem pending (loop : Body p name (writeLoop raw) 5) (provider : Binding p raw writer)
    (fits : v.length < 2^64) :
    Rules p policy (BoundedCount writer) (writing writer file v) 0 (writePending name) := by
  refine ⟨.op rfl ?_,.op rfl ?_,.call ?_,.op rfl ?_,.ret,.ret,trivial⟩
  · intro s log m out entry run
    obtain ⟨size,root,bytes,rfl⟩ := entry
    obtain ⟨fd,found,stored⟩ := project run
    rw [root] at found
    simp only [ite_self,stored]
    exact ⟨(other (by decide : 4 ≠ 0)).trans root,(other (by decide : 4 ≠ 1)).trans bytes,
      rfl,fd,found,write_at (by omega) _⟩
  · intro s log m out entry run
    obtain ⟨root,bytes,rfl,fd,found,placed⟩ := entry
    rw [ite_self]
    exact ⟨(untouched run rfl).trans root,(untouched run rfl).trans bytes,rfl,fd,found,
      (untouched run rfl).trans placed⟩
  · intro s log child status slots replies before found call good
    cases status
    · trivial
    obtain ⟨root,bytes,rfl,fd,read,actual⟩ := before
    have full := Loop.complete provider loop found call good (by simp [gather])
      ((gather_at s [4,5,1,3] rfl).trans actual) ((gather_at s [4,5,1,3] rfl).trans bytes) fits
    exact ⟨(putBack_other s slots [4,5,1,3] (i := 0) (by decide)).trans root,fd,read,full⟩
  · intro _ _ _ _ h run
    rw [ite_self]
    exact ⟨(untouched run rfl).trans h.1,h.2⟩

theorem written (b : Body p name (writePending full) 2) (loop : Body p full (writeLoop raw) 5)
    (provider : Binding p raw w) (site : p.findProc? name = some q)
    (call : Returned p policy q args true slots log) (good : ∀ r ∈ log, BoundedCount w r)
    (size : args.size = 4) (packet : args[1]! = some (.byteView view)) (fits : view.length < 2^64) :
    slots[0]! = args[0]! ∧ WrittenAll w args[0]! view log := by
  have initial : writing w args[0]! view 0 (entrySlots b.proc args) [] := by
    have space := b.space
    exact ⟨by simp [entrySlots,size]; omega,entry_at _ _ (by omega),(entry_at _ _ (by omega)).trans packet,rfl⟩
  exact b.apply site call good (pending loop provider fits) initial (pc := 4) rfl

def syncing (sync : NativeLeaf) (fd : Value) : Assertion := fun pc s log =>
  match pc with
  | 0 | 1 => 4 < s.size ∧ field s[0]! = .ok fd ∧ log = []
  | 2 => s[4]! = some fd ∧ log = []
  | 3 | 4 => Synced sync fd log
  | _ => True

private theorem synchronize (provider : Binding p raw sy) :
    Rules p policy condition (syncing sy fd) 0 (syncWritten raw) := by
  refine ⟨.op rfl ?_,.op rfl ?_,.call ?_,.op rfl ?_,.ret,.ret,trivial⟩
  · intro s log m out h run
    rw [ite_self]
    exact ⟨by rw [Reference.run_size run]; exact h.1,by rw [untouched (i := 0) run rfl]; exact h.2.1,h.2.2⟩
  · intro s log m out h run
    obtain ⟨_,read,frame⟩ := project run
    cases h.2.1.symm.trans read
    rw [ite_self,frame]
    exact ⟨write_at h.1 _,h.2.2⟩
  · intro s log child status slots replies h found call _
    cases status
    · trivial
    obtain ⟨rfl,_⟩ := provider.reply found call
    obtain ⟨actual,rfl⟩ := h
    exact ⟨_,rfl,rfl,rfl,(gather_at s [4,3] rfl).trans actual⟩
  · intro _ _ _ _ h _
    rw [ite_self]
    exact h

theorem synced (b : Body p name (syncWritten raw) 1) (provider : Binding p raw sy)
    (site : p.findProc? name = some q) (call : Returned p policy q args true slots log)
    (size : args.size = 4) (read : field args[0]! = .ok fd) : Synced sy fd log := by
  have initial : syncing sy fd 0 (entrySlots b.proc args) [] := by
    have space := b.space
    exact ⟨by simp [entrySlots,size]; omega,by rw [entry_at _ _ (by omega)]; exact read,rfl⟩
  exact b.apply site call (condition := fun _ => True) (by simp) (synchronize provider) initial (pc := 4) rfl

end Stream
end Vive.Examples.DurableKV
