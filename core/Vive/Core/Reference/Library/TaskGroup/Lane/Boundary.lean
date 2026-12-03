-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Lane.Fill

/-! A task lane either returns with its three public arguments or
    fills its reserved result and restarts. Check that the private
    frame is vacant at each boundary using the selected slot layout. -/
namespace Vive.Core.Reference.Library.TaskGroup.Lane

open Dialogue (Ending Env Cells Plan site Then)
open Machine (frame Stop)
open Provider (Execution)

def front [Inhabited α] (s : Array α) := #[s[0]!,s[1]!,s[2]!]

def finish (p : Checked) (q : CheckedProc) : Ending := fun policy oracle reached m h result mem k =>
  match reached with
  | .returned true s => result = .returned true (entrySlots q s) ∧ mem = m ∧ k = h
  | .returned false s =>
    ∃ pool ticket val, selects s[3]! s[4]! s[5]! pool ticket val ∧
      Execution p policy oracle (frame q (front s)) [] (settle m pool ticket val) h result mem k
  | .fault _ => False

private def returned (s : Cells) (n : Nat) := Adapter.Template.enter (front s) n

private def vacate (s : Cells) (i j : Nat) := (s.set! i .vacant).set! j .vacant

private def packet (s : Cells) (v i j : Nat) :=
  let t := vacate s i j
  #[t[0]!,t[1]!,t[2]!,s[v]!,s[i]!,s[j]!]

private def Starts (q : CheckedProc) (pc : Nat) := pc = 0 ∨ q.code[pc]? = some (.jump 0)

private def starts? (q : CheckedProc) (pc : Nat) : Option (PLift (Starts q pc)) :=
  if h : pc = 0 then some ⟨.inl h⟩ else
  match h : q.code[pc]? with
  | some (.jump 0) => some ⟨.inr h⟩
  | _ => none

private theorem jump (h : Starts q pc) :
    Execution p policy oracle ⟨q,pc,s⟩ [] m state result mem k ↔
      Execution p policy oracle ⟨q,0,s⟩ [] m state result mem k := by
  rcases h with rfl | back
  · rfl
  have pass : Machine.advance p policy ⟨q,pc,s⟩ [] m = .ok (.next ⟨q,0,s⟩ [] m) := by
    simp [Machine.advance,back,pure,Except.pure]
  exact Execution.after pass

private theorem initial (e : Env) {s : Cells} (vacant : VacantLocals q n) (eq : s = returned s n) :
    e.slots s = entrySlots q (e.slots (front s)) :=
  (congrArg e.slots eq).trans ((Dialogue.world e).enter _ vacant)

private def exit (end_ : q.code[pc]? = some (.ret true)) (vacant : VacantLocals q n)
    (same : s = returned s n) : Plan p q pc s [] (finish p q) where
  script := .done true (front s)
  follows := by
    intro σ oracle e h stop mem final _
    have ran : Machine.advance p e.policy (site q pc s e) (e.stack []) e.mem = .ok (.stop (.returned true (e.slots s)) e.mem) := by
      simp [Machine.advance,site,Adapter.site,end_,Dialogue.Env.stack,pure,Except.pure]
    rw [Then.done,Execution.after ran,initial e vacant same]
    rfl

private theorem payload (e : Env) {s : Cells} (v i j : Nat) :
    let t := e.slots (packet s v i j)
    t[3]! = (e.slots s)[v]! ∧ t[4]! = (e.slots s)[i]! ∧ t[5]! = (e.slots s)[j]! := by
  simp only [Dialogue.Env.slots,Adapter.Env.read]
  exact ⟨rfl,rfl,rfl⟩

private theorem restored (e : Env) (vacant : VacantLocals q n) {s : Cells}
    (same : vacate s i j = returned (vacate s i j) n) :
    ((e.slots s).set! i none).set! j none = entrySlots q (front (e.slots (packet s v i j))) := by
  have eq := initial e vacant same
  have state : e.slots (vacate s i j) = ((e.slots s).set! i none).set! j none := by
    simp only [vacate,Dialogue.Env.slots,Adapter.Env.put]; rfl
  rw [←state,eq]
  rfl

private def restart (here : q.code[pc]? = some (.step (.destination (.fill v i j)) y z))
    (back : Starts q y) (vacant : VacantLocals q n)
    (same : vacate s i j = returned (vacate s i j) n) : Plan p q pc s [] (finish p q) where
  script := .done false (packet s v i j)
  follows := by
    intro σ oracle e h stop mem k _
    rw [Then.done]
    change Execution p _ _ ⟨q,pc,e.slots s⟩ [] _ _ _ _ _ ↔ _
    rw [fill (f := ⟨q,pc,e.slots s⟩) here]
    obtain ⟨a,b,c⟩ := payload (s := s) e v i j
    simp only [finish,a,b,c,jump back,restored (v := v) e vacant same,frame]

def boundary (p : Checked) (q : CheckedProc) : Dialogue.Local p q (finish p q) := fun pc s stack =>
  match stack with
  | _::_ => none
  | [] =>
    let n := q.decl.locals.length
    match loc : q.code[pc]? with
    | some (.ret true) =>
      if h : VacantLocals q n ∧ s = returned s n then some (exit loc h.1 h.2) else none
    | some (.step (.destination (.fill _ i j)) y _) => do
      let back ← starts? q y
      let after := vacate s i j
      if h : VacantLocals q n ∧ after = returned after n then some (restart loc back.down h.1 h.2) else none
    | _ => none

end Vive.Core.Reference.Library.TaskGroup.Lane
