-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Iteration.Advance

namespace Vive.Compiler.Correspondence.Iteration
open Core Reference Frame Frame.Order

/-- Enrich an ordered history with the range marks observed at its
    instructions. The full primitive, provider and call observations
    remain in their original order. -/
inductive Records (r : Range) (p : Order.Program) (dec : Proc) (policy : RunPolicy) (start : Slots) :
    Nat → Slots → List Event → List Mark → Prop where
  | begin : Records r p dec policy start 0 start [] []
  | jump (prior : Records r p dec policy start pc s events marks) (site : p.read pc = some (.jump dst)) :
      Records r p dec policy start dst s events marks
  | action (prior : Records r p dec policy start pc s events marks)
      (site : p.read pc = some (.step op y n)) (ran : Performs p.graph dec policy s op sample ok t) :
      Records r p dec policy start (if ok then y else n) t (events ++ [sample])
        (marks ++ (r.mark pc s ok t).toList)
  | transfer (prior : Records r p dec policy start pc s events marks) (local_ : allowed p.script pc op)
      (ran : Performs p.graph dec policy s op sample ok t) :
      Records r p dec policy start pc t (events ++ [sample]) marks

theorem records_iff : (∃ marks, Records r p dec policy start pc slots events marks) ↔
    Order.Authored p dec policy start pc slots events := by
  constructor
  · rintro ⟨_,history⟩
    induction history with
    | begin => exact .start
    | jump _ site ih => exact .jump ih site
    | action _ site ran ih => exact .act ih site ran
    | transfer _ local_ ran ih => exact .localTransfer ih local_ ran
  · intro history
    induction history with
    | start => exact ⟨_,.begin⟩
    | jump _ site ih => obtain ⟨_,prior⟩ := ih; exact ⟨_,.jump prior site⟩
    | act _ site ran ih => obtain ⟨_,prior⟩ := ih; exact ⟨_,.action prior site ran⟩
    | localTransfer _ local_ ran ih => obtain ⟨_,prior⟩ := ih; exact ⟨_,.transfer prior local_ ran⟩

variable {r : Range} {p : Order.Program}

private theorem jump (path : r.reached p pc phase) (guard : r.control p pc phase)
    (site : p.read pc = some (.jump dest)) : r.reached p dest (r.at dest phase) := by
  have next : r.edges p (pc,phase) = .ok [(dest,r.at dest phase)] := by simp [Range.edges,guard,site,pure,Except.pure,bind,Except.bind]
  exact .step path next (List.mem_cons_self ..)

private theorem successor (path : r.reached p pc phase) (guard : r.control p pc phase)
    (site : p.read pc = some (.step op y n)) (step : Performs p.graph dec policy s op sample ok t) :
    r.reached p (if ok then y else n) (r.at (if ok then y else n) (r.after pc op ok phase)) := by
  let left := (y,r.at y (r.after pc op true phase))
  let right := (n,r.at n (r.after pc op false phase))
  have next : r.edges p (pc,phase) = .ok (if Alignment.refusal p.graph p.graph op then [left,right] else [left]) := by
    simp [Range.edges,guard,site,left,right,pure,Except.pure,bind,Except.bind]
  apply Analysis.Reachable.Reach.step path next
  cases ok
  · simp [step.enabled rfl,right]
  · split <;> simp [left]

private theorem arrive (held : r.tracks phase s cursor) : r.tracks (r.at dst phase) s cursor := by
  unfold Range.at
  split
  · trivial
  · exact held

private theorem progress (proof : Valid r p start.size) (history : Records r p dec policy start pc slots events marks) :
    slots.size = start.size ∧ ∃ phase cursor, r.reached p pc phase ∧
      Chain .outside marks cursor ∧ r.tracks phase slots cursor := by
  induction history with
  | begin => exact ⟨rfl,.outside,.outside,.root (by simp),.nil,trivial⟩
  | jump _ site ih =>
    obtain ⟨width,phase,cur,path,sequence,holds⟩ := ih
    exact ⟨width,_,cur,jump path (proof.control _ _ path) site,sequence,arrive holds⟩
  | action _ site ran ih =>
    obtain ⟨width,_,_,path,sequence,holds⟩ := ih
    obtain ⟨cur,trace,state⟩ := proof.step path site width ran holds
    exact ⟨(size ran).trans width,_,cur,successor path (proof.control _ _ path) site ran,
      sequence.append trace,arrive state⟩
  | transfer _ local_ ran ih =>
    obtain ⟨width,phase,cur,path,sequence,holds⟩ := ih
    obtain ⟨_,_,_,_,_,_,idx,bound⟩ := proof.reserved
    have kept := Bool.and_eq_true_iff.mpr ⟨privateWord.stable idx local_,privateWord.stable bound local_⟩
    exact ⟨(size ran).trans width,phase,cur,path,sequence,r.tracks_stable holds ran kept⟩

/-- Every marked source history is a legal series of range activations.
    Apply `Chain.ordered` to an interrupted activation or `Chain.exactly`
    to one that reaches its false guard. -/
theorem Valid.follows (proof : Valid r p start.size) (history : Records r p dec policy start pc slots events marks) :
    ∃ cursor, Chain .outside marks cursor := by
  obtain ⟨_,_,cursor,_,trace,_⟩ := progress proof history
  exact ⟨cursor,trace⟩

/-- The same range marks describe the exact observations of a selected
    Reference worker. Slot allocation can change which register supplies
    an operand, and inserted local transfers appear in both histories. -/
theorem Valid.actual (proof : Valid r p q.decl.slots.length) (agreement : Order.Valid p q)
    (arity : start.size = q.decl.slots.length) (history : Order.Actual p.graph q policy start pc slots events) :
    ∃ i marks cursor, Order.Reached p q i pc ∧ Records r p q.decl policy start i slots events marks ∧
      Chain .outside marks cursor := by
  obtain ⟨i,paired,authored⟩ := agreement.prefix arity history
  obtain ⟨marks,records⟩ := (records_iff (r := r)).mpr authored
  rw [←arity] at proof
  obtain ⟨cur,trace⟩ := proof.follows records
  exact ⟨i,marks,cur,paired,records,trace⟩

/-- Project a completed execution, including foreign calls, through the
    ordered commands. A failing activation can retain a proper prefix. -/
theorem Valid.returned (proof : Valid r p q.decl.slots.length) (agreement : Order.Valid p q)
    (arity : args.size = q.decl.args.length)
    (run : Provider.Execution p.graph policy oracle (Machine.frame q args) [] m host
      (.returned ok slots) final state) :
    ∃ pc i events marks cursor, Order.Actual p.graph q policy (entrySlots q args) pc slots events ∧
      Records r p q.decl policy (entrySlots q args) i slots events marks ∧
      p.script.forms[i]? = some (.halt ok) ∧ Chain .outside marks cursor := by
  obtain ⟨pc,i,events,path,source,ret⟩ := agreement.returned arity run
  obtain ⟨marks,records⟩ := (records_iff (r := r)).mpr source
  have width : (entrySlots q args).size = q.decl.slots.length := by simp [entrySlots,Proc.slots,arity]
  rw [←width] at proof
  obtain ⟨cur,trace⟩ := proof.follows records
  exact ⟨pc,i,events,marks,cur,path,records,ret,trace⟩

end Vive.Compiler.Correspondence.Iteration
