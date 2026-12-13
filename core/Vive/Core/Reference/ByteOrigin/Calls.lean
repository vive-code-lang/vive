-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Transfer

namespace Vive.Core.Reference.ByteOrigin
open Interleaving.Hosted (found)
variable {p : Checked} {q : CheckedProc} {s args params out : Slots} {ids live : List Nat} {r : Row} {i j k : Nat} {v : ByteView}

/-- For every descriptor found inside a prepared actual, the matching
    caller position contained its enclosing descriptor. A whole
    argument can contain descriptors nested in its payload. -/
theorem prepared [Measure] (sized : projected p q ids ws) (prep : prepareCall s ids ws = .ok (some (args,parents))) (has : Present args[j]! v) :
    ∃ i, ids[j]? = some i ∧ Derived s[i]! (span p q i v) (stride p q i) := by
  have bound : j < ids.length := by
    obtain ⟨_,at_,_⟩ := has
    exact (prepare_size prep) ▸ Ownership.inFrame at_
  have pos := getElem?_pos ids j bound
  refine ⟨_,pos,?_⟩
  rcases prepared_extent prep pos with ⟨_,whole⟩|⟨_,_,_,_,_,_,which,_⟩
  · rw [CallInventory.value_eq_join,whole] at has
    exact .sized has _
  · rw [CallInventory.value_eq_join,which] at has
    cases has.view
    have units w (member : w ∈ ws) (index : w.position = j) : w.stride ≤ stride p q ids[j] := by
      simpa [index,bound] using of_decide_eq_true (List.all_eq_true.mp sized w member)
    obtain ⟨parent,src,part⟩ := prepare_byte_view prep pos which units
    exact ⟨parent,Present.here src,part⟩

theorem Every.prepare [Measure] (h : Every p caller (scope p caller params live s) (roots r) s)
    (agree : aligned p caller q ids ws) (prep : prepareCall s ids ws = .ok (some (args,parents))) :
    Every p q (scope p caller params live s) (select r ids) args := by
  intro j v seen
  obtain ⟨i,at_,source⟩ := prepared (Bool.and_eq_true_iff.mp agree).1 prep seen
  simpa only [select,at_,Option.map_some',Option.getD_some,span,aligned_slot agree at_] using h.derived source

/-- Substitute a callee's declared results with their physical
    sources in its caller, composing two interval projections. -/
theorem Returned.installed [Measure] (inputs : Every p q (scope p caller params live s) (select r ids) args)
    (result : Returned p q args out) (at_ : j < q.decl.args.length) :
    SlotMap p q (scope p caller params live s) (outputs q r ids) out j := by
  intro v got
  obtain ⟨x,member,origin⟩ := result j at_ v got
  have translated : Permitted (scope p caller params live s) (substitute r ids x) (span p q j v) := by
    cases x with
    | arg k =>
      obtain ⟨ancestor,which,range⟩ := origin
      exact (inputs k ancestor which).then range
    | literal => exact ⟨.literal,by simp [substitute],origin⟩
    | held => exact ⟨.held,by simp [substitute],origin⟩
    | loan _ | unresolved => exact ⟨.unresolved,by simp [substitute],by trivial⟩
  exact translated.move (fun _ from_ => List.mem_flatMap.mpr ⟨x,member,from_⟩)

theorem call_arg (target : Machine.findProc p name = .ok q) (x : Label) (has : x ∈ roots r i) :
    x ∈ call p r name ids i := by
  simp only [call,found target]
  exact List.mem_append_left _ has

theorem call_output (target : Machine.findProc p name = .ok q) (actual : ids[j]? = some i)
    (x : Label) (has : x ∈ outputs q r ids j) : x ∈ call p r name ids i := by
  simp only [call,found target]
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨(i,j),List.mem_zipIdx_iff_getElem?.mpr actual,by simp [has]⟩

private theorem published (init : Slots) (set : α → Nat) (data : α → Option Value) (args : List α)
    (has : Present (args.foldl (fun (s : Slots) a => s.set! (set a) (data a)) init)[i]! v) :
    Present init[i]! v ∨ ∃ a ∈ args, set a = i ∧ Present (data a) v := by
  let motive (t : Slots) := Present t[i]! v → Present init[i]! v ∨ ∃ a ∈ args, set a = i ∧ Present (data a) v
  refine args.foldlRecOn (motive := motive) (fun (s : Slots) a => s.set! (set a) (data a)) (b := init) Or.inl ?_ has
  intro s prior x member seen
  rcases seen.set with ⟨eq,val⟩|⟨_,old⟩
  · exact .inr ⟨x,member,eq.symm,val⟩
  · exact prior old

theorem reinstalls (appeared : Present (restoreArgs s ids out)[i]! v) :
    Present s[i]! v ∨ ∃ j : Nat, ids[j]? = some i ∧ Present out[j]! v := by
  rcases published s Prod.fst (fun pair : Nat × Nat => out[pair.2]!) ids.zipIdx appeared with old | ⟨⟨_,j⟩,at_,rfl,h⟩
  · exact .inl old
  · exact .inr ⟨j,List.mem_zipIdx_iff_getElem?.mp at_,h⟩

private theorem resupplied (prep : prepareCall s ids ws = .ok (some (args,parents)))
    (seen : Present (restoreArgs (moveArgs s ids) ids (restoreParents parents out))[i]! v) :
    Present s[i]! v ∨ ∃ j : Nat, ids[j]? = some i ∧ Present out[j]! v := by
  rcases reinstalls seen with prior|⟨j,pos,selected⟩
  · exact .inl prior.moved.2
  rcases published out Prod.fst (fun pair : Nat × ByteView => some (.byteView pair.2)) parents selected with
    orig | ⟨⟨_,b⟩,captured,rfl,before⟩
  · exact .inr ⟨j,pos,orig⟩
  · have source := (prepare_projection prep (List.mem_zipIdx_iff_getElem?.mpr pos)).2 b captured
    rw [←source]; exact .inl before

theorem returns [Measure] (initial : Every p caller (scope p caller params live s) (roots r) s)
    (prep : prepareCall s ids ws = .ok (some (args,parents))) (target : Machine.findProc p name = .ok q)
    (agree : aligned p caller q ids ws) (result : Returned p q args out) (length : ids.length = q.decl.args.length) :
    Every p caller (scope p caller params live s) (call p r name ids) (restoreArgs (moveArgs s ids) ids (restoreParents parents out)) := by
  intro i v has
  rcases resupplied prep has with old|⟨j,pos,from_⟩
  · exact (initial i v old).move (call_arg target)
  · have bound := length ▸ (List.getElem?_eq_some_iff.mp pos).1
    have returned := (result.installed (initial.prepare agree prep) bound v from_).move (call_output target pos)
    simpa only [span, aligned_slot agree pos] using returned

end Vive.Core.Reference.ByteOrigin
