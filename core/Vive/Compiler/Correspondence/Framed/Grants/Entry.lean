-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Grants.Delivery
import Vive.Compiler.Correspondence.Framed.Windows.Prepare
import Vive.Core.Reference.WindowCall

/-! Each prepared formal receives the complete issued descriptor or
    the requested interval of that descriptor. Slice intervals are
    already selected by their local open before call preparation. -/
namespace Vive.Compiler.Correspondence.Framed.Grants
open Core Reference
variable {inv : Invocation} {p : Frame.Order.Program} {x : Bound plan inv p q e input}
  {actual : List Nat} {slots args returned : Slots} {seen : Windows.Prior}

def Bound.clip? (x : Bound plan inv p q e input) := match x.method with
  | some (.slice ..) | some (.view ..) => none
  | _ => x.window

theorem Bound.position (x : Bound plan inv p q e input) : inv.args[x.pos]? = some x.descriptor := by
  obtain ⟨_,_,_,_,hit⟩ := x.actual
  exact hit

theorem Bound.atPosition (x : Bound plan inv p q e input) :
    inv.windows.filter (·.position == x.pos) = (x.clip?.map (·.window x.pos)).toList := by
  have ok := x.form
  unfold accepts at ok
  unfold clip?
  split <;> simp_all

theorem Bound.clipped (h : x.clip? = some b) : x.window = some b ∧ b.window x.pos ∈ inv.windows := by
  have named := x.atPosition
  rw [h] at named
  constructor
  · unfold Bound.clip? at h
    split at h <;> first | contradiction | exact h
  · have take_ : b.window x.pos ∈ inv.windows.filter (·.position == x.pos) := by rw [named]; exact List.Mem.head _
    exact (List.mem_filter.mp take_).1

def Bound.Passed (x : Bound plan inv p q e input) (slots : Slots) (seen : Windows.Prior) (args : Slots) : Prop :=
  match x.clip? with
  | none => args[x.pos]? = some slots[x.descriptor]!
  | some b => ∃ (parent child : ByteView) (first count : UInt64), slots[x.descriptor]! = some (Reference.Value.byteView parent) ∧
      b.first.valueAt seen = Except.ok first ∧ b.count.valueAt seen = Except.ok count ∧
      parent.window first.toNat count.toNat = some child ∧ args[x.pos]? = some (some (Reference.Value.byteView child))

theorem Presented.passed (ok : Presented x policy start slots log seen)
    (prep : prepareCall slots inv.args inv.windows = .ok (some (args,parents))) : x.Passed slots seen args := by
  have index := x.position
  have bound := (List.getElem?_eq_some_iff.mp index).1
  have fits : x.pos < args.size := by rwa [prepare_size prep]
  unfold Bound.Passed
  split
  · rename_i miss
    have named := x.atPosition
    rw [miss] at named
    have plain : ∀ w ∈ inv.windows, w.position ≠ x.pos := by simpa using List.filter_eq_nil_iff.mp named
    rw [(prepare_plain prep plain).1,List.getElem?_toArray,List.getElem?_map,index]; rfl
  · rename_i b tag
    obtain ⟨same,used⟩ := Bound.clipped tag
    rcases prepare_exact inv.windows (preparedInputs prep x.suitable.2) x.suitable.1 with no|⟨vals,_,reply,all⟩
    · rw [prep] at no; cases no
    cases Option.some.inj (Except.ok.inj (reply.symm.trans prep))
    obtain ⟨v,child,source,target,i,n,at_,len,project⟩ := all _ used
    obtain ⟨first,count,_⟩ := ok.bounds _ same
    refine ⟨v,child,i,n,?_,first.2.2.2.2.symm.trans at_,count.2.2.2.2.symm.trans len,project,?_⟩
    · simpa [Bounds.window,index] using source
    · rw [Array.getElem?_eq_getElem fits,←getElem!_pos args _ fits]
      exact congrArg some target

theorem Presented.entry (ok : Presented x policy start slots log seen)
    (applied : inv.Applied ctx slots name_ ts actual ws)
    (ready : prepareCall slots actual ws = .ok (some (args,parents))) (callee : CheckedProc) :
    x.Passed slots seen (entrySlots callee args) := by
  have prep := applied.2.2.2.2.trans ready
  rw [←applied.2.2.1] at prep
  have use_ := ok.passed prep
  have fits : x.pos < args.size := by rw [prepare_size prep]; exact (List.getElem?_eq_some_iff.mp x.position).1
  unfold Bound.Passed at use_ ⊢
  cases c : x.clip? <;> simpa only [c,entrySlots,Array.getElem?_append_left fits] using use_

theorem Bound.restored {x : Bound plan inv p q e input} (clipped : x.clip? = some b)
    (applied : inv.Applied ctx slots name_ ts actual ws)
    (ready : prepareCall slots actual ws = .ok (some (args,parents))) (fit : args.size ≤ returned.size) :
    (restoreParents parents returned)[x.pos]! = slots[x.descriptor]! := by
  have prep := applied.2.2.2.2.trans ready
  rw [←applied.2.2.1] at prep
  have bounds : x.pos < args.size := by rw [prepare_size prep]; exact (List.getElem?_eq_some_iff.mp x.position).1
  exact restore_window prep (Bound.clipped clipped).2 x.position (Nat.lt_of_lt_of_le bounds fit)

end Vive.Compiler.Correspondence.Framed.Grants
