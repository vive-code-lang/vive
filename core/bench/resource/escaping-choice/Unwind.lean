import Vive.Values.Disposal.ResourcePath
import Vive.Values.Reference.Machine

/-! A hidden choice can cross a fault only if every possible arm has a legal
    disposer. The selected arm alone participates in execution. These are
    proposed rules for inline choices, using the ordinary Core disposal checker. -/
namespace Vive.Values.EscapingChoice.Unwind

/-- A generic caller supplies disposal permission for these type parameters. -/
def Permitted (records : List Record) (available : List String) (t : Ty) : Prop :=
  ∃ required, t.dropParams records = some required ∧ ∀ name ∈ required, name ∈ available

def Admitted (records : List Record) (available : List String) (arms : List (String × Ty)) : Prop :=
  ∃ inferred, Disposal.requirements records arms = .ok inferred ∧
    ∀ name ∈ inferred, name ∈ available

/-- The same checker used for live locals at a fault accepts an arbitrary
    finite list of alternatives exactly when each arm can be disposed of. -/
theorem admitted_iff (records : List Record) (available : List String) (arms : List (String × Ty)) :
    Admitted records available arms ↔ ∀ arm ∈ arms, Permitted records available arm.2 := by
  constructor
  · rintro ⟨inferred,checked,allowed⟩ ⟨loc,t⟩ member
    obtain ⟨required,found,has⟩ := Disposal.requirements_sound checked member
    exact ⟨required,found,fun n hn => allowed n (has n hn)⟩
  · intro each
    induction arms with
    | nil => exact ⟨[],rfl,by simp⟩
    | cons arm rest ih =>
      obtain ⟨loc,t⟩ := arm
      obtain ⟨required,found,has⟩ := each (loc,t) (by simp)
      obtain ⟨later,checked,allow⟩ := ih (fun x hx => each x (List.mem_cons_of_mem _ hx))
      refine ⟨required ++ later,?_,?_⟩
      · simp [Disposal.requirements,found,checked]
      · intro n hn
        exact (List.mem_append.mp hn).elim (has n) (allow n)

/-- Matching refines the available alternatives. Conversely a hidden choice
    needs the permissions of both subtrees, regardless of their nesting. -/
theorem hidden_branches (records : List Record) (available : List String) (left right : List (String × Ty)) :
    Admitted records available (left ++ right) ↔
      Admitted records available left ∧ Admitted records available right := by
  simp only [admitted_iff,List.mem_append]
  constructor
  · intro all
    exact ⟨fun arm h => all arm (.inl h),fun arm h => all arm (.inr h)⟩
  · rintro ⟨l,r⟩ arm (h|h)
    · exact l arm h
    · exact r arm h

/-- A fault in the child releases its own active slot, then the saved caller's
    active slot. Both payloads use the ordinary Core recursive disposer. -/
theorem fault_unwinds_frames (child caller : CheckedProc) (childPC callerPC : Nat)
    (fault : child.code[childPC]? = some .fault) (inner outer : Reference.Value)
    (mem : Reference.Memory) :
    ∃ message, Reference.Machine.advance p policy ⟨child,childPC,#[some inner]⟩
      [⟨⟨caller,callerPC,#[some outer]⟩,[],[],0,0⟩] mem =
        .ok (.stop (.fault message) (Reference.release outer (Reference.release inner mem))) := by
  simp only [Reference.Machine.advance,fault]
  exact ⟨_,rfl⟩

end Vive.Values.EscapingChoice.Unwind

#print axioms Vive.Values.EscapingChoice.Unwind.admitted_iff
#print axioms Vive.Values.EscapingChoice.Unwind.hidden_branches
#print axioms Vive.Values.EscapingChoice.Unwind.fault_unwinds_frames

#print axioms Vive.Values.Disposal.checked_drop_slot
#print axioms Vive.Values.Disposal.checked_unwind_slot

#print axioms Vive.Values.Disposal.owned_resource_no_disposer
#print axioms Vive.Values.Disposal.checked_drop_no_owned_resource
#print axioms Vive.Values.Disposal.checked_unwind_no_owned_resource
