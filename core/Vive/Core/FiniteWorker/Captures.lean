import Vive.Core.IR.Program

/-! A finite-network adapter can account for an endpoint separately and then
    check that its other live inputs contain only data the adapter understands. -/
namespace Vive.Core.FiniteWorker.Captures

/-- A library chooses the sealed resource representations it can inspect.
    Ordinary records expose their actual instantiated fields, including fields
    behind owning stores. Opaque values and borrowed views cannot be inspected. -/
def contents (records : List Record) (transparent : Record → Bool) : Ty → Option (List Ty)
  | .boolean | .word | .octet | .fp _ | .owner => some []
  | .array _ t | .cell t | .buf t | .slots t | .compact t => some [t]
  | .named name args => do
    let r ← records.find? (·.name == name)
    guard (!r.isHostOwned && (!r.isResource || transparent r))
    return (r.fieldsAt args).map Field.ty
  | _ => none

/-- Spend one unit on each inspected type, even across sibling fields. An
    exhausted budget, including on a recursive layout, is inconclusive. -/
def inspect (children : Ty → Option (List Ty)) : Nat → List Ty → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | fuel+1, t :: rest => (children t).any fun ts => inspect children fuel (ts ++ rest)

/-- A finite field or element path leads from the captured type to a value
    whose representation the adapter does not account for. -/
inductive Hidden (children : Ty → Option (List Ty)) : Ty → Prop where
  | leaf (t : Ty) (closed : children t = none) : Hidden children t
  | child (members : children t = some ts) (present : x ∈ ts) (hidden : Hidden children x) :
      Hidden children t

theorem sealed_hidden (found : records.find? (·.name == name) = some r)
    (sealed : r.isResource = true) (closed : transparent r = false) :
    Hidden (contents records transparent) (.named name args) := by
  exact .leaf _ (by simp [contents, found, sealed, closed, guard])

theorem inspect_excludes_hidden (accepted : inspect children fuel pending = true)
    (member : t ∈ pending) : ¬ Hidden children t := by
  induction fuel generalizing pending t with
  | zero => cases pending <;> simp_all [inspect]
  | succ fuel ih =>
    cases pending with
    | nil => simp at member
    | cons first rest =>
      cases fields : children first with
      | none => simp [inspect, fields] at accepted
      | some ts =>
        simp [inspect, fields] at accepted
        rcases List.mem_cons.mp member with rfl | later
        · intro path
          cases path with
          | leaf _ closed => simp [fields] at closed
          | child members present hidden =>
            cases fields.symm.trans members
            exact ih accepted (List.mem_append_left _ present) hidden
        · exact ih accepted (List.mem_append_right _ later)

/-- Vacant output slots carry no incoming value. Check every occupied slot
    beyond the ports that the library has already bound. -/
def covered (children : Ty → Option (List Ty)) (fuel : Nat) (inputs : List Slot) : Bool :=
  inputs.all (fun s => !s.live || inspect children fuel [s.ty])

theorem covered_live (accepted : covered children fuel inputs = true)
    (member : s ∈ inputs) (live : s.live = true) : ¬ Hidden children s.ty := by
  have h := List.all_eq_true.mp accepted s member
  exact inspect_excludes_hidden (by simpa [live] using h) (List.mem_singleton_self _)

/-- Bind two named roles at their actual formal positions. Other live formals
    must have closed input shapes under this library's representation policy. -/
def twoPorts (sender receiver : Ty → Bool) (children : Ty → Option (List Ty)) (fuel : Nat) :
    List Slot → Bool
  | tx :: rx :: rest => tx.live && sender tx.ty && rx.live && receiver rx.ty && covered children fuel rest
  | _ => false

theorem twoPorts_extra (accepted : twoPorts sender receiver children fuel (tx :: rx :: rest) = true)
    (member : s ∈ rest) (live : s.live = true) : ¬ Hidden children s.ty := by
  exact covered_live (Bool.and_eq_true_iff.mp accepted).2 member live

end Vive.Core.FiniteWorker.Captures
