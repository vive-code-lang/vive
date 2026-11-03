import Vive.Core.Check.Effects
import Vive.Core.Reference.Primitive

/-! What successful return checking requires of formal arguments and ordinary locals. -/

namespace Vive.Core.Check.ReturnAdmission
open Reference

/-- Both loops advance one slot for each successful check. -/
private theorem visit {items : List α} {start stop : Nat} {body : α → Nat → Result (ForInStep Nat)}
    {duty : α → Nat → Prop}
    (checked : ∀ item i next, body item i = .ok next → next = .yield (i + 1) ∧ duty item i)
    (ran : forIn items start body = .ok stop) :
    stop = start + items.length ∧ ∀ j item, items[j]? = some item → duty item (start+j) := by
  induction items generalizing start with
  | nil =>
    simp only [List.forIn_nil] at ran
    cases ran
    simp
  | cons head rest ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨next, first, later⟩ := Result.bind_ok ran
    obtain ⟨same, headDuty⟩ := checked head start next first
    rw [same] at later
    obtain ⟨count, duties⟩ := ih later
    constructor
    · simp only [List.length_cons]; omega
    · intro j x atJ
      cases j with
      | zero =>
        have same : head = x := by simpa using atJ
        simpa [same] using headDuty
      | succ j =>
        have atJ' : rest[j]? = some x := by simpa using atJ
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using duties j x atJ'

private theorem checked_slots (d : Proc) (s : Live) (ok : Bool) (accepted : checkReturn d s ok = .ok ()) :
    (∀ (j : Nat) (arg : Slot), d.args[j]? = some arg → s[j]!.present = some (d.liveOnExit ok arg)) ∧
    (∀ (j : Nat) (slot : Slot), d.locals[j]? = some slot → slot.ty.isRegister = false → slot.byteSource.isSome = false →
      s[d.args.length + j]!.present = some false) := by
  unfold checkReturn at accepted
  obtain ⟨base, args, rest⟩ := Result.bind_ok accepted
  obtain ⟨finish, locals, _⟩ := Result.bind_ok rest
  have ⟨nArgs, formals⟩ := visit (duty := fun arg i => s[i]!.present = some (d.liveOnExit ok arg))
      (ran := args) (by
    intro arg i next ran
    obtain ⟨u, required, ran⟩ := Result.bind_ok ran
    have present : s[i]!.present = some (d.liveOnExit ok arg) := by
      by_cases known : s[i]!.present = some (d.liveOnExit ok arg)
      · exact known
      · change ((if s[i]!.present == some (d.liveOnExit ok arg) then pure () else throw _) : Result Unit) = .ok u at required
        simp [known] at required
    refine ⟨?_, present⟩
    cases root : arg.loanFrom with
    | none => simpa [root, bind, Except.bind, pure, Except.pure] using ran.symm
    | some name =>
      simp only [root] at ran
      obtain ⟨_,_,ran⟩ := Result.bind_ok ran
      obtain ⟨_,_,ran⟩ := Result.bind_ok ran
      split at ran
      · simp [bind, Except.bind, throw, MonadExceptOf.throw] at ran
      · simpa [bind, Except.bind, pure, Except.pure] using ran.symm)
  have ⟨_, duties⟩ := visit (duty := fun item i => item.ty.isRegister = false → item.byteSource.isSome = false → s[i]!.present = some false)
      (ran := locals) (by
    intro item i next ran
    by_cases skip : (item.ty.isRegister || item.byteSource.isSome) = true
    · simp [skip, bind, Except.bind, pure, Except.pure] at ran
      refine ⟨ran.symm, ?_⟩
      intro scalar lit
      simp [scalar,lit] at skip
    · simp only [if_neg skip] at ran
      obtain ⟨u, required, ran⟩ := Result.bind_ok ran
      refine ⟨?_, ?_⟩
      · simpa [bind, Except.bind, pure, Except.pure] using ran.symm
      · intro _ _
        by_cases known : s[i]!.present = some false
        · exact known
        · change ((if s[i]!.present == some false then pure () else throw _) : Result Unit) = .ok u at required
          simp [known] at required)
  constructor
  · simpa using formals
  · simpa [nArgs] using duties

/-- At either admitted return, every formal has the occupancy declared for that exit. -/
theorem formal_present {j : Nat} {arg : Slot} (d : Proc) (s : Live) (ok : Bool)
    (accepted : checkReturn d s ok = .ok ()) (formal : d.args[j]? = some arg) :
    s[j]!.present = some (d.liveOnExit ok arg) :=
  (checked_slots d s ok accepted).1 j arg formal

/-- A non-scalar local without a byte literal must be vacant at either admitted return. -/
theorem local_vacant {j : Nat} {slot : Slot} (d : Proc) (s : Live) (ok : Bool) (accepted : checkReturn d s ok = .ok ())
    (slotAt : d.locals[j]? = some slot) (owning : slot.ty.isRegister = false) (literal : slot.byteSource.isSome = false) :
    s[d.args.length + j]! = .vacant := by
  have absent := (checked_slots d s ok accepted).2 j slot slotAt owning literal
  cases state : s[d.args.length+j]! <;> simp [state, SlotState.present] at absent ⊢

end Vive.Core.Check.ReturnAdmission
