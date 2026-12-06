import Vive.Core.Requirements.Structural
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

private theorem checked_slots (d : Proc) (s : Live) (ok : Bool) (accepted : checkReturn d s ok records = .ok ()) :
    (∀ (j : Nat) (arg : Slot), d.args[j]? = some arg →
      s[j]!.present = some (d.liveOnExit ok arg) ∧ checkReturnOrigin d s ok j arg records = .ok ()) ∧
    (∀ (j : Nat) (slot : Slot), d.locals[j]? = some slot → slot.canForget = false → slot.byteSource.isSome = false →
      s[d.args.length + j]!.present = some false) := by
  unfold checkReturn at accepted
  obtain ⟨base, args, rest⟩ := Result.bind_ok accepted
  obtain ⟨finish, locals, _⟩ := Result.bind_ok rest
  have ⟨nArgs, formals⟩ := visit (duty := fun arg i =>
      s[i]!.present = some (d.liveOnExit ok arg) ∧ checkReturnOrigin d s ok i arg records = .ok ()) (ran := args) (by
    intro arg i next ran
    obtain ⟨_, required, ran⟩ := Result.bind_ok ran
    obtain ⟨_, origin, ran⟩ := Result.bind_ok ran
    exact ⟨(Except.ok.inj ran).symm, requireState_iff.mp required, origin⟩)
  have ⟨_, duties⟩ := visit (duty := fun item i => item.canForget = false → item.byteSource.isSome = false → s[i]!.present = some false)
      (ran := locals) (by
    intro item i next ran
    by_cases skip : (item.canForget || item.byteSource.isSome) = true
    · simp [skip, bind, Except.bind, pure, Except.pure] at ran
      refine ⟨ran.symm, ?_⟩
      intro scalar lit
      simp [scalar,lit] at skip
    · simp only [if_neg skip] at ran
      obtain ⟨_, required, ran⟩ := Result.bind_ok ran
      exact ⟨(Except.ok.inj ran).symm, fun _ _ => requireState_iff.mp required⟩)
  constructor
  · simpa using formals
  · simpa [nArgs] using duties

/-- At either admitted return, every formal has the occupancy declared for that exit. -/
theorem formal_present {j : Nat} {arg : Slot} (d : Proc) (s : Live) (ok : Bool)
    (accepted : checkReturn d s ok records = .ok ()) (formal : d.args[j]? = some arg) :
    s[j]!.present = some (d.liveOnExit ok arg) :=
  ((checked_slots d s ok accepted).1 j arg formal).1

/-- A non-scalar local without a byte literal must be vacant at either admitted return. -/
theorem local_vacant {j : Nat} {slot : Slot} (d : Proc) (s : Live) (ok : Bool) (accepted : checkReturn d s ok records = .ok ())
    (slotAt : d.locals[j]? = some slot) (owning : slot.canForget = false) (literal : slot.byteSource.isSome = false) :
    s[d.args.length + j]! = .vacant := by
  have absent := (checked_slots d s ok accepted).2 j slot slotAt owning literal
  cases state : s[d.args.length+j]! <;> simp [state, SlotState.present] at absent ⊢

private def shared (d : Proc) (j : Nat) := (slotAt d j).ty.isExclusiveView → (slotAt d j).origins.isNone

private theorem unshared {diagnostic : Nat → String} {items : List Nat}
    (ran : forIn items () (fun j _ => do
      if (slotAt d j).ty.isExclusiveView && (slotAt d j).origins.isSome then throw (diagnostic j)
      return ForInStep.yield ()) = (.ok () : Result Unit)) : ∀ j ∈ items, shared d j := by
  induction items with
  | nil => simp
  | cons j js ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨step,first,rest⟩ := Result.bind_ok ran
    split at first
    · contradiction
    rename_i valid
    cases first
    refine List.forall_mem_cons.mpr ⟨?_,ih rest⟩
    simpa [shared] using valid

/-- The published origin either matches the returned loan exactly
    or covers its transitive parents through a window. A returned
    window cannot still borrow an exclusive result. -/
theorem formal_origin {j : Nat} (d : Proc) (s : Live) (ok : Bool) (accepted : checkReturn d s ok records = .ok ())
    (formal : d.args[j]? = some arg) (named : arg.origins = some ns) (live_ : d.liveOnExit ok arg) :
    ∃ want, declaredLoan d ns = .ok want ∧ (s[j]! = .loan want ∨
      (arg.ty.isWindow ∧ (WindowHomes.ofSlots (slotAt d) records).Covers arg.ty.isWindow s want.roots j ∧
        ∀ i ∈ s[j]!.parents, (slotAt d i).ty.isExclusiveView → (slotAt d i).origins.isNone)) := by
  have h := ((checked_slots d s ok accepted).1 j arg formal).2
  unfold checkReturnOrigin at h
  rw [named] at h
  obtain ⟨want,found,h⟩ := Result.bind_ok h
  refine ⟨want,found,?_⟩
  by_cases exact_ : s[j]! = .loan want
  · exact .inl exact_
  have diff : (d.liveOnExit ok arg && s[j]! != .loan want) = true := by simp [live_,exact_]
  simp only [if_pos diff] at h
  split at h <;> try contradiction
  rename_i allow
  obtain ⟨window,covered⟩ := Bool.and_eq_true_iff.mp allow
  right
  refine ⟨window,WindowHomes.accepts_sound covered,?_⟩
  obtain ⟨_,parents,_⟩ := Result.bind_ok h
  exact unshared parents

end Vive.Core.Check.ReturnAdmission
