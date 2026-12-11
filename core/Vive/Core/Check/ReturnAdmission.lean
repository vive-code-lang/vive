import Vive.Core.Requirements.Structural
import Vive.Core.Check.FrameBoundary
import Vive.Core.Loans.Homes
import Vive.Core.Result.Lists

/-! What successful return checking requires of formal arguments and ordinary locals. -/

namespace Vive.Core.Check.ReturnAdmission

/-- The formal checks advance one slot at a time. -/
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
      let want := d.liveOnExit ok arg
      s[j]!.present = some want ∧ checkReturnOrigin d s j arg want records = .ok ()) ∧
    (∀ (j : Nat) (slot : Slot), d.locals[j]? = some slot → slot.canForget = false → slot.byteSource.isSome = false →
      s[d.args.length + j]!.present = some false) := by
  unfold checkReturn at accepted
  obtain ⟨base, args, rest⟩ := Result.bind_ok accepted
  rw [returnPlan_formals,List.forIn_map] at args
  obtain ⟨finish, locals, _⟩ := Result.bind_ok rest
  have ⟨nArgs, formals⟩ := visit (duty := fun arg i =>
      let want := d.liveOnExit ok arg
      s[i]!.present = some want ∧ checkReturnOrigin d s i arg want records = .ok ()) (ran := args) (by
    intro arg i next ran
    obtain ⟨_, required, ran⟩ := Result.bind_ok ran
    obtain ⟨_, origin, ran⟩ := Result.bind_ok ran
    exact ⟨(Except.ok.inj ran).symm, requireState_iff.mp required, origin⟩)
  constructor
  · simpa using formals
  · intro j slot seen owning named
    have required : j ∈ returnLocals d := List.mem_filterMap.mpr
      ⟨(slot,j),List.mem_zipIdx_iff_getElem?.mpr seen,by simp [owning,named]⟩
    have duties := Result.each (p := fun j => s[base+j]!.present = some false) locals (by
      intro k prev ack done
      obtain ⟨_,checked,out⟩ := Result.bind_ok done
      exact ⟨⟨_,(Except.ok.inj out).symm⟩,requireState_iff.mp checked⟩)
    simpa [nArgs] using duties j required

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
