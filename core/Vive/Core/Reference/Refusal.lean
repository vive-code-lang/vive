-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.HostTable
import Vive.Core.Reference.Primitive.Eval

namespace Vive.Core.Reference

theorem scalar_refused (ran : scalarResult slots op = .ok none) : ScalarInstr.canTakeFailure op := by
  cases op <;> try rfl
  case integer op _ _ =>
    obtain ⟨_,_,next⟩ := Result.bind_ok ran
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    obtain ⟨fn,src,dst⟩ := op
    cases fn <;> first | rfl | simp +decide [IntOp.eval,IntFn.checked,pure,Except.pure] at done
  case fromBits p arg =>
    obtain ⟨n,read,done⟩ := Result.bind_ok ran
    split at done
    · cases done
    rename_i denied
    cases p
    · cases arg with
      | reg _ => rfl
      | lit v =>
        cases read
        change ¬n.toNat < 2^32 at denied
        simp [ScalarInstr.canTakeFailure, denied]
    · exact (denied n.toNat_lt).elim
  case octetOfWord arg =>
    cases arg <;> try rfl
    obtain ⟨_,read,done⟩ := Result.bind_ok ran
    cases read
    try dsimp only at done
    split at done
    · cases done
    · rename_i denied; simp [ScalarInstr.canTakeFailure,denied]
  case wordOfOctet =>
    obtain ⟨x,_,bad⟩ := Result.bind_ok ran
    cases x <;> cases bad
  case boolSet => cases ran
  all_goals
    obtain ⟨_,_,done⟩ := Result.bind_ok ran
    repeat' obtain ⟨_,_,done⟩ := Result.bind_ok done
    cases done

private theorem success {op : Op} (allowed : ¬op.canTakeFailure) :
    Result.Ensures (fun out : Effect => out.ok) (runOp policy slots mem op) := by
  cases op
  case scalar dst op =>
    simp only [runOp, Result.ensures_bind]
    intro result seen
    cases result with
    | none => exact (allowed (scalar_refused seen)).elim
    | some _ => simp [Result.ensures_pure]
  case host op =>
    unfold Result.Ensures
    intro out ran
    cases op <;> try contradiction
    case shareBytes =>
      obtain ⟨_,read,done⟩ := Result.bind_ok ran
      obtain ⟨_,_,read⟩ := Result.bind_ok read
      obtain ⟨_,_,read⟩ := Result.bind_ok read
      cases read; cases done; rfl
    case table =>
      obtain ⟨_,_,rfl⟩ := HostTable.issued ran
      rfl
    obtain ⟨⟨b, value⟩, get, result⟩ := Result.bind_ok ran
    cases result
    obtain ⟨v, _, get⟩ := Result.bind_ok get
    split at get <;> try contradiction
    split at get <;> cases get
    rfl
  case' destination op => cases op <;> try contradiction
  case' object op => cases op <;> try contradiction
  case cellStorage dst src narrow =>
    cases narrow
    · simp only [runOp, Result.ensures_bind]
      intro cells _
      simp [Result.ensures_pure]
    · contradiction
  case divmod q r a b =>
    cases b with
    | reg => contradiction
    | lit divisor =>
      change ¬(divisor == 0) = true at allowed
      simp only [runOp, readArg, pure_bind, allowed, if_false, Result.ensures_bind]
      intro value _
      simp [Result.ensures_pure]
  case compactOpen d s a =>
    cases a with
    | reg => contradiction
    | lit value =>
      change ¬(value != 0) = true at allowed
      have zero : value = 0 := by simpa using allowed
      simp only [runOp, readArg, pure_bind, zero, Result.ensures_bind]
      intro b _
      simp [Result.ensures_pure]
  all_goals try contradiction
  all_goals simp only [runOp, destinationOp, objectOp, Result.ensures_bind, Result.ensures_pure, Result.ensures_throw]
  all_goals
    repeat' first
      | intro _
      | simp only [Result.ensures_bind, Result.ensures_pure, Result.ensures_throw]
      | split

/-- The interpreter takes a negative edge only when the static instruction
    allows refusal. Operand or runtime errors produce a diagnostic. -/
theorem runOp_outcome {op : Op} (ran : runOp policy slots mem op = .ok out) :
    out.ok ∨ op.canTakeFailure := by
  by_cases allowed : op.canTakeFailure
  · exact .inr allowed
  · have fit := success (policy := policy) (slots := slots) (mem := mem) allowed
    unfold Result.Ensures at fit
    exact .inl (fit out ran)

/-- The selected continuation belongs to the compiler's feasible CFG edges. -/
theorem runOp_successor {op : Op} (ran : runOp policy slots mem op = .ok out) :
    (if out.ok then yes else no) ∈ Instr.successors (.step op yes no) := by
  rcases runOp_outcome ran with pass | both
  · simp [Instr.successors, Instr.edges, pass]
  · cases out.ok <;> simp [Instr.successors, Instr.edges, both]


private theorem host_empty (read : hostResult slots mem op = .ok (b, v)) (no : b = false) : v = none := by
  cases no
  cases op <;> simp only [hostResult] at read
  all_goals
    repeat' first
      | obtain ⟨_, _, read⟩ := Result.bind_ok read
      | exact (Prod.mk.inj (Except.ok.inj read)).2.symm
      | solve | cases read <;> rfl
      | split at read
      | dsimp only at read

private theorem keep_slots : Result.Ensures (fun out : Effect => out.ok = false → out.slots = slots)
    (runOp policy slots mem op) := by
  cases op
  case' destination op => cases op
  case' object op => cases op
  case host op =>
    simp only [runOp, hostOp, Result.ensures_bind, Result.ensures_pure]
    rintro ⟨b, v⟩ read no
    have none_ := host_empty read no
    rw [none_]
    cases op.destination <;> rfl
  all_goals simp only [runOp, projectWindow, newOwner, destinationOp, objectOp, hostOp, Result.ensures_bind,
    Result.ensures_pure, Result.ensures_throw]
  all_goals
    repeat' first
      | intro _
      | rfl
      | contradiction
      | simp only [Result.ensures_bind, Result.ensures_pure, Result.ensures_throw]
      | split

/-- A refused primitive publishes no slot writes. Resource requests may
    still be recorded in memory. -/
theorem runOp_refused (ran : runOp policy slots mem op = .ok out) (no : out.ok = false) : out.slots = slots := by
  have all := keep_slots (policy := policy) (slots := slots) (mem := mem) (op := op)
  unfold Result.Ensures at all
  exact all out ran no

end Vive.Core.Reference
