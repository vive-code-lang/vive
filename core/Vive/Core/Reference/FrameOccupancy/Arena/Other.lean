-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive.Frame
import Vive.Core.Reference.FrameOccupancy.Arena.Inventory
import Vive.Core.Reference.ElementLoan

namespace Vive.Core.Reference.Ownership.Arena

private theorem sameRequest : Unchanged m (Reference.request policy m n).2 := by
  unfold Reference.request; split <;> exact ⟨rfl,rfl⟩

private theorem lend (raw : lendOctets s m i = .ok pair) : Unchanged m pair.2 := by
  suffices h : Result.Ensures (fun pair : ByteView × Memory => Unchanged m pair.2) (lendOctets s m i) by
    unfold Result.Ensures at h; exact h _ raw
  unfold lendOctets
  repeat' first | exact ⟨rfl,rfl⟩ | intro _ | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw] | split

private theorem restore (raw : returnOctets s m i root edit = .ok pair) : Unchanged m pair.2 := by
  suffices h : Result.Ensures (fun pair : Value × Memory => Unchanged m pair.2) (returnOctets s m i root edit) by
    unfold Result.Ensures at h; exact h _ raw
  unfold returnOctets
  repeat' first | exact ⟨rfl,rfl⟩ | intro _ | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw] | split

private theorem new (raw : newOwner policy s m d size fill = .ok out) : Unchanged m out.mem := by
  unfold newOwner at raw
  cases req : Reference.request policy m size with
  | mk ok other =>
    have keep := unchanged_request req
    cases ok <;> simp only [req,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,pure_bind] at raw
    · cases raw; exact keep
    · obtain ⟨_,_,r⟩ := Result.bind_ok raw; cases r; exact keep

/-- Ordinary instructions, including allocation, release and byte
    reborrows, cannot create or change pending destination residents. -/
theorem ordinary (other : ∀ t, op ≠ .destination t)
    (raw : runOp policy s m op = .ok out) : Unchanged m out.mem := by
  suffices h : Result.Ensures (fun out : Effect => Unchanged m out.mem) (runOp policy s m op) by
    unfold Result.Ensures at h; exact h _ raw
  cases op
  case destination => exact (other _ rfl).elim
  case host =>
    unfold Result.Ensures; intro _ run
    rw [(host_frame run).1]; exact ⟨rfl,rfl⟩
  case drop =>
    unfold Result.Ensures; intro _ run
    obtain ⟨v,_,done⟩ := Result.bind_ok run; cases done
    exact unchanged_release v m
  case alloc =>
    unfold Result.Ensures; intro _ run
    obtain ⟨n,_,built⟩ := Result.bind_ok run
    exact new built
  case fromWords d xs =>
    unfold Result.Ensures; intro _ run; exact new (size := xs.length) (fill := fun _ => xs.toArray.mapM (readArg s)) run

  case lendOctets | returnOctets =>
    unfold Result.Ensures; intro _ run
    obtain ⟨⟨v,m'⟩,read,done⟩ := Result.bind_ok run
    cases done
    first | exact lend read | exact restore read
  case' object op =>
    cases op
    case lend =>
      unfold Result.Ensures; intro _ run
      obtain ⟨_,_,_,_,_,rfl⟩ := ElementLoan.lent run
      exact ⟨rfl,rfl⟩
    case restore =>
      unfold Result.Ensures; intro _ run
      obtain ⟨_,closed,_⟩ := ElementLoan.restored run
      exact restore closed
    all_goals simp only [runOp,objectOp]
  all_goals try simp only [runOp,Result.ensures_bind,Result.ensures_pure,Result.ensures_throw]
  all_goals repeat' first
    | exact ⟨rfl,rfl⟩
    | exact sameRequest
    | intro _
    | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw]
    | split

end Vive.Core.Reference.Ownership.Arena
