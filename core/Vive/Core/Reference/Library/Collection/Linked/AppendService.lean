-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.AppendState
import Vive.Core.Reference.Library.Collection.Linked.TransferLoop

/-! The append reader delegates each length, reservation and
    transfer to its selected worker. All three use the same
    memory as the surrounding physical call. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Append
open Adapter
open Common (atom)
variable {k : Checks}
private def lengths (b : Bool) : Plan :=
  let v := Common.view (.orig b)
  ⟨#[v,.vacant],true,#[v,size b],0⟩
theorem measures (b : Bool) (x : Input k) :
    Common.size (part x b)=Delegate.packet (world k x) 0 (lengths b) 0 := by
  change Call.mk _ (part x b).mem (part x b).policy _ _ _ (part x b).mem=_
  rw [origMem,origPolicy]; rfl
private def length? (p : Checked) (k : Checks) (b : Bool) : Summarize (world k) p :=
  Delegate.service (spec:=Common.size) 0 (lengths b) (fun x => part x b) (fun _ => Nat.zero_le _) (measures b) (Common.size? p)
private def total_ : Sym := Common.number .total
private def reserve (k : Checks) : Plan :=
  ⟨#[data (!k.rev),total_],k.pass,#[atom .reserved,total_],1⟩
theorem asked (x : Input k) : Reserve.spec (request (current x))=Delegate.packet (world k x) 0 (reserve k) 0 := by
  let r := current x
  have mem : r.dst.mem=x.val.src.mem := (congrArg (fun v : Owned => v.mem) (other x)).trans (origMem x _)
  have policy : r.dst.policy=x.val.src.policy := (congrArg (fun v : Owned => v.policy) (other x)).trans (origPolicy x _)
  have status : ok r=k.pass := tag x
  have shape : r.dst.arena.pack=(part x (!k.rev)).arena.pack := by rw [other]
  let t := Library.word (total r).toUInt64
  change Call.mk #[some r.dst.arena.pack,t] r.dst.mem r.dst.policy 0 (ok r) _ _=_
  rw [mem,policy,status,shape]; rfl
private def reserve? (p : Checked) (k : Checks) : Summarize (world k) p :=
  Delegate.service (spec:=Reserve.spec) 0 (reserve k) (fun x => request (current x)) (fun _ => Nat.zero_le _) asked (Common.reserve? p)
def prepareMove (h : k.pass) (x : Input k) :=
  Transfer.Request.mk (after x) k.rev (current x).src.length (ready ((tag x).trans h))
private def transfer (k : Checks) : Plan :=
  let len := size k.rev
  let rev := Common.bit k.rev
  ⟨#[data k.rev,atom .reserved,len,rev],true,#[atom .sent,atom .receiver,len,rev],1⟩
theorem samePolicy (s : Reserve.Request) : (Reserve.after s).state.policy=s.policy := by
  simp only [Reserve.after,Reserve.keep,Reserve.pay]; repeat' split
  all_goals rfl
theorem transferring (h : k.pass) (x : Input k) :
    Transfer.spec (prepareMove h x)=Delegate.packet (world k x) 1 (transfer k) (current x).src.length := by
  have s : (after x).src.policy=x.val.src.policy := by
    change (Reserve.after (request (current x))).state.policy=_
    rw [samePolicy]
    exact (current x).policy.trans (origPolicy x _)
  change Call.mk _ _ (after x).src.policy _ _ _ _=_
  rw [s]; rfl
private def transfer? [DecidableEq Instr] (p : Checked) (k : Checks) : Summarize (world k) p :=
  if h : k.pass then
    Delegate.service (spec:=Transfer.spec) 1 (transfer k) (prepareMove h) (fun x => Nat.le_of_eq (lesser x)) (transferring h) (Transfer.certify? p)
  else fun _ _ _ => none
def worker [DecidableEq Instr] (p : Checked) (k : Checks) : Summarize (world k) p :=
  fun q f m => length? p k false q f m <|> length? p k true q f m <|> reserve? p k q f m <|> transfer? p k q f m
end Append
end Linked

end Vive.Core.Reference.Library.Collection
