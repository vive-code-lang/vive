-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteCopy.Effects

/-! The loop invariant identifies every initialized resident with
    the corresponding source byte. The remaining length decreases
    by one until the vector can be returned. -/
namespace Vive.Core.Reference.Library.ByteCopy

variable {k : Mode} {r : Request} {i : Nat} {name : String} {q : CheckedProc} (c : Shape q k name)

include c
private theorem enter_site : q.code[k.enter]?=some (.step k.guard (k.enter+1) k.end_) := by
  cases k <;> exact c.site _
private def bad (k : Mode) := if k=.vector then 13 else 3
private theorem fetch_site :
    q.code[k.enter+1]?=some (.step k.fetch (k.enter+2) (if k=.zero then 9 else bad k)) := by
  cases k <;> exact c.site _
private theorem narrow_site : q.code[k.enter+2]?=some (.step k.narrow (k.enter+3) (bad k)) := by
  cases k <;> exact c.site _
private theorem put_site : q.code[k.enter+3]?=some (.step k.insert (k.enter+4) (bad k)) := by
  cases k <;> exact c.site _
private def index_ (k : Mode) := if k=.vector then 9 else 11
private theorem index_site : q.code[index_ k]?=some (.step k.bump (index_ k+1) (index_ k+1)) := by
  cases k <;> exact c.site _
private theorem jump_site : q.code[index_ k+1]?=some (.jump k.enter) := by
  cases k <;> exact c.site _

variable {p : Checked}
local notation "run_" => run p r.policy q (mem k r)
private theorem first (h : i<r.len) : run_ (n+4) k.enter (k.header r i last)=
    run_ n (k.enter+4) (k.inserted r i) := by
  rw [step (enter_site c) (guard_ (Nat.le_of_lt h)),decide_eq_true h,if_pos rfl]
  exact (step (fetch_site c) (fetch h)).trans ((step (narrow_site c) narrow).trans (step (put_site c) (insert h)))
private theorem cleared :
    run_ (n+(if k=.vector then 1 else 0)) (k.enter+4) (k.inserted r i)=
      run_ n (index_ k) (k.update r i) := by
  cases k
  · rfl
  · rfl
  · exact step (c.site 8) clean
theorem iteration (live : i<r.len) : cycle k r q i last p n := by
  have price : n+k.price=n+2+(if k=.vector then 1 else 0)+4 := by cases k <;> rfl
  change run_ (n+k.price) k.enter (k.header r i last)=run_ n k.enter (k.return_ r i)
  rw [price,first c live,cleared c]
  exact (step (index_site c) bump).trans (jump (jump_site c))
private theorem finish :
    Returns p r.policy 2 ⟨q,k.end_,k.header r r.len last⟩ (mem k r) true (args k r (k.out r)) (mem k r) := by
  cases k
  · exact ⟨_,ret (c.site 13),rfl⟩
  · exact ⟨_,ret (c.site 13),rfl⟩
  · let out := #[Bytes.view r.view,some (Mode.vector.out r),none,word (Mode.vector.capacity r).toUInt64,none,none,word r.count,last]
    have pack_ : runOp r.policy (Mode.vector.header r r.len last) (mem .vector r) (.pack 1 [2,5])=
        .ok ⟨true,out,mem .vector r⟩ := rfl
    have done : Returns p r.policy 1 ⟨q,12,out⟩ (mem .vector r) true (args .vector r (Mode.vector.out r)) (mem .vector r) :=
      ⟨_,ret (c.site 12),rfl⟩
    exact done.before (step (c.site 11) pack_)

theorem loop (left : Nat) (n : i+left=r.len) :
    Returns p r.policy (3+k.price*left) (started k r q i last) (mem k r) true (args k r (k.out r)) (mem k r) := by
  induction left generalizing i last with
  | zero =>
    replace n : i=r.len := n
    subst i
    refine (finish (r:=r) (last:=last) c).before ?_
    have ended := guard_ (k:=k) (last:=last) (Nat.le_refl r.len)
    rw [decide_eq_false (Nat.lt_irrefl _)] at ended
    exact step (enter_site c) ended
  | succ left ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    have more := ih (i:=i+1) (last:=k.last r i) (by omega)
    exact more.before (iteration c (by omega))

end Vive.Core.Reference.Library.ByteCopy
