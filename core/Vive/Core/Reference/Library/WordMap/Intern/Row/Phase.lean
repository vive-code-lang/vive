-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Intern.Row.Model

namespace Vive.Core.Reference.Library.WordMap.Intern.Row
open Collection.Dense

inductive Phase
  | denied
  | entered (align : Bool) (s : Write.Case)
  deriving DecidableEq

namespace Phase
def all := [denied] ++ (Write.Case.all.map (entered true)) ++ (Write.Case.all.map (entered false))
theorem covers (b : Phase) : b ∈ all := by
  cases b with
  | denied => decide
  | entered align s => cases align <;> cases s <;> decide

def space : Phase → Bool | .denied => false | .entered .. => true
def align : Phase → Bool | .denied => true | .entered b _ => b
def hit : Phase → Bool | .entered _ .hit => true | _ => false
def ok : Phase → Bool | .denied => false | .entered _ s => s.ok
def reserve (b : Phase) := !b.hit && b.align
def take (b : Phase) := !b.hit && b.ok
end Phase

variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]

structure Run (b : Phase) where
  x : Input K
  room : x.room.ok=b.space
  hit : x.resident.isSome=b.hit
  align : x.extend=b.align
  step : ∀ k s, b=.entered k s → ∃ a : Write.Sample s K, a.r=x.write

namespace Run
theorem covers (x : Input K) : ∃ (b : Phase) (y : Run b),y.x=x := by
  cases can : x.room.ok
  · have take : x.reserve := by
      by_cases take : x.reserve
      · exact take
      · simp [Input.room,take] at can
    obtain ⟨absent,align⟩ := Bool.and_eq_true_iff.mp take
    exact ⟨.denied,⟨x,can,(by simpa [Phase.hit] using absent),align,fun _ _ bad => by contradiction⟩,rfl⟩
  · obtain ⟨s,a,eq⟩ := Write.Sample.covers x.write
    have hit := a.found;rw [eq] at hit
    refine ⟨.entered x.extend s,⟨x,can,?_,rfl,?_⟩,rfl⟩
    · cases s <;> exact hit
    · intro _ _ same;cases same;exact ⟨a,eq⟩

variable (y : Run (K:=K) b)
theorem reserve : y.x.reserve=b.reserve := by rw [Input.reserve,y.hit,y.align];rfl

theorem ok : y.x.ok=b.ok := by
  rw [Input.ok,y.room]
  cases b with
  | denied => rfl
  | entered k s => obtain ⟨a,e⟩ := y.step k s rfl;rw [←e,a.ok];rfl

theorem prev (h : !b.reserve) : y.x.room=⟨true,y.x.rows.cap,y.x.rows.mem⟩ := by
  rw [Input.room,reserve,if_neg];simp_all

theorem id_ (h : !b.hit) : y.x.selected=y.x.next := by
  cases v : y.x.resident
  · simp [Input.selected,v]
  · have eq := y.hit;simp [v] at eq;simp [eq] at h

theorem table : y.x.table=if b.take then y.x.write.final .copyOrInsert else y.x.t := by
  by_cases h : b.ok
  · have ready := Bool.and_eq_true_iff.mp (show y.x.room.ok && y.x.write.allocation.ok from y.ok.trans h)
    rw [Input.table,if_pos ready.1,Phase.take,h]
    cases found : b.hit
    · rfl
    · have known : y.x.write.found := y.hit.trans found
      simp [Write.Request.final,Write.Request.writes,known,show (Write.Operation.copyOrInsert==.upsert)=false by decide,
        y.x.write.local_ (.inl known)];rfl
  · have fail := y.x.refusal (fun yes => h (y.ok.symm.trans yes))
    simp [fail.1,Phase.take,h]

end Run
end Vive.Core.Reference.Library.WordMap.Intern.Row
