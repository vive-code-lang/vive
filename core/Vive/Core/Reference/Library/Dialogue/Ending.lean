-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Script

/-! A dialogue can stop at a selected boundary within a worker.
    Bind its result to an interpretation of the remaining work.
    An ordinary public return uses the identity continuation. -/
namespace Vive.Core.Reference.Library.Dialogue

open Machine (Stop)
open Provider (Oracle)

abbrev Ending := ∀ {σ : Type}, RunPolicy → Oracle σ → Stop → Memory → σ → Stop → Memory → σ → Prop

def returned : Ending := fun _ _ out m state stop mem final => stop = out ∧ mem = m ∧ final = state

def Then (after : Ending) (p : Checked) (oracle : Oracle σ) (script : Script)
    (e : Env) (h : σ) (stop : Stop) (mem : Memory) (last : σ) :=
  ∃ out m k, Runs p oracle script e h out m k ∧ after e.policy oracle out m k stop mem last

theorem Then.direct : Then returned p oracle script e h stop mem k ↔ Runs p oracle script e h stop mem k := by
  constructor
  · rintro ⟨_,_,_,t,rfl,rfl,rfl⟩; exact t
  · intro t; exact ⟨_,_,_,t,rfl,rfl,rfl⟩

theorem Then.done {after : Ending} : Then after p oracle (.done ok s) e h stop mem k ↔
    after e.policy oracle (.returned ok (e.slots s)) e.mem h stop mem k := by
  simp [Then,Runs.done,and_assoc]

theorem Then.branch {after : Ending} {c : Condition} :
    Then after p oracle (.branch c yes no) e h stop mem k ↔ Then after p oracle (if c.holds e then yes else no) e h stop mem k := by
  simp only [Then,Runs.branch]

theorem Then.call {after : Ending} :
    Then after p oracle (.call name args r yes no) e h stop mem k ↔
      ∃ ok slots m next, Invoked p oracle e h name args (.returned ok slots) m next ∧
        (r.on ok).holds (e.slots args) slots ∧
        Then after p oracle (if ok then yes else no) (e.bind slots m) next stop mem k := by
  constructor
  · rintro ⟨out,m,last,run,tail⟩
    obtain ⟨ok,slots,mid,state,reply,shape,rest⟩ := Runs.call.mp run
    exact ⟨ok,slots,mid,state,reply,shape,out,m,last,rest,tail⟩
  · rintro ⟨ok,slots,mid,state,reply,shape,out,m,last,rest,tail⟩
    exact ⟨out,m,last,Runs.call.mpr ⟨ok,slots,mid,state,reply,shape,rest⟩,tail⟩

end Vive.Core.Reference.Library.Dialogue
