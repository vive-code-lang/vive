-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Action

/-! Compose a postcondition along the actual calls of a dialogue.
    Each call establishes its reply profile and the condition needed
    for its continuation on the reached memory and host state. -/
namespace Vive.Core.Reference.Library.Dialogue

open Provider (Oracle)
open Machine (Stop)
abbrev Post (σ : Type) := Stop → Memory → σ → Prop

structure Guarantees (p : Checked) (oracle : Oracle σ) (script : Script) (e : Env) (host : σ) (post : Post σ) : Prop where
  supplied : Supplied p oracle script e host
  holds : ∀ {stop mem k}, Runs p oracle script e host stop mem k → post stop mem k

variable {e : Env} {post : Post σ} {r : Replies} {name : Target}

theorem Guarantees.done (h : post (.returned ok (e.slots args)) e.mem host) :
    Guarantees p oracle (.done ok args) e host post := by
  refine ⟨trivial,?_⟩
  intro _ _ _ ran
  obtain ⟨rfl,rfl,rfl⟩ := Runs.done.mp ran
  exact h

theorem Guarantees.call (h : ∀ result m k, name.invoke p e.policy oracle (e.slots args) e.mem host result m k →
    ∃ ok slots, result = .returned ok slots ∧ (r.on ok).holds (e.slots args) slots ∧
      Guarantees p oracle (if ok then yes else no) (e.bind slots m) k post) :
    Guarantees p oracle (.call name args r yes no) e host post := by
  constructor
  · intro _ _ _ ran
    obtain ⟨ok,slots,rfl,valid,given⟩ := h _ _ _ ran
    exact ⟨ok,slots,rfl,valid,by cases ok <;> exact given.supplied⟩
  · intro _ _ _ ran
    obtain ⟨ok,slots,m,k,called,_,rest⟩ := Runs.call.mp ran
    obtain ⟨_,_,eq,_,given⟩ := h _ _ _ called
    cases eq
    exact given.holds rest

theorem Guarantees.then_ (g : Guarantees p oracle script e h post)
    (run : Then end_ p oracle script e h stop mem k) :
    ∃ result m next, post result m next ∧ end_ e.policy oracle result m next stop mem k := by
  obtain ⟨r,m,h,trace,more⟩ := run
  exact ⟨r,m,h,g.holds trace,more⟩

theorem Guarantees.branch {c : Condition} (g : Guarantees p oracle (if c.holds e then y else n) e h post) :
    Guarantees p oracle (.branch c y n) e h post := by
  constructor
  · unfold Supplied
    split <;> rename_i when_ <;> simpa [when_] using g.supplied
  · intro _ _ _ ran; exact g.holds (Runs.branch.mp ran)

theorem Guarantees.map (g : Guarantees p oracle script e h post)
    (f : ∀ {stop m k}, post stop m k → other stop m k) : Guarantees p oracle script e h other :=
  ⟨g.supplied,fun run => f (g.holds run)⟩

theorem Guarantees.operate (effect : runOp e.policy (e.slots args) e.mem op.code = .ok out)
    (next : Guarantees p oracle (if out.ok then yes else no) (e.bind out.slots out.mem) h post) :
    Guarantees p oracle (primitive op args yes no) e h post := by
  apply Guarantees.call
  rintro _ _ _ ⟨v,ran,rfl,rfl,rfl⟩
  cases Except.ok.inj (ran.symm.trans effect)
  exact ⟨_,_,rfl,emptyProfile,next⟩

end Vive.Core.Reference.Library.Dialogue
