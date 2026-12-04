-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.ABI
import Vive.Core.Reference.Library.Transfer.Exchange

/-! A deterministic provider reply can establish existence of a complete script execution, in addition to its reply obligations. Replaying the original checked body then gives the same public slots, memory and host state at every sufficiently large instruction budget. -/
namespace Vive.Core.Reference.Library.Dialogue

open Machine (Stop)
open Provider (Oracle Driver)
structure Completion (p : Checked) (oracle : Oracle σ) (script : Script) (e : Env) (host : σ)
    (tag : Stop) (mem : Memory) (final : σ) : Prop where
  supplied : Supplied p oracle script e host
  ran : Runs p oracle script e host tag mem final

theorem Completion.done : Completion p oracle (.done b xs) e h (.returned b (e.slots xs)) e.mem h :=
  ⟨True.intro,⟨[],.done⟩⟩

theorem Completion.branch {c : Condition} (s : Completion p oracle (if c.holds e then y else n) e h v m k) :
    Completion p oracle (.branch c y n) e h v m k :=
  ⟨by cases test : c.holds e <;> simpa only [Supplied,test,Bool.false_eq_true,↓reduceIte] using s.supplied,Runs.branch.mpr s.ran⟩

theorem Completion.one {e : Env} {r : Replies} {out : Reference.Effect}
    (reply : Transfer.Replied oracle name (e.slots xs) e.mem h out k)
    (typed : (r.on out.ok).holds (e.slots xs) out.slots)
    (next : Completion p oracle (if out.ok then yes else no) (e.bind out.slots out.mem) k tag mem final) :
    Completion p oracle (.call (.external name) xs r yes no) e h tag mem final := by
  constructor
  · rintro _ _ _ ⟨v,ran,rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := (reply _ _).mp ran
    refine ⟨_,_,rfl,typed,?_⟩
    cases ok : v.ok <;> simpa [ok] using next.supplied
  · apply Runs.call.mpr
    exact ⟨out.ok,out.slots,out.mem,k,⟨out,(reply _ _).mpr ⟨rfl,rfl⟩,rfl,rfl⟩,typed,next.ran⟩

def Replays (driver : Driver σ) (p : Checked) (policy : RunPolicy) (q : CheckedProc)
    (args : Slots) (m : Memory) (host : σ) (stop : Stop) (mem : Memory) (last : σ) :=
  ∃ bound, ∀ n, bound ≤ n →
    (driver.run p policy n (Machine.frame q args) [] m host).map
      (fun out => (visible q.decl.args.length out.val.1,out.val.2)) = .ok (stop,mem,last)

theorem Completion.replay {d : Driver σ} (src : Implements p q xs script) (same : d.coherent)
    (s : Completion p d.oracle script e h out mem k) :
    Replays d p e.policy q (e.slots xs) e.mem h out mem k := by
  obtain ⟨_,run_,see⟩ := (src s.supplied).mpr s.ran
  obtain ⟨fuel,enough⟩ := run_.replay same
  refine ⟨fuel,fun n ok => ?_⟩
  rw [enough n ok]
  change Except.ok (_,mem,k) = _
  rw [see]

end Vive.Core.Reference.Library.Dialogue
