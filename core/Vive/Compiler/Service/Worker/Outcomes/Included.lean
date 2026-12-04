-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Outcomes.Native

/-!
# Native resolution to a set of permitted responses

A known source return requires each quiescent native state to publish
one of the permitted values. An empty set instead requires quiescence
without a worker return. Every actual finite prefix preserves the
native profile's storage invariant.
-/
namespace Vive.Compiler.Service.Worker.Outcomes

open Core Launch
open C.Service (Response)
open Runtime.Service (RunOptions)

open C.Service.Body.Scheduling
namespace Native
variable (x : Native)

def goal (values : List Response) : Goal :=
  {x.profile.goal x.defs x.main none with
    finish := fun s =>
      if values.isEmpty then matching x.main none s
      else values.any fun r => matching x.main (some r) s}

def cost (values : List Response) (fuel : Nat) (cfg : RunOptions) :=
  examine x.defs cfg x.main (x.goal values) fuel x.profile.granularity

def Included (values : List Response) (budget : Nat) (cfg : RunOptions) :=
  Examined x.defs cfg x.main (x.goal values) budget x.profile.granularity

theorem within {fuel : Nat} (ok : x.cost values fuel cfg = some limit) (h : limit ≤ budget) : x.Included values budget cfg := by
  obtain ⟨_,found,ready⟩ := examined ok
  exact ⟨_,found,ready.mono h⟩

variable {x}

private theorem selected (got : (x.goal vals).finish s) (yes : vals ≠ []) :
    ∃ r ∈ vals, matching x.main (some r) s := by
  cases vals <;> try contradiction
  exact List.any_eq_true.mp got

theorem Included.returns (ok : x.Included vals n cfg)
    (got : (x.driver tick).worker cfg x.main.input k = some w) :
    ∃ done, x.main.finish w = .ok done ∧ done.answer ∈ vals := by
  obtain ⟨s,seen,plan⟩ := Examined.throughout ok tick k
  change (execution x.defs cfg x.main tick k x.profile.granularity).bind _ = _ at got
  rw [seen] at got
  change result _ s = some w at got
  have stop_ := returned got
  have matched := plan.final stop_
  have yes : vals ≠ [] := by
    intro eq
    rw [eq] at matched
    have no := open_request (main := x.main) matched
    simp_all
  obtain ⟨candidate,mem,hit⟩ := selected matched yes
  obtain ⟨done,finish,eq⟩ := published hit got
  exact ⟨done,finish,Option.some.inj eq ▸ mem⟩

theorem Included.member (ok : x.Included vals n cfg) (out : x.Permits cfg r) : r ∈ vals := by
  obtain ⟨tick,k,ran⟩ := out
  obtain ⟨w,got,reply⟩ := Worker.received ran
  obtain ⟨done,finish,mem⟩ := ok.returns got
  simp only [finish,Except.map,Except.ok.injEq] at reply
  exact reply ▸ mem

theorem Included.completes (ok : x.Included vals n cfg) (yes : vals ≠ []) (fair : Recurrent ticks) :
    ∃ r ∈ vals, ∃ d, (Prompt ticks → d ≤ n) ∧ ∀ k, d ≤ k →
      Worker.target (x.driver ticks) x.main cfg k = .ok (some r) := by
  obtain ⟨a,ran,ready⟩ := ok
  obtain ⟨d,s,le,_,matched,stable⟩ := ready.settles fair 0
  obtain ⟨r,mem,hit⟩ := selected matched yes
  obtain ⟨worker,done,returned,finished,eq⟩ := delivered hit
  refine ⟨r,mem,d,le,fun k enough => ?_⟩
  change publish _ _ (execution x.defs cfg x.main ticks k x.profile.granularity) = _
  rw [from_boot ran,stable.at enough]
  have issued : (x.driver ticks).result x.main.input.slots.length s = some worker := returned
  simp only [publish,issued,finished]
  exact congrArg (fun a => Except.ok (some a)) eq

theorem Included.protection (ok : x.Included vals n cfg) (sep : x.profile.separate)
    (seen : execution x.defs cfg x.main ticks k x.profile.granularity = some s) :
    Inventory.Separated s.2 s.1 ∧ Shield x.defs s := by
  obtain ⟨t,found,all⟩ := Examined.throughout ok ticks k
  cases Option.some.inj (found.symm.trans seen)
  have h : Inventory.check s.2 s.1 ∧ guardPeers x.defs s := by
    simpa [goal,Profile.goal,sep] using all.invariant
  exact ⟨Inventory.sound h.1,shield h.2⟩

end Native

end Vive.Compiler.Service.Worker.Outcomes
