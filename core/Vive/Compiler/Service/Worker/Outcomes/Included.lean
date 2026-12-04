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

def accepts (values : List Response) (s : State) :=
  if values.isEmpty then matching x.main none s
  else values.any fun r => matching x.main (some r) s

def goal (values : List Response) (how : Starts := true) : Goal :=
  x.profile.observing x.defs (x.accepts values) how

def cost (values : List Response) (fuel : Nat) (cfg : RunOptions) (how : Starts := true) :=
  examine x.defs cfg x.main (x.goal values how) fuel x.profile.granularity how

def Included (values : List Response) (budget : Nat) (cfg : RunOptions) (how : Starts := true) :=
  Examined x.defs cfg x.main (x.goal values how) budget x.profile.granularity how

theorem within {fuel : Nat} (ok : x.cost values fuel cfg how = some limit) (h : limit ≤ budget) : x.Included values budget cfg how := by
  obtain ⟨_,found,ready⟩ := examined ok
  exact ⟨_,found,ready.mono h⟩

variable {x}

theorem accepted (got : x.accepts vals s) (yes : vals ≠ []) :
    ∃ r ∈ vals, matching x.main (some r) s := by
  cases vals <;> try contradiction
  exact List.any_eq_true.mp got

private theorem returned_ok (ok : (x.goal vals how).finish s) (reply : result count s = some w) :
    x.accepts vals s := by
  cases how with
  | fixed _ => exact ok
  | either =>
    rcases Bool.or_eq_true_iff.mp ok with early | good
    · obtain ⟨task,world⟩ := s
      have : task = .exit 70 := Failure.exit_iff.mp early
      simp [result,this] at reply
    · exact good

theorem Included.returns (ok : x.Included vals n cfg how)
    (got : (x.driver tick how).worker cfg x.main.input k = some w) :
    ∃ done, x.main.finish w = .ok done ∧ done.answer ∈ vals := by
  obtain ⟨s,seen,plan⟩ := Examined.throughout ok tick k
  change (execution x.defs cfg x.main tick k x.profile.granularity how).bind _ = _ at got
  rw [seen] at got
  change result _ s = some w at got
  have stop_ := returned got
  have matched := returned_ok (plan.final stop_) got
  have yes : vals ≠ [] := by
    intro eq
    rw [eq] at matched
    have no := open_request (main := x.main) matched
    simp_all
  obtain ⟨candidate,mem,hit⟩ := accepted matched yes
  obtain ⟨done,finish,eq⟩ := published hit got
  exact ⟨done,finish,Option.some.inj eq ▸ mem⟩

theorem Included.member (ok : x.Included vals n cfg how) (out : x.Permits cfg r how) : r ∈ vals := by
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
  obtain ⟨r,mem,hit⟩ := accepted matched yes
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
  exact Profile.storage sep all.invariant

end Native

end Vive.Compiler.Service.Worker.Outcomes
