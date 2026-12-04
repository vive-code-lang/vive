-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Outcomes.Results
import Vive.C.Service.Body.Scheduling.Starting.Completion

/-!
# Permitted results under independent native startup

The source may select either public admission policy. Native
creation has an independent outcome at each reached pthread
attempt. Each completed C execution has a source witness. A
mandatory refusal gives the explicit process exit at that turn.
-/
namespace Vive.Compiler.Service.Worker.Outcomes

open Core
open C.Service (Response)
open C.Service.Body.Scheduling (Profile Prompt Recurrent packed session)
open C.Service.Body.Scheduling.Starting (Decisions Supplied Rejected)
open Runtime.Service (RunOptions)

namespace Native

def choosing (x : Native) (pick : Decisions) := C.Service.Body.Scheduling.driver x.defs pick x.profile.granularity

def Creates (x : Native) (cfg : RunOptions) (r : Response) :=
  ∃ pick n, Worker.target (x.choosing pick) x.main cfg n = .ok (some r)

theorem choose {x : Native} (pick : Decisions) : x.driver (packed ∘ pick) .either = x.choosing pick := by
  simp [driver,session,choosing]

theorem creation (x : Native) : x.Permits cfg r .either ↔ x.Creates cfg r := by
  constructor
  · rintro ⟨route,k,hit⟩
    exact ⟨_,k,hit⟩
  · rintro ⟨pick,k,hit⟩
    exact ⟨packed ∘ pick,k,by rwa [choose]⟩

theorem Included.progress {x : Native} (ok : x.Included vals n cfg .either) (has : vals ≠ [])
    (fair : Recurrent (Prod.fst ∘ pick)) (supplied : Supplied x.defs cfg x.main pick x.profile.granularity) :
    ∃ r ∈ vals, ∃ d, (Prompt (Prod.fst ∘ pick) → d ≤ n) ∧ ∀ k ≥ d,
      Worker.target (x.choosing pick) x.main cfg k = .ok (some r) := by
  have proof : C.Service.Body.Scheduling.Starting.Plan x.defs cfg x.main (x.accepts vals) n x.profile := ok
  obtain ⟨d,s,bound,_,match_,stable⟩ := proof.settles fair supplied
  obtain ⟨r,mem,yes⟩ := accepted match_ has
  obtain ⟨worker,done,out,ret,eq⟩ := C.Service.Body.Scheduling.delivered yes
  refine ⟨r,mem,d,bound,fun k enough => ?_⟩
  change publish _ _ (C.Service.Body.Scheduling.Starting.run _ _ _ _ _ x.profile.granularity) = _
  rw [stable k enough]
  have issued : (x.choosing pick).result x.main.input.slots.length s = some worker := out
  simp only [publish,issued,ret]
  exact congrArg (fun a => Except.ok (some a)) eq

end Native

abbrev Independent (c : Product p trusted opts) (model : Backend := backend c.unit)
    (profile : Profile := .fine) := Certificate c model profile .either

namespace Independent
variable {c : Product p trusted opts} {model : Backend} {profile : Profile}
variable (a : Independent c model profile)

theorem refines (got : a.target.Creates cfg r) : ∃ b, a.source.Permits cfg r b :=
  a.included (a.target.creation.mpr got)

theorem returned (got : (a.target.choosing pick).worker cfg a.body.input n = some w) :
    ∃ done, a.body.finish w = .ok done ∧ ∃ b, a.source.Permits cfg done.answer b := by
  rw [← Native.choose] at got
  obtain ⟨done,hit,mem⟩ := (a.evidence.works cfg).returns got
  exact ⟨done,hit,a.source.realizes mem⟩

theorem completes (yes : a.source.observed a.samples cfg .either ≠ []) (fair : Recurrent (Prod.fst ∘ pick))
    (given : Supplied model.defs cfg a.body pick profile.granularity) :
    ∃ r b, a.source.Permits cfg r b ∧ ∃ d, (Prompt (Prod.fst ∘ pick) → d ≤ a.budget) ∧
      ∀ k ≥ d, Worker.target (a.target.choosing pick) a.body cfg k = .ok (some r) := by
  obtain ⟨r,mem,done⟩ := (a.evidence.works cfg).progress yes fair given
  obtain ⟨b,ok⟩ := a.source.realizes mem
  exact ⟨r,b,ok,done⟩

theorem exit_iff (out : C.Service.Body.Scheduling.Starting.run model.defs cfg a.body pick k profile.granularity = some s) :
    s.1 = .exit 70 ↔ ∃ i < k, Rejected model.defs cfg a.body pick i profile.granularity := by
  exact C.Service.Body.Scheduling.Failure.exit_iff.symm.trans
    (C.Service.Body.Scheduling.Starting.Plan.refused_iff (a.evidence.works cfg) out)
end Independent

end Vive.Compiler.Service.Worker.Outcomes
