-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives.Survey

namespace ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open History (marker)
variable {F : Family α} [Inhabited α] {g : Poller σ}

open Enumeration (Rows)
variable {β : Type} {src : Result β} {meaning : β → Lexical.Borrowed.Program} {compiled : Result Checked}
  (c : Translation meaning src compiled name target nominal) (ok : c.workers.valid xs)
  (valid_ : Valid F c.graph c.workers.names) (plan : c.workers.Protected xs)
  {batch : Cases α} {letters : List α} (all : ∀ a : α, a ∈ letters)
  (run : explore F (src.map meaning) name pol xs m letters depth tries fuel = some batch)

include c ok valid_

theorem carry (eq : Agrees pre values) (from_ : (source (meaning c.front) pol (settled (strict F))).produces name xs (m,b,pre) v (n,r,tail)) :
    ∃ rest, (source (meaning c.front) pol (settled (tape F))).produces name xs (m,b,values) v (n,r,rest) := by
  obtain ⟨fit,k,slots,⟨ls,bs,w,actual_,mem⟩,fields⟩ := (c.workers.left_iff (cfg := {}) ok valid_.strict_service).mp from_
  obtain ⟨next_,path⟩ := extend eq actual_
  exact ⟨next_,(c.workers.left_iff (cfg := {}) ok valid_.service).mpr ⟨fit,k,slots,⟨ls,bs,w,path,mem⟩,fields⟩⟩

include run

theorem found (hit : (v,n) ∈ results batch) : Observable F compiled target cfg pol xs m v n := by
  obtain ⟨labels,_,bs,tail,member,seen_⟩ := included.mp hit
  have trial_ := listed run member
  have values := (Invocation.listed trial_).mp seen_
  have full_ := (Invocation.response_iff (r := marker) _).mpr ⟨bs,rfl,values⟩
  have out := c.workers.realized (cfg := cfg) ok valid_.strict_service ((c.stored _).mp full_)
  exact ⟨_,strict F,strict_select _,labels,tail,c.occurs.mpr out⟩

include all

theorem recorded (hit : YieldsWith F (src.map meaning) name pol xs m v n) : (v,n) ∈ results batch := by
  obtain ⟨values,b,r,success⟩ := hit
  obtain ⟨pre,loc,eq⟩ := covered all values depth
  obtain ⟨rs,mem⟩ := contains run loc
  have trial_ := listed run mem
  obtain ⟨t,⟨u,z,s⟩,response⟩ := Invocation.total trial_ b
  obtain ⟨_,go⟩ := carry c ok valid_ eq ((c.stored _).mp response)
  obtain ⟨eq_,same_⟩ := unique_result go (c.reads.mp success)
  have m' := (Prod.mk.inj same_).1
  change u = v at eq_
  change z = n at m'
  subst u; subst z
  obtain ⟨bs,_,expected⟩ := (Invocation.response_iff _).mp response
  exact included.mpr ⟨pre,rs,bs,s,mem,(Invocation.listed trial_).mpr expected⟩

include plan

/-- Exhaustive lexical exploration of the finite response
    alphabet gives the exact set of physical results over
    all schedules and all conforming stateful suppliers. -/
theorem exhaustive : (v,n) ∈ results batch ↔ Observable F compiled target cfg pol xs m v n :=
  ⟨found c ok valid_ run,fun seen_ => recorded c ok valid_ all run ((outcomes c ok valid_ plan).mpr seen_)⟩

theorem exact_source : (v,n) ∈ results batch ↔ YieldsWith F (src.map meaning) name pol xs m v n :=
  (exhaustive (cfg := {}) c ok valid_ plan all run).trans (outcomes c ok valid_ plan).symm

end ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
