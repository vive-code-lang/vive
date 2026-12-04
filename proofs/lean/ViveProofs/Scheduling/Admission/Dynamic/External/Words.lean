-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Profile
import Vive.Core.Native.ScalarC.Hosted.Contract

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Core.Native.ScalarC.Hosted (Catalog Ports arguments produce)
open Vive.C.Scalar.Foreign (Reply Words Host)
open Interleaving

namespace WordService
abbrev Service (σ : Type) := String → Words → σ → Option Reply × σ

def delivered (send : Service σ) : Host σ := fun name args state reply last => send name args state = (some reply,last)

def commit (ps : Ports) (args : Slots) (m : Memory) (r : Reply) : Effect := ⟨r.ok,produce ps args r,m⟩

/-- A word supplier receives exactly the staged ABI inputs.
    It may change host state while waiting. Unbound symbols
    remain pending. Its reply publishes the declared exit. -/
def poll (frames : Catalog) (service : Service σ) : Poller σ
  | .external name, args, m, state =>
    match frames name with
    | none => .ok (none,state)
    | some ps =>
      let pair := service name (arguments ps args) state
      .ok (pair.1.map (commit ps args m),pair.2)
  | _,_,_,state => .ok (none,state)

theorem issued (frames : Catalog) (service : Service σ) :
    immediate (poll frames service) = Native.ScalarC.Hosted.oracle frames (delivered service) := by
  funext leaf args m h out k
  apply propext
  cases leaf <;> try simp [immediate,poll,Native.ScalarC.Hosted.oracle]
  case external sym =>
    cases found : frames sym
    · simp
    rename_i ps
    cases res : service sym (arguments ps args) h with
    | mk r state =>
      cases r <;> simp [delivered,commit,res,and_assoc,eq_comm,and_comm]

private theorem ok (frames : Catalog) (service : Service σ) : (poll frames service leaf args m h).isOk := by
  cases leaf <;> try rfl
  case external sym => simp only [poll]; cases frames sym <;> rfl

theorem accepts (frames : Catalog) (service : Service σ) : Runnable.Accepts p names (driver (poll frames service)) := by
  intro q _ native args _ m host
  obtain ⟨_,leaf⟩ := Option.isSome_iff_exists.mp native
  simp [driver,leaf,ok]

def covers (frames : Catalog) (p : Checked) := p.procs.all fun q => decide (Native.ScalarC.Hosted.Consistent frames q)

theorem covered (h : covers frames p) : Native.ScalarC.Hosted.Covers frames p :=
  fun q mem => of_decide_eq_true (List.all_eq_true.mp h q mem)

end WordService

end ViveProofs.Scheduling.Admission.Dynamic.External
