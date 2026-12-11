-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Outcomes.Startup

/-!
# Native response sets identified by source admission

The source runs its stock order under each of its two admission
policies. An independent-creation certificate checks that these
samples include all finite native responses. A second pass
witnesses each sampled response in a parsed native run.
-/
namespace Vive.Compiler.Service.Worker.Outcomes

open Core Launch
open C.Service (Response)
open Runtime.Service (RunOptions)
open C.Service.Body.Scheduling (Starts packed)

def forced (b : Bool) : Route := fun i => packed (i,b)
def votes (n : Nat) : Samples := ⟨[forced true,forced false],n⟩

private theorem read_vote (x : Source p) (b : Bool) :
    x.read n .either (forced b) cfg = x.response cfg (List.range' 0 n) b := by
  have eq : Starts.either.lanes (forced b) = id := by funext i; simp [Starts.lanes,forced]
  rw [Source.read,eq]
  simp [forced]

theorem Source.vote (x : Source p) :
    r ∈ x.observed (votes n) cfg .either ↔ ∃ b, x.response cfg (List.range' 0 n) b = some r := by
  simp [Source.observed,found,votes,List.mem_filterMap,read_vote,or_comm]

private def agrees (xs ys : List Response) := xs.all (ys.contains ·)

def paired (x : Source p) (y : Native) (xs : Samples) (cfg : RunOptions) :=
  agrees (x.observed xs cfg .either) (y.observed xs cfg .either)

private def tested (x : Source p) (y : Native) (xs : Samples) : Profiles {} (paired x y xs) [] :=
  sample (x.read xs.budget .either) (x.inspect xs.budget .either) xs.routes {} (fun d sought _ first =>
    sample (y.read xs.budget .either) (y.inspect xs.budget .either) xs.routes d fun t got sub last =>
      Profiles.single t (agrees sought got) fun cfg known => by
        have a : x.observed xs cfg .either = sought := first cfg (sub cfg known)
        have b : y.observed xs cfg .either = got := last cfg known
        rw [paired,a,b]) []

private theorem retained (ok : check (c := c) (model := model) image xs profile how = .ok a) : a.samples = xs := by
  unfold check at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Core.Result.bind_ok ok
  cases ok
  rfl

structure ByAdmission (c : Product p trusted opts) (model : Backend := backend c.unit)
    (profile : C.Service.Body.Scheduling.Profile := .fine) where
  forward : Independent c model profile
  paths : forward.samples = votes Worker.fuel
  matched : ∀ cfg, paired forward.source forward.target (votes Worker.fuel) cfg

def byAdmission {c : Product p trusted opts} {model : Backend}
    (image : Wrapper.Image c.unit c.workers model.observe) (profile : C.Service.Body.Scheduling.Profile) :
    Result (ByAdmission c model profile) :=
  match read : check (c := c) (model := model) image (votes Worker.fuel) profile .either with
  | .error msg => .error msg
  | .ok proof =>
    let checked := tested proof.source proof.target (votes Worker.fuel)
    if all : checked.values.all Prod.snd then .ok ⟨proof,retained read,fun cfg => by
      obtain ⟨u,mem,eq⟩ := checked.complete cfg
      exact eq.trans (List.all_eq_true.mp all _ mem)⟩
    else .error "a stock source admission has no matching sampled native launch"

theorem ByAdmission.exact_ (cert : ByAdmission c model profile) :
    cert.forward.target.Creates cfg r ↔ ∃ b, cert.forward.source.response cfg (List.range' 0 Worker.fuel) b = some r := by
  rw [←Source.vote]
  constructor
  · intro seen
    have hit := (cert.forward.evidence.works cfg).member (cert.forward.target.creation.mpr seen)
    rwa [cert.paths] at hit
  · intro mem
    have issued := List.all_eq_true.mp (cert.matched cfg) _ mem
    exact cert.forward.target.creation.mp (cert.forward.target.realizes (List.contains_iff_mem.mp issued))

end Vive.Compiler.Service.Worker.Outcomes
