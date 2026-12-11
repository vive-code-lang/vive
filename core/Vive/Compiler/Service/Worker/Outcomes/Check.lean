-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Outcomes.Included
import Vive.Compiler.Service.Worker.Outcomes.Source
import Vive.Compiler.Service.Worker.Schedules.Verify

/-!
# Refinement of the reference service's possible responses

Sample the reference scheduler with supplied selectors. For each
launch configuration, check that every native schedule resolves
within this set. The reference witnesses use the compiled service
entry and its exact initial world.
-/
namespace Vive.Compiler.Service.Worker.Outcomes

open Core Launch
open C.Service (Response)
open Runtime.Service (RunOptions)

open C.Service.Body.Scheduling (Profile Starts)

abbrev Probe := List Response × Option Nat

def probe (x : Source p) (y : Native) (xs : Samples) (how : Starts) (cfg : RunOptions) : Probe :=
  let values := x.observed xs cfg how
  (values,y.cost values xs.budget cfg how)

def profiles (x : Source p) (y : Native) (xs : Samples) (how : Starts := true) : Profiles {} (probe x y xs how) [] :=
  sample (x.read xs.budget how) (x.inspect xs.budget how) xs.routes {} (fun scope values _ sampled =>
    let read := Schedules.profiled (defs := y.defs) y.profile (y.accepts values) how
    Schedules.examineWith how y.defs y.main read xs.budget y.profile.granularity scope fun t n sub checked =>
      Profiles.single t (values,n) (fun cfg ok => by
        have eq : x.observed xs cfg how = values := sampled cfg (sub cfg ok)
        simp only [probe,eq,Native.cost,Native.goal,checked cfg ok])) []

structure Inclusion (x : Source p) (y : Native) (xs : Samples) (how : Starts := true) where
  explored : Profiles {} (probe x y xs how) []
  works : ∀ cfg, y.Included (x.observed xs cfg how) (Schedules.maximum explored.values) cfg how

def includeAll (x : Source p) (y : Native) (xs : Samples) (how : Starts := true) : Result (Inclusion x y xs how) :=
  let cases := profiles x y xs how
  if ok : cases.values.all (·.2.2.isSome) then
    .ok ⟨cases,fun cfg => by
      obtain ⟨r,mem,same⟩ := cases.complete cfg
      obtain ⟨n,test⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp ok r mem)
      refine y.within ((congrArg Prod.snd same).trans test) ?_
      simpa [test] using Schedules.room mem⟩
  else .error "native orders exceed the sampled reference outcomes or the search budget"

def native (model : Backend) (main : C.Service.Wrapper) (profile : Profile) : Native :=
  ⟨model.defs,main,profile⟩

structure Certificate (c : Product p trusted opts) (model : Backend := backend c.unit) (profile : Profile := .fine) (how : Starts := true)
    extends Wrapper.Image c.unit c.workers model.observe where
  source : Source c.graph
  mode : source.observe = model.observe
  samples : Samples
  evidence : Inclusion source (native model body profile) samples how

def check {c : Product p trusted opts} {model : Backend}
    (image : Wrapper.Image c.unit c.workers model.observe) (samples : Samples)
    (profile : Profile) (how : Starts) : Result (Certificate c model profile how) := do
  match h : Service.entry c.graph.declineAssembly with
  | .error msg => throw msg
  | .ok (root,grants) =>
    let src : Source c.graph := ⟨root,grants,h,model.observe⟩
    let incl ← includeAll src (native model image.body profile) samples how
    return ⟨image,src,rfl,samples,incl⟩

def certify (c : Product p trusted opts) (samples : Samples) (model : Backend := backend c.unit)
    (profile : Profile := .fine) (how : Starts := true) : Result (Certificate c model profile how) := do
  let image ← Wrapper.read c.unit c.workers model.observe
  check image samples profile how

end Vive.Compiler.Service.Worker.Outcomes
