-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Service.Outcomes.Profiles
import ViveProofs.Concurrency.Communication.Service.Outcomes.Source
import Vive.Compiler.Service.Worker.Outcomes.Results

/-!
# Equality of the permitted service responses

Check native samples as a cover of all source returns, and source
samples as a cover of all native returns. The samples use actual
scheduler runs under each launch configuration.
-/
namespace ViveProofs.Concurrency.Communication.Service.Outcomes

open Vive.Core Reference Interleaving
open Vive.Compiler.Service
open Vive.Runtime.Service (RunOptions)
open Interference.Full (Stock)

open Vive.Compiler.Service.Worker.Outcomes (Samples Source Native)
open Vive.Compiler.Service.Worker (Backend backend)
open Vive.C.Service.Body.Scheduling (Profile)

def covered (src : Source p) (tgt : Native) (xs : Samples) (cfg : RunOptions) :=
  check (monitor src (tgt.observed xs cfg)) cfg xs.budget [src.start]

def profiles (src : Source p) (tgt : Native) (xs : Samples) : Launch.Profiles {} (covered src tgt xs) [] :=
  Worker.Outcomes.sample (tgt.read xs.budget) (tgt.inspect xs.budget) xs.routes {} (fun part vals _ fixed =>
    scan (monitor src vals) xs.budget part fun more ok sub yes =>
      Launch.Profiles.single more ok (fun cfg hit => by
        have bag : tgt.observed xs cfg = vals := fixed cfg (sub cfg hit)
        simp only [covered,bag]
        exact yes cfg hit)) []

def Included (x : Source p) (y : Native) :=
  ∀ {cfg ts s h b w}, x.run cfg ts = .ok (.returned s h b,w) →
    ∃ r, x.answer (Scheduler.report s h b w) = .ok r ∧ y.Permits cfg r

theorem Included.permits (ok : Included x y) (got : x.Permits cfg r) : y.Permits cfg r := by
  obtain ⟨_,_,_,_,_,ran,reply⟩ := got
  obtain ⟨_,same,seen⟩ := ok ran
  cases Except.ok.inj (same.symm.trans reply)
  exact seen

def verify (src : Source p) (tgt : Native) (xs : Samples) : Result (PLift (Included src tgt)) := do
  let ok ← conditions src
  let ps := profiles src tgt xs
  if yes : ps.values.all Prod.snd then
    return ⟨by
      intro cfg ts s h b w got
      obtain ⟨u,mem,eq⟩ := ps.complete cfg
      have all := eq.trans (List.all_eq_true.mp yes u mem)
      obtain ⟨r,found,encoded⟩ := receipt ok.down all got
      exact ⟨r,encoded,tgt.realizes found⟩⟩
  throw "reference orders exceed the sampled native outcomes or the search budget"

structure Certificate (c : Product p trusted opts) (model : Backend := backend c.unit) (profile : Profile := .fine) where
  forward : Worker.Outcomes.Certificate c model profile
  backward : Included forward.source forward.target

def certify (c : Product p trusted opts) (source native : Samples) (model : Backend := backend c.unit)
    (profile : Profile := .fine) : Result (Certificate c model profile) := do
  let upper ← Worker.Outcomes.certify c source model profile
  let lower ← verify upper.source upper.target native
  return ⟨upper,lower.down⟩

end ViveProofs.Concurrency.Communication.Service.Outcomes
