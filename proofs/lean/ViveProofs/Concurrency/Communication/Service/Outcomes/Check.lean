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
open Vive.C.Service.Body.Scheduling (Profile Starts)

def covered (src : Source p) (tgt : Native) (xs : Samples) (admitted : Bool) (how : Starts) (cfg : RunOptions) :=
  check (monitor src (tgt.observed xs cfg how) admitted) cfg xs.budget [src.start]

def profiles (src : Source p) (tgt : Native) (xs : Samples) (admitted : Bool) (how : Starts) : Launch.Profiles {} (covered src tgt xs admitted how) [] :=
  Worker.Outcomes.sample (tgt.read xs.budget how) (tgt.inspect xs.budget how) xs.routes {} (fun part vals _ fixed =>
    scan (monitor src vals admitted) xs.budget part fun more ok sub yes =>
      Launch.Profiles.single more ok (fun cfg hit => by
        have bag : tgt.observed xs cfg how = vals := fixed cfg (sub cfg hit)
        simp only [covered,bag]
        exact yes cfg hit)) []

def Included (x : Source p) (y : Native) (admitted := true) (how : Starts := true) :=
  ∀ {cfg ts s h b w}, x.run cfg ts admitted = .ok (.returned s h b,w) →
    ∃ r, x.answer (Scheduler.report s h b w) = .ok r ∧ y.Permits cfg r how

theorem Included.permits (ok : Included x y admitted how) (got : x.Permits cfg r admitted) : y.Permits cfg r how := by
  obtain ⟨_,_,_,_,_,ran,reply⟩ := got
  obtain ⟨_,same,seen⟩ := ok ran
  cases Except.ok.inj (same.symm.trans reply)
  exact seen

def verify (src : Source p) (tgt : Native) (xs : Samples) (admitted := true) (how : Starts := true) : Result (PLift (Included src tgt admitted how)) := do
  let ok ← conditions src
  let ps := profiles src tgt xs admitted how
  if yes : ps.values.all Prod.snd then
    return ⟨by
      intro cfg ts s h b w got
      obtain ⟨u,mem,eq⟩ := ps.complete cfg
      have all := eq.trans (List.all_eq_true.mp yes u mem)
      obtain ⟨r,found,encoded⟩ := receipt ok.down all got
      exact ⟨r,encoded,tgt.realizes found⟩⟩
  throw "reference orders exceed the sampled native outcomes or the search budget"

def Backward (x : Source p) (y : Native) (how : Starts) :=
  match how with
  | .fixed b => Included x y b how
  | .either => Included x y true .either ∧ Included x y false .either

theorem Backward.permits (ok : Backward x y how) (out : x.Possible cfg r how) : y.Permits cfg r how := by
  cases how with
  | fixed _ => exact Included.permits ok out
  | either =>
    obtain ⟨b,hit⟩ := out
    cases b
    · exact Included.permits ok.2 hit
    · exact Included.permits ok.1 hit

private def backward (x : Source p) (y : Native) (xs : Samples) :
    (how : Starts) → Result (PLift (Backward x y how))
  | .fixed b => verify x y xs b (.fixed b)
  | .either => do
    let yes ← verify x y xs true .either
    let no ← verify x y xs false .either
    return ⟨yes.down,no.down⟩

structure Certificate (c : Product p trusted opts) (model : Backend := backend c.unit) (profile : Profile := .fine) (how : Starts := true) where
  forward : Worker.Outcomes.Certificate c model profile how
  backward : Backward forward.source forward.target how

def certify (c : Product p trusted opts) (source native : Samples) (model : Backend := backend c.unit)
    (profile : Profile := .fine) (how : Starts := true) : Result (Certificate c model profile how) := do
  let upper ← Worker.Outcomes.certify c source model profile how
  let lower ← backward upper.source upper.target native how
  return ⟨upper,lower.down⟩

end ViveProofs.Concurrency.Communication.Service.Outcomes
