-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Tuple.Services.Status
import ViveProofs.Exports.Authority
import ViveProofs.Exports.Hosted

/-! The lexical meaning accepted by the surface reader and the
    exact public C request under an arbitrary sufficient grant list.
    Both executions include the final synchronous provider state. -/
namespace ViveProofs.ABI.Tuple.Services
open Vive.Core Reference
open Vive.C.Scalar.Foreign (Service responses)
open Vive.Compiler.ValueABI (Words entryArgs)
open Vive.Compiler.ValueABI.Rendered.Services (Call Profiled)
open Vive.Compiler.Rendered.Authority (Preview)
open Vive.Core.Native.ScalarC.Hosted (catalog Supplies)
open Renderer.Optimization (Observation)
variable {svc : Service σ} (s : Surface.Selected input text registry root)

def project (len : Nat) (r : Option (Bool × Slots)) : Observation :=
  r.map fun (b,slots) => (b,(List.range len).map fun i => slots[i]!)

def Retained (n k : Nat) (policy : RunPolicy) (svc : Service σ) (w : Words) (m : Memory) (st : σ)
    (obs : Observation) (out : Memory) (last : σ) :=
  ∃ result, Specification.Completed s.whole.meaning root policy (Exports.Hosted.serviceOracle s.graph svc)
      (entryArgs n (n+k) w) m st result out last ∧ project (n+k) result = obs

theorem retained (found : s.graph.findProc? root = some q) (len : q.decl.args.length = n+k) :
    Retained s n k policy svc w m st = Source s.graph root n k policy svc w m st := by
  funext obs out last
  apply propext
  simp only [Retained,Specification.completed_iff s.whole]
  constructor
  · rintro ⟨_,⟨q,stop,lookup,ran,rfl⟩,eq⟩
    cases Option.some.inj (found.symm.trans lookup)
    refine ⟨_,_,lookup,ran,?_⟩
    rw [len]
    cases stop <;> exact eq
  · rintro ⟨q,stop,lookup,ran,eq⟩
    cases Option.some.inj (found.symm.trans lookup)
    refine ⟨_,⟨_,_,lookup,ran,rfl⟩,?_⟩
    rw [len] at eq
    cases stop <;> exact eq

theorem original (c : Call s.graph tgt root n k style action) :
    Retained s n k policy svc w m st = Source s.graph root n k policy svc w m st :=
  retained s c.certified.chain.selected c.original.1

abbrev Correspondence (n k : Nat) (style : Bool) (policy : RunPolicy) (svc : Service σ) (w : Words) (m : Memory) (st : σ) :=
  Agreement (Retained s n k policy svc w m st) n k style m

variable (host : Supplies (catalog s.graph) (responses svc))
include host

theorem source (c : Call s.graph tgt root n k style action) (objects : Objects (adapter c) dst caller)
    (ranges : DestinationsOK (adapter c) dst) :
    Correspondence s n k style policy svc w m st dst caller (run c svc w dst caller st) := by
  rw [Correspondence,original s c]
  exact correspondence c host objects ranges

theorem source_profile (c : Profiled s.graph tgt root n k style action) (macros : Vive.C.Scalar.Preprocessor.Macros)
    (objects : Objects (adapter c.cold) dst caller) (ranges : DestinationsOK (adapter c.cold) dst) :
    Correspondence s n k style policy svc w m st dst caller (selected action macros svc (args w n) dst caller st) := by
  rw [Correspondence,original s c.cold]
  exact profiled c macros host objects ranges

theorem permitted (v : Preview req input s.graph root) (given : v.names ⊆ permits)
    (c : Call s.graph tgt root n k style (.ok v.product))
    (objects : Objects (adapter c) dst caller) (ranges : DestinationsOK (adapter c) dst) :
    (req.withGrants permits).emit input root = .ok c.product ∧
      Correspondence s n k style policy svc w m st dst caller (run c svc w dst caller st) :=
  ⟨(Exports.Authority.includes v s.reachableNamed given).trans c.emitted,source s host c objects ranges⟩

theorem granted (v : Preview req input s.graph root) (given : v.names ⊆ permits)
    (c : Profiled s.graph tgt root n k style (.ok v.product)) (macros : Vive.C.Scalar.Preprocessor.Macros)
    (objects : Objects (adapter c.cold) dst caller) (ranges : DestinationsOK (adapter c.cold) dst) :
    Correspondence s n k style policy svc w m st dst caller
      (selected ((req.withGrants permits).emit input root) macros svc (args w n) dst caller st) := by
  rw [Exports.Authority.includes v s.reachableNamed given]
  exact source_profile s host c macros objects ranges

end ViveProofs.ABI.Tuple.Services
