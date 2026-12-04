-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Hosted
import ViveProofs.Renderer.Hosted
import ViveProofs.Renderer.Optimization

/-! Observe the selected source's complete provider execution at its
    public arity, including the final heap and the provider state. -/
namespace ViveProofs.Exports.Hosted
open Vive.Core Reference
open Vive.C.Scalar.Foreign (Service responses)
open Renderer.Optimization (Observation)
variable (s : Surface.Selected input text registry root)

def project (len : Nat) (r : Option (Bool × Slots)) : Observation :=
  r.map fun (b,slots) => (b,(List.range len).map fun i => slots[i]!)

def Observed (arity : Nat) (policy : RunPolicy) (svc : Service σ) (args : Slots) (m : Memory) (st : σ)
    (obs : Observation) (out : Memory) (last : σ) :=
  ∃ result, Specification.Completed s.whole.meaning root policy (serviceOracle s.graph svc) args m st result out last ∧
    project arity result = obs

theorem retained_result {arity : Nat} (found : s.graph.findProc? root = some q) (len : q.decl.args.length = arity) :
    Observed s arity policy svc args m st = Renderer.Hosted.Original s.graph root policy (responses svc) args m st := by
  funext obs out last
  apply propext
  simp only [Observed,Specification.completed_iff s.whole]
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

end ViveProofs.Exports.Hosted
