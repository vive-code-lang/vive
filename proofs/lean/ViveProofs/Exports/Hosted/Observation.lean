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

def ObservedWith (arity : Nat) (policy : RunPolicy) (oracle : Provider.Oracle σ) (args : Slots) (m : Memory) (st : σ)
    (obs : Observation) (out : Memory) (last : σ) :=
  ∃ result, Specification.Completed s.whole.meaning root policy oracle args m st result out last ∧
    project arity result = obs

theorem retained_with {arity : Nat} (found : s.graph.findProc? root = some q) (len : q.decl.args.length = arity) :
    ObservedWith s arity policy oracle args m st = Vive.Compiler.Optimization.Outcome s.graph root policy oracle args m st := by
  funext obs out last
  apply propext
  simp only [ObservedWith,Specification.completed_iff s.whole]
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

/-- Interpret the Reference observations in closed C proofs at the
    selected program’s declared arity. -/
theorem retained_closed (found : s.graph.findProc? root = some q) :
    Renderer.Optimization.Completed s.graph q policy args m obs final ↔
      ObservedWith s q.decl.args.length policy Provider.closed args m () obs final () := by
  rw [retained_with s found rfl]
  exact Renderer.Optimization.completed_iff found

abbrev Observed (arity : Nat) (policy : RunPolicy) (svc : Service σ) :=
  ObservedWith s arity policy (serviceOracle s.graph svc)

theorem retained_result {arity : Nat} (found : s.graph.findProc? root = some q) (len : q.decl.args.length = arity) :
    Observed s arity policy svc args m st = Renderer.Hosted.Original s.graph root policy (responses svc) args m st :=
  retained_with s found len

end ViveProofs.Exports.Hosted
