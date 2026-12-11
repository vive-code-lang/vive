-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Copies.Projection

namespace ViveProofs.Scheduling.Copies
open Vive.Core Reference
open Relabel

namespace Projection
variable (b : Projection copies original) {f : Machine.Frame}

theorem machine (loc : f.proc ∈ copies.procs) (run : Machine.advance copies policy f ks mem = .ok result_) :
    Machine.advance original policy (b.frame f) (b.stack ks) mem = .ok (b.next result_) := by
  have ordinary {i : Option Instr} (site : f.proc.code[f.pc]? = i)
      (same : i.map (redirect b.name) = i) (lookup : b.toRelabel.Resolves copies original i) :
      Machine.advance original policy (b.frame f) (b.stack ks) mem = .ok (b.next result_) := by
    have fetch : (b.proc f.proc).code[f.pc]? = f.proc.code[f.pc]? := by rw [b.code _ loc,site,same]
    rw [b.toRelabel.machine fetch (site.symm ▸ lookup),run]
    rfl
  cases got : f.proc.code[f.pc]? with
  | none => exact ordinary got rfl trivial
  | some ins =>
    cases ins <;> try exact ordinary got rfl trivial
    case step op yes no =>
      cases op <;> try exact ordinary got rfl trivial
      case call name types args windows =>
        simp only [Machine.advance,frame,b.code _ loc,got,Option.map,redirect] at run ⊢
        obtain ⟨input,pre,done⟩ := Result.bind_ok run
        simp only [pre,pure_bind]
        cases input with
        | none => cases done; rfl
        | some pair =>
          obtain ⟨_,_⟩ := pair
          obtain ⟨dest,found,done⟩ := Result.bind_ok done
          simp only [b.resolves found,b.header]
          split at done <;> try contradiction
          rename_i local_
          cases done
          simp [local_,b.resolves found,b.header,bind,Except.bind,pure,Except.pure,b.entry]
          rfl

end Projection
end ViveProofs.Scheduling.Copies
