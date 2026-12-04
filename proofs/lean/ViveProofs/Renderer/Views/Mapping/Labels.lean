-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Kernel
import Vive.C.Views.Worker.Passage

/-! The physical transitions of scalar assignments and branches. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Program C.Views.Mapping
variable {w : Worker} {get : Resolver} {cs : List Saved}
variable {x : Slots} {heap : Heap}

theorem assignment (hit : w.fetch l = some (.assign p e dst)) :
    advance get w ⟨l,x,heap⟩ cs = (compute w.vars x p e).elim .undefined (fun s => .go w ⟨dst,s,heap⟩ cs) := by
  cases read : value (lookup w.vars x) e with
  | none => simp [advance,ordinary,C.Views.step,Block.eval,hit,compute,read]
  | some v =>
    cases put : putWord w.vars x p v <;> simp [advance,ordinary,C.Views.step,Block.eval,hit,compute,read,put]

theorem decision (hit : w.fetch l = some (.branch e yes no)) :
    advance get w ⟨l,x,heap⟩ cs = (test (lookup w.vars x) e).elim .undefined (fun ok => .go w ⟨if ok then yes else no,x,heap⟩ cs) := by
  cases read : test (lookup w.vars x) e <;> simp [advance,ordinary,C.Views.step,Block.eval,hit,read]

theorem localRow (row : w.fetch l = some b) (ordinary : ∀ p, b ≠ .call p) : ClosedAt get w l := by
  intro site test
  exact (ordinary site (Option.some.inj (row.symm.trans test))).elim

end ViveProofs.Renderer.Views.Mapping
