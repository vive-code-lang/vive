-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Conversion.Path
import ViveProofs.Arithmetic.Conversion.Input
import ViveProofs.Renderer.Floating.Hosted.Optimized
import ViveProofs.Renderer.Floating.Hosted.Projection
import Vive.Core.Reference.Provider.Attempt

/-! A formula checked on the original graph determines every completed
modeled C outcome when the optimized workers perform no floating arithmetic.
The entry slots hold the original raw encodings. -/
namespace ViveProofs.Renderer.Floating.Conversion
open Vive.Core Reference
open Vive.Compiler.Correspondence.Conversion (Verified Schema Interface inputs)
open Vive.IEEE (Precision Raw)
open Renderer.Floating.Hosted (OptimizedFile Emitted Environment visible visible_at optimized_bits)
open Arithmetic.Conversion (Publishes tuple supply_many program arity)
variable {s : Schema n}

theorem patterns (form : Interface d s) (precision : s.input = .fp p) (xs : List (Raw p)) (length : xs.length = n) :
    Flow.Inputs rs d (tuple (xs.map (.fp p))) := by
  refine ⟨supply_many form (by simp [length]) (by rw [precision]; rfl) ?_,?_⟩
  · intro v mem
    obtain ⟨bits,_,rfl⟩ := List.mem_map.mp mem
    rw [precision]
    exact .fp
  intro i _ x _ hit
  simp only [tuple,List.getElem?_toArray] at hit
  have member := List.mem_of_getElem? hit
  simp at member

theorem emitted_tree {root : String} {f : OptimizedFile files root}
    (form : Verified f.translation.selected.graph f.issued.proof.original s)
    (raw : f.issued.artifact.image.primitives = []) (args : Hosted.Arguments f.issued.proof xs)
    (host : Environment f.translation.selected.graph σ) (state : σ) :
    ∃ ok values, Publishes n (s.tree.eval (inputs xs)) ok values ∧ ∀ flag actual after,
      Emitted f.lowering root f.issued.artifact.image.proc.decl platform host xs state flag actual after ↔
        flag = ok ∧ actual = values ∧ after = state := by
  obtain ⟨ok,slots,ran,post⟩ := program (extra:=0) (policy:={}) (m:={}) form.program args.toInputs
  refine ⟨ok,visible f.issued.proof.original.decl slots,⟨post.1,?_⟩,?_⟩
  · rw [visible_at (by rw [arity form.interface]; omega)]
    exact post.2
  intro flag actual after
  rw [optimized_bits (m:={}) (policy:={}) f args raw host]
  constructor
  · rintro ⟨q,out,found,run,rfl⟩
    cases Option.some.inj (found.symm.trans f.issued.proof.selected)
    obtain ⟨ret,_,same⟩ := (Provider.Execution.ordinary_iff ran).mp run
    cases ret
    exact ⟨rfl,rfl,same⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨_,_,f.issued.proof.selected,Provider.Execution.of_exec ran,rfl⟩

end ViveProofs.Renderer.Floating.Conversion
