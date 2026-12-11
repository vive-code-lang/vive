-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime.Locals

namespace Vive.Core.Reference.OctetLifetime
open Interleaving
open Hosted (SameSlots)
variable {p : Checked} {q child : CheckedProc} {i j : Nat} {live : List Nat} {s args out : Slots}

private theorem kept (proof : fixed p q i y n op) (raw : runOp policy s m op = .ok effect) :
    effect.slots[i]? = s[i]? := by
  unfold fixed at proof
  split at proof
  · obtain ⟨_,_,_,_,rfl⟩ := issue raw
    simp [Array.set!_eq_setIfInBounds,bne_iff_ne.mp proof]
  · obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok raw
    cases done
    simp [Array.set!_eq_setIfInBounds,bne_iff_ne.mp proof]
  · cases raw
    exact Range.moved_other s _ i (by simpa using proof)
  · exact Schedule.primitive_kept proof raw

theorem preserve (law : stable p q live (.step op y n)) (raw : runOp policy s m op = .ok effect) :
    Same q live s effect.slots :=
  fun i member => kept (List.all_eq_true.mp law i member) raw

theorem delegate (law : stable p q live (.step (.call name ts ids ws) y n))
    (found : Machine.findProc p name = .ok child) (parent : i ∈ watched q live)
    (passed : (i,j) ∈ ids.zipIdx) : Schedule.descriptor child j := by
  have keep := List.all_eq_true.mp law i parent
  have recipient := List.all_eq_true.mp keep (i,j) passed
  have at_ := Hosted.found found
  rw [Checked.findProc?_eq] at at_
  simpa [at_] using recipient

private theorem same_at (same : SameSlots q args out) (formal : Schedule.descriptor q j)
    (inside : j < args.size) : j < out.size ∧ out[j]! = args[j]! := by
  have eq := same j formal
  have bound : j < out.size := (Array.getElem?_eq_some_iff.mp (eq.trans (getElem?_pos args j inside))).1
  refine ⟨bound,?_⟩
  simp only [CallInventory.value_eq_join,eq]

theorem receive (law : stable p q live (.step (.call name ts ids ws) y n))
    (found : Machine.findProc p name = .ok child) (preflight : prepareCall s ids ws = .ok (some (args,parents)))
    (returned : SameSlots child args out) :
    Same q live s (restoreArgs (moveArgs s ids) ids (restoreParents parents out)) := by
  intro i h
  apply Hosted.rebind preflight
  intro j at_
  have target := delegate law found h at_
  have inside := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp at_)).1
  exact same_at returned target ((prepare_size preflight) ▸ inside)

theorem Body.arity {pc : Nat} (h : Body p q) (site : q.code[pc]? = some (.step (.call name ts ids ws) y n))
    (called : Machine.findProc p name = .ok child) : ids.length = child.decl.args.length := by
  simpa only [dispatch,Hosted.found called,Option.any_some,beq_iff_eq] using h.route site

theorem Body.native (body : Body p q) (leaf : q.decl.nativeLeaf = some provider)
    (size : args.size = q.decl.args.length) (committed : out = Provider.commit q.decl args staged tag) :
    SameSlots q args out := by
  intro j tracked
  obtain ⟨o,equal⟩ := Hosted.publishedDescriptor body.2.1 leaf tracked committed
  have i : j < args.size := by simpa [committed,Provider.commit,size] using o
  rw [getElem!_pos out j o,getElem!_pos args j i] at equal
  simp [i,o,equal]

end Vive.Core.Reference.OctetLifetime
