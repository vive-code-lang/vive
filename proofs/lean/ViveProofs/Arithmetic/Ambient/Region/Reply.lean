-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Region.Passing
import ViveProofs.Arithmetic.Ambient.Region.Restoring
import ViveProofs.Arithmetic.Ambient.Region.Frames
import Vive.Core.Reference.Provider.Invocation

/-!
# Installing a numerical reply at the correct continuation

Dispatch at the selected Core call is equivalent to one formula
evaluation followed by the success continuation. Call movement
and restoration change only the vacant destination. Values used
by the remaining instructions retain their previous facts until
the new accumulator and index enter the next iteration.
-/

namespace ViveProofs.Arithmetic.Ambient.Region

open Vive Core Reference
open Vive.Core.Reference.Ambient.Region
open IEEE.Ambient (wordBits)
open Vive.Core.Reference.Ambient (serve)
open Vive.Core.Reference.Ambient.Formula (frame)
variable {d : Plan} {p : Checked} {q : CheckedProc} {pt : Point d} {s : Slots}
variable (code : ServiceCall d p q)

def update (s : Slots) (v : IEEE.Raw d.p) := s.set! d.next (some (.fp d.p v))

def answered (pt : Point d) (v : IEEE.Raw d.p) : Point d := {pt with value:=v}
def advanced (pt : Point d) : Point d := {pt with i:=pt.i+1}

private theorem next_inside (h : Holds pt s d.request) : d.next < s.size :=
  (Array.getElem?_eq_some_iff.mp (h (d.next,.vacant) (.tail _ (.head _)))).1

private theorem kept {pair : Nat × Atom} (v : IEEE.Raw d.p) (use_ : pair ∈ d.kept) :
    pair.2.eval (answered pt v) = pair.2.eval pt := by
  rcases List.mem_cons.mp use_ with rfl | tail
  · rfl
  rcases List.mem_append.mp tail with sample | port
  · rcases List.mem_append.mp sample with h|h <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp h <;> rfl
  · exact stable_context rfl port

include code in
theorem answered_state (h : State pt q s d.request) (v : IEEE.Raw d.p) :
    State (answered pt v) q (update (d := d) s v) d.response := by
  refine ⟨by simp [update,h.size],?_⟩
  intro pair used
  rcases List.mem_cons.mp used with rfl | prior
  · simp [update,Atom.eval,answered,next_inside h.known]
  · have different : d.next ≠ pair.1 := fun same => code.separate (List.mem_map.mpr ⟨pair,prior,same.symm⟩)
    have hit := h.known pair (.tail _ (.tail _ prior))
    simp [update,different,kept v prior,hit]

theorem advanced_state (h : State pt q s (d.invariant .advance)) : State (advanced pt) q s d.invariant := by
  refine ⟨h.size,?_⟩
  intro pair used
  simp only [Plan.invariant,Plan.bound,List.mem_cons] at used
  rcases used with rfl|rfl|rfl|port
  · exact h.known (d.counter,Atom.advance) (.head _)
  · exact h.known (d.accumulator,Atom.sum) (.tail _ (.head _))
  · exact h.known (d.next,Atom.vacant) (.tail _ (.tail _ (.head _)))
  · rw [stable_context (a := advanced pt) (b := pt) rfl port]
    exact h.known pair (.tail _ (.tail _ (.tail _ port)))

private theorem resume (h : Holds pt s d.request) (v : IEEE.Raw d.p) :
    Provider.resume ⟨q,code.call,s⟩ d.ids [] code.cont code.refused
      ⟨true,frame d.operation (wires pt) (some [wordBits v]),pt.x.mem⟩ = ⟨q,code.cont,update (d := d) s v⟩ := by
  rw [received h]
  change Machine.Frame.mk q code.cont (SlotTransfer.restored s (sources d ++ [d.next]) (reply _ _)) = _
  rw [restored_last _ _ (next_inside h)]
  rfl

variable {host : IEEE.Ambient.Formula.Host σ} {oracle : Provider.Oracle σ}

abbrev Provides (code : ServiceCall d p q) (oracle : Provider.Oracle σ) (host : IEEE.Ambient.Formula.Host σ) :=
  oracle (.ambient code.op) = serve host (.ambient code.op)

abbrev Service (code : Cycle d p q) (oracle : Provider.Oracle σ) (host : IEEE.Ambient.Formula.Host σ) := Provides code.toServiceCall oracle host

theorem invoked (host_ : Provides code oracle host) (safe : Bounded pt) (h : Holds pt s d.request) :
    At p policy oracle q code.call s pt.x.mem st stop mem last ↔
      ∃ value mid, request pt host st value mid ∧ At p policy oracle q code.cont (update (d := d) s value) pt.x.mem mid stop mem last := by
  have local_ : prepareCall s d.ids [] = .ok (some (frame d.operation (wires pt) none,[])) := by rw [SlotTransfer.prepare,sent h]
  let f : Machine.Frame := ⟨q,code.call,s⟩
  have first (n after) := Provider.Step.native_iff (f := f) (policy := policy) (oracle := oracle)
    (stack := []) (m := pt.x.mem) (host := st) (n := n) (k := after) code.invoke local_ code.resolved code.leaf
  change Provider.Execution p policy oracle f _ _ _ _ _ _ ↔ _
  rw [Provider.Execution.first]
  simp only [first,host_,serving pt code safe]
  constructor
  · rintro ⟨_,mid,⟨_,⟨v,hv,rfl⟩,rfl⟩,more⟩
    rw [resume code h] at more
    exact ⟨v,mid,hv,more⟩
  · rintro ⟨v,mid,hv,more⟩
    refine ⟨_,mid,⟨_,⟨v,hv,rfl⟩,rfl⟩,?_⟩
    rw [resume code h]
    exact more

end ViveProofs.Arithmetic.Ambient.Region
