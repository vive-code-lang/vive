-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Region.Walk

/-!
# Entry and publication of a reduction

The actual procedure arguments carry the original views and words,
the typed scalar inputs and a vacant destination. The declared
locals contain a vacant provider result. Publication in the
final frame changes exactly the declared output in its argument
prefix, which is the portion returned to an enclosing caller.
-/

namespace ViveProofs.Arithmetic.Ambient.Region

open Vive Core Reference
open Vive.Core.Reference.Ambient.Region
variable {d : Plan} {x : Vive.Core.Reference.Ambient.Region.Input} {pt : Point d} {s : Slots} {q : CheckedProc}

@[simp] theorem length (d : Plan) (x : Vive.Core.Reference.Ambient.Region.Input) : (d.arguments x).size = d.args.length := by
  simp [Plan.arguments,Plan.ports]

theorem arity (h : d.aligned q) : d.args.length = q.decl.args.length := by
  simpa [Plan.signature] using congrArg List.length h.1.symm

theorem argument {k : PortKind} (h : d.args[i]? = some k) :
    (d.arguments x)[i]? = some ((k.tag i).eval (d.start x)) := by
  simp [Plan.arguments,Plan.ports,List.getElem?_zipIdx,h]

theorem at_port {k : PortKind} (h : d.args[i]? = some k) : (i,k.tag i) ∈ d.ports := by
  apply List.mem_of_getElem? (i := i)
  simp [Plan.ports,List.getElem?_zipIdx,h]

theorem at_index {pair : Nat × Atom} (h : pair ∈ d.ports) :
    ∃ k, d.args[pair.1]? = some k ∧ pair.2 = k.tag pair.1 := by
  obtain ⟨⟨k,i⟩,appears,rfl⟩ := List.mem_map.mp h
  obtain ⟨_,bounded,same⟩ := List.mem_zipIdx appears
  simp at bounded same
  exact ⟨k,by simp [bounded,same],rfl⟩

theorem stable {pair : Nat × Atom} {a b : Point d} (same : a.x = b.x) (hit : pair ∈ d.ports) : pair.2.eval a = pair.2.eval b := by
  obtain ⟨k,_,eq⟩ := at_index hit
  rw [eq]
  cases k <;> simp [PortKind.tag,Atom.eval,same]

theorem stable_context {pair : Nat × Atom} {a b : Point d} (same : a.x = b.x) (hit : pair ∈ d.context) : pair.2.eval a = pair.2.eval b := by
  rcases List.mem_append.mp hit with port | row
  · exact stable same port
  cases found : d.row with
  | none => simp [found] at row
  | some j =>
    have eq : pair = (j,Atom.row) := by simpa [found] using row
    subst pair
    simp [Atom.eval,same]

theorem entered (a : d.aligned q) : State (d.start x) q (entrySlots q (d.arguments x)) d.intro := by
  have total : (entrySlots q (d.arguments x)).size = q.decl.slots.length := by
    simp [entrySlots,Proc.slots,arity a]
  refine ⟨total,?_⟩
  intro pair member
  rcases List.mem_cons.mp member with rfl|used
  · have inside : d.next < (entrySlots q (d.arguments x)).size := total ▸ a.2.2.2.1
    have loc : (d.arguments x).size ≤ d.next := by simpa using a.2.2.1
    have vacant := entry_vacant (proc := q) loc (by simpa only [length] using a.2.2.2.2)
    rw [getElem?_pos (entrySlots q (d.arguments x)) d.next inside] at vacant
    change (entrySlots q (d.arguments x))[d.next]? = some none
    rw [getElem?_pos (entrySlots q (d.arguments x)) d.next inside]
    exact congrArg some vacant
  · obtain ⟨k,which,value⟩ := at_index used
    have before := (List.getElem?_eq_some_iff.mp which).1
    rw [entrySlots,Array.getElem?_append_left (by simpa using before),argument which,value]

def published (d : Plan) (x : Vive.Core.Reference.Ambient.Region.Input) (v : IEEE.Raw d.p) := (d.arguments x).set! d.output (some (d.outputs v))

def placed (pt : Point d) (dest : Nat) (tag : Atom) := (d.arguments pt.x).set! dest (tag.eval pt)

private theorem positioned (h : Holds pt s (d.ports.put (dest,tag))) (inside : i < d.args.length) :
    s[i]? = (placed pt dest tag)[i]? := by
  unfold placed
  by_cases dst : i = dest
  · subst i
    have val := h (dest,tag) (.head _)
    simpa [Atom.eval,inside] using val
  have which : d.args[i]? = some d.args[i] := getElem?_pos d.args i inside
  have mem := at_port which
  have use_ : (i,d.args[i].tag i) ∈ (d.ports.put (dest,tag)) := by
    simp [Facts.put,mem,dst]
  have val := h _ use_
  rw [stable (a := pt) (b := d.start pt.x) rfl mem] at val
  simp [Ne.symm dst,argument which,val]

theorem placement (h : Holds pt s (d.ports.put (dest,tag))) :
    s.extract 0 d.args.length = placed pt dest tag := by
  apply Array.ext_getElem?
  intro i
  by_cases inside : i < d.args.length
  · have hit := positioned h inside
    have at_ : i < (placed pt dest tag).size := by simp [placed,inside]
    have lt : i < s.size := by rw [getElem?_pos (placed pt dest tag) i at_] at hit; exact (Array.getElem?_eq_some_iff.mp hit).1
    rw [Array.getElem?_extract,if_pos (by omega),Nat.zero_add]
    exact hit
  · rw [Array.getElem?_extract,if_neg (by omega),Array.getElem?_eq_none (by simp [placed]; omega)]

theorem observed (h : Holds pt s d.observation) (inside : i < d.args.length) :
    s[i]? = (published d pt.x pt.value)[i]? := positioned h inside

theorem exposed (h : Holds pt s d.observation) : s.extract 0 d.args.length = published d pt.x pt.value := placement h

end ViveProofs.Arithmetic.Ambient.Region
