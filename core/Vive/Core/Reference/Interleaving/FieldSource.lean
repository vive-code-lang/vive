-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Flow
import Vive.Core.CallFrameProof
import Vive.Core.Reference.FrameOccupancy.Inventory
import Vive.Core.Reference.Interleaving.Objects

namespace Vive.Core.Reference.Interleaving.Hosted
open Objects

/-- A live field window and its parent descriptor. The selector's
    index need not stay live after the projection succeeds. -/
structure Column where
  child : Nat
  width : Nat
  slot : Nat
  size : Nat
  coordinate : Coordinate
  deriving DecidableEq

namespace Column

def Holds (c : Column) (dst n : Nat) (s : Slots) :=
  ∀ v, s[dst]! = some (.byteView v) →
    ∃ parent, s[c.slot]! = some (.byteView parent) ∧ ByteOrigin.Within (scale parent c.size) (scale v n) ∧
      c.coordinate.valid parent.start (scale v n)

private abbrev Known (row : List Column) (s : Slots) :=
  ∀ c ∈ row, c.Holds c.child c.width s

def pick (row : List Column) (dst n : Nat) :=
  row.find? fun c => c.child == dst && c.width == n

private theorem picked (h : Known row s) (chosen : pick row d n = some c) : c.Holds d n s := by
  have eq := List.find?_some chosen
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact h c (List.mem_of_find?_eq_some chosen)

private def basis (row : List Column) (a n : Nat) : Column :=
  (pick row a n).getD ⟨a,n,a,n,.start⟩

private theorem parent_ok (h : Known row s) : (basis row a n).Holds a n s := by
  unfold basis
  cases hit : pick row a n
  · exact fun v seen => ⟨v,seen,.refl _,rfl⟩
  · exact picked h hit

private def inherit (src : Column) (d n : Nat) (pos : Coordinate) :=
  if src.slot ≠ d then some {src with child := d, width := n, coordinate := src.coordinate.after pos} else none

private def issued (row : List Column) (op : Op) : Option Column :=
  match op with
  | .object (.project d a _ pr) =>
    if pr.range.stop ≤ pr.parent.layout.size then
      (basis row a pr.parent.layout.size).inherit d pr.layout.size (Coordinate.ofOp op) else none
  | .object (.view d a _ _ o) => (basis row a o.parentStride).inherit d o.childStride (Coordinate.ofOp op)
  | _ => none

private theorem put {s : Slots} {c : Column} (held : s[c.slot]! = some (.byteView parent)) (ne : c.slot ≠ c.child)
    (inside : ByteOrigin.Within (scale parent c.size) (scale w c.width))
    (loc : c.coordinate.valid parent.start (scale w c.width)) :
    c.Holds c.child c.width (s.set! c.child (some (.byteView w))) := by
  intro v value
  have bound := Ownership.inFrame value
  simp [Array.set!_eq_setIfInBounds] at bound
  simp [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,bound] at value
  cases value
  refine ⟨parent,?_,inside,loc⟩
  simpa [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,Ne.symm ne] using held

private theorem reborrow {size : Nat} (h : Known row s) (issue : (basis row a size).inherit d n pos = some c)
    (read : readByteView s a = .ok v) (part : ByteOrigin.Within (scale v size) (scale w n))
    (loc : pos.valid v.start (scale w n)) :
    c.Holds c.child c.width (s.set! d (some (.byteView w))) := by
  obtain ⟨_,held,inside,at_⟩ := parent_ok (a := a) (n := size) h _ (readByteView_iff.mp read)
  unfold inherit at issue
  split at issue <;> try contradiction
  cases issue
  exact put (c := {(basis row a size) with child := d, width := n, coordinate := (basis row a size).coordinate.after pos})
    held (by assumption) (inside.then part) (Coordinate.follow at_ part loc)

private theorem primitive (h : Known row s) (raw : runOp policy s m op = .ok out) (ok : out.ok)
    (seen : issued row op = some c) : c.Holds c.child c.width out.slots := by
  unfold issued at seen
  split at seen <;> try contradiction
  · rename_i dst src idx pr
    split at seen <;> try contradiction
    rename_i room
    obtain ⟨_,read,next⟩ := Result.bind_ok raw
    obtain ⟨_,index,_⟩ := Result.bind_ok next
    rcases projecting (policy := policy) (mem := m) (dst := dst) read index room with refused | ⟨_,done,inside,loc⟩
    · cases raw.symm.trans refused; contradiction
    cases raw.symm.trans done
    exact reborrow h seen read inside loc
  · rename_i dst src off count shape
    obtain ⟨_,read,next⟩ := Result.bind_ok raw
    obtain ⟨_,lower,next⟩ := Result.bind_ok next
    obtain ⟨_,len,_⟩ := Result.bind_ok next
    rcases opening (policy := policy) (mem := m) (dst := dst) (opening := shape) read lower len with bad | ⟨_,done,sub,at_⟩
    · cases raw.symm.trans bad; contradiction
    cases raw.symm.trans done
    exact reborrow h seen read sub at_

private def step (old : List Column) (op : Op) (ok : Bool) :=
  let writes := ScalarInputs.clobbers ok op
  let intact i := writes.any fun xs => !xs.contains i
  (if ok then issued old op else none).toList ++ old.filter (fun c => intact c.child && intact c.slot)

private def edges (q : CheckedProc) (pc : Nat) (old : List Column) :=
  CallFrame.outcomes q.code[pc]? old (step old)

private theorem edge (h : Known before s) (site : q.code[pc]? = some (.step op yes no))
    (possible : ok = true ∨ CallFrame.canRefuse op)
    (kept : ∀ i, CallFrame.keeps {} i ok op → t[i]? = s[i]?)
    (write : ok = true → ∀ c, issued before op = some c → c.Holds c.child c.width t) :
    ∃ after, ((if ok then yes else no),after) ∈ edges q pc before ∧ Known after t := by
  refine ⟨_,CallFrame.outcome site possible,?_⟩
  intro c seen
  rcases List.mem_append.mp seen with fresh | retained
  · split at fresh <;> try contradiction
    exact write ‹_› c (Option.mem_toList.mp fresh)
  obtain ⟨old,both⟩ := List.mem_filter.mp retained
  obtain ⟨dst,src⟩ := Bool.and_eq_true_iff.mp both
  simp only [← CallFrame.keeps_empty] at dst src
  intro v value
  simp only [CallInventory.value_eq_join,kept _ dst] at value
  simpa only [CallInventory.value_eq_join,kept _ src] using h c old v ((CallInventory.value_eq_join ..).trans value)

private theorem transfer (h : Known before s) (raw : RawStep q policy pc s next t) :
    ∃ after, (next,after) ∈ edges q pc before ∧ Known after t := by
  cases raw with
  | jump at_ => exact ⟨before,by simp [edges,at_],h⟩
  | op at_ raw =>
    exact edge h at_ ((runOp_outcome raw).imp_right CallFrame.allowed)
      (fun _ => CallFrame.primitive_frame raw) (fun ok _ => primitive h raw ok)
  | scheduled at_ obs =>
    exact edge h at_ (by cases obs <;> first | exact .inl rfl | exact .inr rfl)
      (fun _ => CallFrame.scheduled_frame obs) (by cases obs <;> simp [issued])
  | denied at_ why =>
    exact edge (ok := false) h at_ (by cases why <;> exact .inr rfl) (fun _ _ => rfl) (by simp)
  | windowRefused at_ => exact edge (ok := false) h at_ (.inr rfl) (fun _ _ => rfl) (by simp)
  | call at_ ok returned =>
    exact edge (ok := ok) h at_ (.inr rfl) (fun _ => CallFrame.unpassed) (by simp [issued])

private def merge (a b : List Column) := a.filter b.contains

def atPC (q : CheckedProc) (pc : Nat) : List Column :=
  let table := Analysis.forward q.code.size [] merge (edges q)
  (table.bind (Analysis.factAt · pc)).getD []

theorem checked (trace : Analysis.Visit (RawStep q policy) start pc s) (c : Column)
    (hit : pick (atPC q pc) dst n = some c) : c.Holds dst n s := by
  apply picked _ hit
  have joined {a b t} (same : merge a b == a) (h : Known b t) : Known a t := by
    rw [←eq_of_beq same]
    intro col member
    exact h col (List.contains_iff_mem.mp (List.mem_filter.mp member).2)
  unfold atPC
  cases ok : Analysis.forward q.code.size [] merge (edges q) with
  | none => simp [Known]
  | some row =>
    obtain ⟨_,where_,h⟩ := Analysis.facts_on_visit (meaning := Known) (step := RawStep q policy) ok
      (by simp [Known]) joined (fun a b => transfer a b) trace
    simpa [where_] using h

end Column
end Vive.Core.Reference.Interleaving.Hosted
