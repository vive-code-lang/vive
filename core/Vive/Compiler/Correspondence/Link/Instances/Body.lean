-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Link

/-! Multiple instances can have one named body. Compare calls by
their positions and windows, recording both actual targets. Ordinary
operations must match exactly, including located fault diagnostics. -/
namespace Vive.Compiler.Correspondence.Link.Instances
open Core Reference
abbrev Pair := String × String

def diagnostic (q : CheckedProc) (pc : Nat) :=
  let site := (q.decl.body[pc]?.map (·.location)).getD q.decl.location
  s!"{site}: fault in procedure '{q.decl.sourceName}'"

def Compatible (a b : CheckedProc) (pc : Nat) (first second : Option Instr) : Prop :=
  match first,second with
  | some (.step (.call _ _ xs ws) y z),some (.step (.call _ _ xs' ws') y' z') =>
    xs = xs' ∧ ws = ws' ∧ y = y' ∧ z = z'
  | _,_ => first = second ∧ first.bind Link.target = none ∧ (first = some .fault → diagnostic a pc = diagnostic b pc)

instance : Decidable (Compatible a b pc x y) := by unfold Compatible; split <;> infer_instance

def Body (a b : CheckedProc) :=
  a.decl.nativeLeaf = b.decl.nativeLeaf ∧ a.decl.args.length = b.decl.args.length ∧
  a.decl.locals.toArray.map Slot.byteSource = b.decl.locals.toArray.map Slot.byteSource ∧
  a.code.size = b.code.size ∧ ∀ pc ∈ List.range a.code.size, Compatible a b pc a.code[pc]? b.code[pc]?

instance : Decidable (Body a b) := by unfold Body; infer_instance

def calls (a b : CheckedProc) : List Pair :=
  (List.range a.code.size).filterMap fun pc => do
    let x ← a.code[pc]?.bind Link.target
    let y ← b.code[pc]?.bind Link.target
    return (x,y)

theorem Body.entries (h : Body a b) (args : Slots) : entrySlots a args = entrySlots b args := by
  let init := fun (source : Option ByteSource) => (source.bind (initialView args)).map Value.byteView
  have same := congrArg (fun src : Array (Option ByteSource) => args ++ src.map init) h.2.2.1
  simp only [Array.map_map] at same
  exact same

inductive Point (a b : CheckedProc) (pc : Nat) : Prop where
  | same (eq : a.code[pc]? = b.code[pc]?) (plain : a.code[pc]?.bind Link.target = none)
      (located : a.code[pc]? = some .fault → diagnostic a pc = diagnostic b pc)
  | invoke (first : a.code[pc]? = some (.step (.call left ts args windows) yes no))
      (second : b.code[pc]? = some (.step (.call right ts' args windows) yes no))
      (called : (left,right) ∈ calls a b)

theorem Body.point (h : Body a b) (pc : Nat) : Point a b pc := by
  obtain ⟨_,_,_,size,covered⟩ := h
  by_cases inside : pc < a.code.size
  · have ok := covered pc (List.mem_range.mpr inside)
    unfold Compatible at ok
    split at ok
    next first second =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ok
      refine .invoke first second (List.mem_filterMap.mpr ⟨pc,List.mem_range.mpr inside,?_⟩)
      simp [first,second,Link.target]
    next => exact .same ok.1 ok.2.1 ok.2.2
  · have left : a.code[pc]? = none := Array.getElem?_eq_none (by omega)
    have right : b.code[pc]? = none := Array.getElem?_eq_none (by omega)
    exact .same (left.trans right.symm) (by simp [left]) (by simp [left])

end Vive.Compiler.Correspondence.Link.Instances
