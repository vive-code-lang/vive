-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallTree.Portable
import Vive.Core.Instantiation.Reader

/-! Check the ordinary call closure against an operation
    profile. The default accepts operations that can be
    replayed on any private memory. -/
namespace Vive.Core.Reference.Interleaving.CallTree

open Machine (Frame findProc)

def accepts (names : List String) (op : Op) (profile : Op → Bool := portable) := match op with
  | .call name .. => names.contains name
  | op => profile op

def allowed (names : List String) (size : Nat) (ins : Instr) (profile : Op → Bool := portable) := match ins with
  | .ret _ | .fault => true
  | .jump dst => decide (dst < size)
  | .step op y n => accepts names op profile && (y < size && n < size)

def body (names : List String) (q : CheckedProc) (profile : Op → Bool := portable) :=
  0 < q.code.size && q.code.toList.all (allowed names q.code.size · profile)

def ready (p : Checked) (names : List String) (profile : Op → Bool := portable) :=
  names.all (fun name => (p.findProc? name).any fun q => q.decl.nativeLeaf.isSome || body names q profile)

structure Selection (p : Checked) (root : String) (profile : Op → Bool := portable) where
  names : List String
  member : root ∈ names
  check : ready p names profile

def select? (p : Checked) (name : String) (profile : Op → Bool := portable) : Option (Selection p name profile) := do
  let jobs ← (p.reachableInstances name).toOption
  let names := jobs.map (·.name)
  if h : name ∈ names ∧ ready p names profile then some ⟨names,h.1,h.2⟩ else none

def Position (names : List String) (f : Frame) (profile : Op → Bool := portable) := body names f.proc profile ∧ f.pc < f.proc.code.size

variable {f : Frame}

theorem enter (ok_ : ready p names profile) (h : name ∈ names) (loc : findProc p name = .ok q)
    (none_ : q.decl.nativeLeaf.isNone) : Position names (Machine.frame q args) profile := by
  have ok := List.all_eq_true.mp ok_ name h
  have hit : p.findProc? name = some q := by rw [Checked.findProc?_eq]; exact Provider.resolved loc
  have n : q.decl.nativeLeaf = none := Option.isNone_iff_eq_none.mp none_
  simp only [hit,Option.any_some,n,Option.isSome_none,Bool.false_or] at ok
  exact ⟨ok,of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1⟩

theorem Position.valid (h : Position names f profile) (site : f.proc.code[f.pc]? = some ins) : allowed names f.proc.code.size ins profile :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp h.1).2 ins (Array.mem_toList_iff.mpr (Array.mem_of_getElem? site))

theorem Position.found (h : Position names f profile) (site : f.proc.code[f.pc]! = ins) : f.proc.code[f.pc]? = some ins := by
  rw [getElem?_pos f.proc.code f.pc h.2,← getElem!_pos f.proc.code f.pc h.2,site]

theorem Position.edge (h : Position names f profile) (site : f.proc.code[f.pc]? = some (.step op y n)) :
    accepts names op profile ∧ ∀ b s, Position names (next f y n b s) profile := by
  obtain ⟨permit,choices⟩ := Bool.and_eq_true_iff.mp (h.valid site)
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp choices
  refine ⟨permit,fun b _ => ⟨h.1,?_⟩⟩
  cases b
  · exact of_decide_eq_true r
  · exact of_decide_eq_true l

theorem Change.accepted (act : Change policy decl slots m op out) (ok : accepts names op profile) : profile op := by
  cases op <;> try exact ok
  cases act with
  | value raw => cases raw
  | denied no => cases no
  | scheduled bad _ => cases bad

end Vive.Core.Reference.Interleaving.CallTree
