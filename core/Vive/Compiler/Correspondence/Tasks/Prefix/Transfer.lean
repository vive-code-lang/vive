-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Prefix.Plan
import Vive.Compiler.Correspondence.Tasks.Prefix.Read

namespace Vive.Compiler.Correspondence.Tasks.Prefix
open Core Reference

open Partition (Inputs threshold)

def Exit.sends (c : Exit) (position : Nat) := c.args[position]?.bind (fun i => c.row[i]?.join)

def Exit.arguments (c : Exit) (slots : Slots) := (c.args.map (slots[·]!)).toArray

abbrev Exit.pivots (c : Exit) (s : Plan) :=
  ∀ i : Fin s.children.length, c.sends (1+i.val) = some (.value (s.children[i.val].window.pivot s.dir))

theorem Exit.read {c : Exit} (read : Knows v c.row slots) (sent : c.sends i = some cell) :
    (c.arguments slots)[i]? = some (some (cell.get v)) := by
  unfold sends at sent
  cases h : c.args[i]? with
  | none => simp [h] at sent
  | some idx =>
    simp [h] at sent
    simp [arguments,h,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,read.cell idx cell sent]

theorem Exit.inputs {c : Exit} {s : Plan} (ne : s.children ≠ []) (root : c.sends 0 = some .bytes)
    (points : c.pivots s) (read : Knows v c.row slots) (fits : s.fits v) :
    Inputs (targets s.children) (finalJob s.foreground) c.args.length v.base (c.arguments slots)
      ((ranges v s.children).map (threshold s.dir)) := by
  refine ⟨by simp [arguments],by simp [ranges,targets],?_,?_⟩
  · intro i hi
    simp [Partition.rootSlot,targets,ne] at hi
    cases hi
    exact c.read read root
  · intro i pivot h
    have iFit : i < s.children.length := by simpa [ranges] using (List.getElem?_eq_some_iff.mp h).1
    have eq : threshold s.dir (s.children[i].window.interval v) = pivot := by simpa [ranges,iFit] using h
    have order := ((s.fits_iff.mp fits).2 s.children[i].window
      (by simp [windows]; exact .inl ⟨s.children[i],List.getElem_mem iFit,rfl⟩)).1
    simpa [Cell.get,Test.pivot_get order,eq,Library.word] using c.read read (points ⟨i,iFit⟩)

/-- Compare every authored scalar with its origin in the selected
    call, following the physical operands through each launch. -/
abbrev Records (s : Plan) (c : Exit) (tree : Partition.Tree p dir jobs fore q n) :=
  ∀ (i : Fin s.workers.length) (j : Fin s.workers[i.val].captures.length),
    (tree.origin i.val j.val).bind c.sends = s.workers[i.val].captures[j.val].map Cell.value

def Exit.retains (c : Exit) (v : Values) (inputs : Slots) :=
  ∀ (idx : Nat) cell, c.sends idx = some cell → inputs[idx]? = some (some (cell.get v))

theorem Records.captured {s : Plan} {c : Exit} {tree : Partition.Tree p dir jobs fore q n}
    (h : Records s c tree) (captures : c.retains v inputs) (payloads : tree.received inputs task) :
    s.captured v task := by
  intro i j x hit
  have eq := h i j
  rw [hit] at eq
  cases idx : tree.origin i.val j.val <;> simp [idx] at eq
  exact payloads _ _ _ _ idx (captures _ _ eq)

structure Setup (s : Plan) (p : Checked) (q : CheckedProc) where
  free : q.decl.capabilities.entry.used = false
  entry : q.decl.name = s.name
  args : q.decl.args.map (·.name) = s.args
  nonempty : s.children ≠ []
  path : Reached q 0 (initial q s.inputs s.root)
  guards : path.tests = s.guards
  linked_ : linked s.dir (.literal 0) .extent s.children s.foreground = true
  root : path.exit.sends 0 = some .bytes
  cuts : path.exit.pivots s
  helper : Interleaving.Body p path.exit.name
  call : Capabilities.callCut q path.exit.pc helper.proc.decl = Interleaving.plainCut
  tree : Partition.Tree p s.dir (targets s.children) (finalJob s.foreground) helper.proc path.exit.args.length
  records : Records s path.exit tree

def setup [DecidableEq Instr] (s : Plan) (p : Checked) (q : CheckedProc) : Result (Setup s p q) := do
  let path ← examine q s.inputs s.root
  let helper ← Partition.ordinary p path.exit.name
  if h : q.decl.capabilities.entry.used = false ∧ q.decl.name = s.name ∧ q.decl.args.map (·.name) = s.args ∧
      s.children ≠ [] ∧ path.tests = s.guards ∧ linked s.dir (.literal 0) .extent s.children s.foreground = true ∧
      path.exit.sends 0 = some .bytes ∧ path.exit.pivots s ∧
      Capabilities.callCut q path.exit.pc helper.proc.decl = Interleaving.plainCut then
    let tree ← Partition.tree p s.dir (targets s.children) (finalJob s.foreground) helper.proc path.exit.args.length
    let ⟨free,name,abi,ne,guards,links,root,cuts,plain⟩ := h
    if h : Records s path.exit tree then return ⟨free,name,abi,ne,path,guards,links,root,cuts,helper,plain,tree,h⟩
    throw "worker arguments differ from the source captures"
  throw "the selected task preflight differs from the declared domains, windows or cuts"

end Vive.Compiler.Correspondence.Tasks.Prefix
