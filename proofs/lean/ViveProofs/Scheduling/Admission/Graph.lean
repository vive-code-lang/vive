-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Denials
import Vive.Core.Reference.Machine

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical (denyOp)

/-- One generated dispatch procedure per lexical launch. Suppress
    its gate for a particular static replay of host decisions. -/
abbrev Mask := List String

def conditional (q : CheckedProc) :=
  (List.range q.code.size).all fun i => !q.decl.body[i]!.totalFork

def Mask.rejects (ds : Mask) (q : CheckedProc) := ds.contains q.decl.name && conditional q

def suppress : Instr → Instr
  | .step .joinStart yes no => .step denyOp yes no
  | ins => ins

private def site (s : SSA.Site) :=
  match s.lower with
  | .step .joinStart y n => {s with instruction := .step (.cmp .eq (.literal 0) (.literal 1)) y n}
  | _ => s

private theorem lowered (s : SSA.Site) : (site s).lower = suppress s.lower := by
  unfold site suppress
  split <;> rfl

def Mask.proc (ds : Mask) (q : CheckedProc) : CheckedProc :=
  if ds.rejects q then
    let g := q.graph
    {q with graph := SSA.Graph.ofSites (g.sites.map site) g.heads g.parameters g.values g.calls g.fixedInputs}
  else q

def Mask.graph (ds : Mask) (p : Checked) := {p with procs := p.procs.map ds.proc}

namespace Mask

@[simp] theorem declaration (ds : Mask) (q : CheckedProc) : (ds.proc q).decl = q.decl := by
  unfold proc
  split <;> rfl

theorem kept (ds : Mask) (ok : ds.rejects q = false) : ds.proc q = q := by simp [proc,ok]

theorem rewritten (ds : Mask) (ok : ds.rejects q = true) : (ds.proc q).code = q.code.map suppress := by
  simp only [proc,ok,↓reduceIte,CheckedProc.code,SSA.Graph.frame_eq]
  change (q.graph.sites.map site).map SSA.Site.lower = (q.graph.sites.map SSA.Site.lower).map suppress
  simp [Function.comp_def,lowered]

theorem code (ds : Mask) (q : CheckedProc) (pc : Nat) :
    (ds.proc q).code[pc]? = if ds.rejects q then q.code[pc]?.map suppress else q.code[pc]? := by
  cases h : ds.rejects q
  · rw [ds.kept h]; rfl
  · rw [ds.rewritten h,Array.getElem?_map]; rfl

private theorem find (ds : Mask) (xs : List CheckedProc) (name : String) :
    (xs.map ds.proc).find? (·.decl.name == name) = (xs.find? (·.decl.name == name)).map ds.proc := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : x.decl.name == name <;> simp [h,ih]

theorem lookup (ds : Mask) (p : Checked) (name : String) :
    (ds.graph p).findProc? name = (p.findProc? name).map ds.proc := by
  rw [Checked.findProc?_eq,Checked.findProc?_eq]
  exact find ds p.procs name

end Mask

end ViveProofs.Scheduling.Admission
