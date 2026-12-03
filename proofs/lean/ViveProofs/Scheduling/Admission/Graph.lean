-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Denials
import Vive.Core.Reference.Machine

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical (denyOp)

/-- Replay can select a whole dispatch worker or an individual
    launch instruction in a worker shared by multiple scopes. -/
structure Gate where
  worker : String
  pc : Option Nat := none
  deriving DecidableEq, Repr

def Gate.whole (worker : String) : Gate := {worker}
def Gate.here (worker : String) (pc : Nat) : Gate := ⟨worker,some pc⟩

abbrev Mask := List Gate
def Mask.all (names : List String) : Mask := names.map Gate.whole

instance : Coe String Gate := ⟨Gate.whole⟩
instance : Coe (List String) Mask := ⟨Mask.all⟩

def conditional (q : CheckedProc) :=
  (List.range q.code.size).all fun i => !q.decl.body[i]!.totalFork

def Mask.touches (ds : Mask) (q : CheckedProc) := ds.any (·.worker == q.decl.name) && conditional q

def Mask.picks (ds : Mask) (name : String) (pc : Nat) :=
  ds.any fun gate => gate.worker == name && gate.pc.getD pc == pc

def Mask.rejects (ds : Mask) (q : CheckedProc) (pc := 0) :=
  ds.touches q && ds.picks q.decl.name pc

@[simp] theorem Mask.rejects_all (names : List String) :
    Mask.rejects names q pc = (names.contains q.decl.name && conditional q) := by
  change (Mask.all names).rejects q pc = _
  simp only [Mask.all,Gate.whole,Mask.rejects,Mask.touches,Mask.picks,List.any_map,Function.comp_def,Option.getD_none,beq_self_eq_true,Bool.and_true]
  apply Bool.eq_iff_iff.mpr
  simp; exact fun hit _ => hit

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
  if ds.touches q then
    let g := q.graph
    {q with graph := SSA.Graph.ofSites (g.sites.mapIdx fun i s => if ds.picks q.decl.name i then site s else s) g.heads g.parameters g.values g.calls g.fixedInputs}
  else q

def Mask.graph (ds : Mask) (p : Checked) := {p with procs := p.procs.map ds.proc}

namespace Mask

@[simp] theorem declaration (ds : Mask) (q : CheckedProc) : (ds.proc q).decl = q.decl := by
  unfold proc
  split <;> rfl

theorem untouched (ds : Mask) (ok : ds.touches q = false) : ds.proc q = q := by simp [proc,ok]

theorem code (ds : Mask) (q : CheckedProc) (pc : Nat) :
    (ds.proc q).code[pc]? = if ds.rejects q pc then q.code[pc]?.map suppress else q.code[pc]? := by
  cases h : ds.touches q
  · simp [untouched ds h,rejects,h]
  · simp only [proc,h,↓reduceIte,CheckedProc.code,SSA.Graph.frame_eq]
    change ((q.graph.sites.mapIdx fun i s => if ds.picks q.decl.name i then site s else s).map SSA.Site.lower)[pc]? =
      if ds.rejects q pc then ((q.graph.sites.map SSA.Site.lower)[pc]?).map suppress else (q.graph.sites.map SSA.Site.lower)[pc]?
    rw [Array.getElem?_map,Array.getElem?_mapIdx,Array.getElem?_map]
    simp only [rejects,h,Bool.true_and]
    cases ds.picks q.decl.name pc <;> cases q.graph.sites[pc]? <;> simp [lowered]

theorem kept (ds : List String) (h : Mask.rejects ds q = false) : Mask.proc ds q = q := by
  apply untouched
  rw [Mask.rejects_all] at h
  change (Mask.all ds).touches q = false
  simpa [Mask.all,Mask.touches,Gate.whole,Function.comp_def] using h

theorem rewritten (ds : List String) (ok : Mask.rejects ds q = true) : (Mask.proc ds q).code = q.code.map suppress := by
  apply Array.ext_getElem?
  intro pc
  have set : Mask.rejects ds q pc = true := by simpa using ok
  rw [code,Array.getElem?_map,set];rfl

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
