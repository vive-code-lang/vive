-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Linked
import Vive.Core.Native.Lowering
import Vive.Core.Reference.FrameOccupancy.Composition

namespace Vive.Core.Native.ObjectC
open Reference.FrameOccupancy.Composition (Failure)
abbrev Check := Except Failure

structure Site where
  pc : Nat
  op : Op
  yes : Nat
  no : Nat

def site : Instr × Nat → Option Site
  | (.step (.object op) y n,pc) => some ⟨pc,op,y,n⟩
  | _ => none

def uses (q : CheckedProc) := q.code.any (· matches .step (.object _) ..)
def applicable (p : Checked) := p.procs.any uses

def sites (q : CheckedProc) := q.reachable.map (List.filterMap site)
def count (l : Lowering) := (l.workerFrames.map fun f => ((sites f.proc).toOption.getD []).length).sum

def Has (e : Emitter) (u : C.TranslationUnit) (s : Site) :=
  Nonempty (Linked e u (e.toModule.symbol e.proc.decl.name) s.pc s.op s.yes s.no)

def Complete (e : Emitter) (u : C.TranslationUnit) :=
  ∃ xs, sites e.proc = .ok xs ∧ ∀ x ∈ xs, Has e u x

def Covers (l : Lowering) (u : C.TranslationUnit) :=
  ∀ f ∈ l.workerFrames, Complete (l.emitter f) u

def visit {P : α → Prop} (test : (v : α) → Check (PLift (P v))) :
    (xs : List α) → Check (PLift (∀ v ∈ xs, P v))
  | [] => .ok ⟨by simp⟩
  | v :: xs => do
    let head ← test v
    let rest ← visit test xs
    return ⟨by
      intro x h
      rcases List.mem_cons.mp h with rfl | more
      · exact head.down
      · exact rest.down _ more⟩

def validateWorker (t : Index u) (e : Emitter) : Check (PLift (Complete e u)) := do
  let name := e.proc.decl.name
  match found : sites e.proc with
  | .error why => .error ⟨name,none,why⟩
  | .ok xs =>
    let proof ← visit (P := Has e u) (fun s =>
      match link t (e.toModule.symbol name) e s.pc s.op s.yes s.no with
      | .error msg => .error ⟨name,some s.pc,msg⟩
      | .ok c => .ok ⟨⟨c⟩⟩) xs
    return ⟨⟨xs,found,proof.down⟩⟩

def validate (l : Lowering) (u : C.TranslationUnit) : Check (PLift (Covers l u)) :=
  let t := prepare u
  visit (fun f => validateWorker t (l.emitter f)) l.workerFrames

structure Issued (l : Lowering) where
  unit : C.TranslationUnit
  rendered : l.render = .ok unit
  workers : Covers l unit

def verify (l : Lowering) (root : String) : Check (Issued l) :=
  match h : l.render with
  | .error why => .error ⟨root,none,why⟩
  | .ok u => do return ⟨u,h,(← validate l u).down⟩

variable {l : Lowering} {u : C.TranslationUnit} {f : Optimizer.Workers.Frame}

theorem Covers.linked (all : Covers l u) (frame : f ∈ l.workerFrames) (chosen : f.proc.reachable = .ok rows)
    (lookup : (.step (.object op) y n,pc) ∈ rows) :
    Nonempty (Linked (l.emitter f) u ((l.emitter f).toModule.symbol f.proc.decl.name) pc op y n) := by
  obtain ⟨xs,eq,cert⟩ := all _ frame
  change sites f.proc = .ok xs at eq
  rw [sites,chosen] at eq
  cases eq
  exact cert ⟨pc,op,y,n⟩ (List.mem_filterMap.mpr ⟨_,lookup,rfl⟩)

theorem Covers.site (all : Covers l u) (frame : f ∈ l.workerFrames) (chosen : f.proc.reachable = .ok rows)
    (lookup : (.step (.object op) y n,pc) ∈ rows) :
    Nonempty (Captured (l.emitter f) u.definitions ((l.emitter f).toModule.symbol f.proc.decl.name) pc op y n) := by
  obtain ⟨s⟩ := all.linked frame chosen lookup
  exact ⟨s.toCaptured⟩

/-- Any selected object instruction in the ordinary worker of the
    emitted translation unit executes with the reference outcome. -/
theorem Issued.exec (u : Issued l) (frame : f ∈ l.workerFrames) (code : f.proc.reachable = .ok rows)
    (selected : (.step (.object op) y n,pc) ∈ rows) (args : Operands (ScalarC.homes (l.emitter f)) env slots m op) :
    ∃ s : Captured (l.emitter f) u.unit.definitions ((l.emitter f).toModule.symbol f.proc.decl.name) pc op y n,
      Paired policy (ScalarC.homes (l.emitter f)) (C.label y) (C.label n) slots m op
        (C.Objects.execAt u.unit.definitions ((l.emitter f).toModule.symbol f.proc.decl.name) (C.label pc) s.emitted.certificate.ctx env m.regions) := by
  obtain ⟨s⟩ := u.workers.site frame code selected
  exact ⟨s,s.exec args⟩

theorem Covers.step (h : Covers l u) (frame : f ∈ l.workerFrames) (code : f.proc.reachable = .ok rows)
    (selected : (.step (.object op) y n,pc) ∈ rows) (args : Operands (ScalarC.homes (l.emitter f)) env slots m op) :
    Paired policy (ScalarC.homes (l.emitter f)) (C.label y) (C.label n) slots m op
      (C.Objects.step u ((l.emitter f).toModule.symbol f.proc.decl.name) (C.label pc) env m.regions) := by
  obtain ⟨b⟩ := h.linked frame code selected
  exact b.exec args

end Vive.Core.Native.ObjectC
