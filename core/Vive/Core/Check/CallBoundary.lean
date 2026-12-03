-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallableOrder
import Vive.Core.Check.Names
import Vive.Core.Check.Declared.Origins
import Vive.Core.Check.Nominals

/-! The callable name, parameters, formal slot states and exits used
    in source transfer are the ones published for the allocated body.
    The checker can attach structural forget evidence to a formal. -/
namespace Vive.Core.Admission

def parameter (s : Slot) := {s with derivedForget := none}

def callBoundary (d : Proc) := {contract d with args := d.args.map parameter}

theorem boundary_contract (d : Proc) : callBoundary (contract d) = callBoundary d := rfl

theorem boundary_declared (rs : List Record) (d : Proc) :
    callBoundary (declaredContract rs d) = callBoundary d := by
  unfold declaredContract
  split
  · rfl
  have same : (d.args.map (Slot.resolveUses rs)).map parameter = d.args.map parameter := by
    rw [List.map_map]
    rfl
  simp only [contract,callBoundary,uses,same]

theorem Origin.Produces.signatures {o : Origin} (h : o.Produces program concrete exclude p) :
    p.procs.map (fun q => callBoundary q.decl) = o.source.procs.map callBoundary := by
  have eq := congrArg (List.map callBoundary) h.contracts
  simpa only [List.map_map,Function.comp_def,boundary_contract,boundary_declared] using eq

private theorem find_project (f : α → Proc) (xs : List α) (n : String) :
    findDecl? (xs.map f) Proc.name n = (findDecl? xs (Proc.name ∘ f) n).map f := by
  rw [findDecl?_eq,findDecl?_eq,List.find?_map]; rfl

/-- Lookup commutes with projection even when a name is absent. -/
def Binds (raw : Program) (p : Checked) :=
  ∀ n, (findDecl? raw.procs Proc.name n).map callBoundary = (p.findProc? n).map (callBoundary ∘ CheckedProc.decl)

theorem Origin.Produces.binds {o : Origin} (h : o.Produces program concrete exclude p) : Binds o.source p := by
  intro n
  have eq := congrArg (fun xs => findDecl? xs Proc.name n) h.signatures.symm
  simp only [find_project] at eq
  exact eq

theorem Binds.find (ok : Binds raw p) (hit : Check.findProc raw name = .ok d) :
    ∃ q, p.findProc? name = some q ∧ callBoundary q.decl = callBoundary d := by
  have source : findDecl? raw.procs Proc.name name = some d := by
    unfold Check.findProc at hit
    cases eq : findDecl? raw.procs Proc.name name <;> simp_all
  have got := ok name
  rw [source] at got
  exact Option.map_eq_some'.mp got.symm

open Typing

theorem arity_eq (same : callBoundary d = callBoundary q) : d.args.length = q.args.length := by
  simpa [callBoundary] using congrArg (fun d : Proc => d.args.length) same

@[simp] theorem boundary_args : (callBoundary d).args = d.args.map parameter := rfl
@[simp] theorem boundary_arg_names (d : Proc) :
    (d.args.map parameter).map (·.name) = d.args.map (·.name) := by rw [List.map_map]; rfl

theorem parameter_inputLaw {d : Proc} {slot : Slot} :
    InputLaw rs (callBoundary d) (parameter slot) ↔ InputLaw rs d slot := by
  constructor
  · intro h
    refine ⟨h.retained,?_,h.product⟩
    have roots := h.names
    rw [boundary_args,boundary_arg_names] at roots
    exact roots
  intro h
  refine ⟨h.retained,?_,h.product⟩
  rw [boundary_args,boundary_arg_names]
  exact h.names

theorem boundary_described : Described rs (callBoundary d) ↔ Described rs d := by
  simp only [Described,boundary_args,List.forall_mem_map,parameter_inputLaw]

private theorem boundary_formalRoots (d : Proc) (s : Slot) :
    formalRoots (callBoundary d) args (parameter s) = formalRoots d args s := by
  unfold formalRoots
  rw [boundary_args,boundary_arg_names]
  rfl

theorem boundary_capture (d : Proc) (slot : Slot) :
    capture g (callBoundary d) args i (parameter slot) ok = capture g d args i slot ok := by
  unfold capture
  simp only [boundary_formalRoots]
  rfl

theorem boundary_frame (d : Proc) : callFrame g s (callBoundary d) args ok = callFrame g s d args ok := by
  unfold callFrame callWrites
  rw [boundary_args,List.zip_map_right,List.filterMap_map]
  simp only [Prod.map,Function.comp_def,boundary_capture,id_eq]

theorem callFrame_eq (same : callBoundary raw = callBoundary target) :
    Typing.callFrame g s raw args ok = Typing.callFrame g s target args ok := by
  rw [←boundary_frame raw,←boundary_frame target,same]

private theorem translated (records : Check.SameLookup rs ts) (h : Described rs d) : Described ts d := by
  intro s mem
  obtain ⟨borrow,names,product⟩ := h s mem
  exact ⟨borrow,names,fun nil => product ((records.roots s.ty).trans nil)⟩

theorem Origin.Produces.described {o : Origin} (h : o.Produces program concrete exclude p) (mem : q ∈ p.procs) :
    Described p.records q.decl := by
  obtain ⟨d,m,eq⟩ := h.contract mem
  have same : callBoundary q.decl = callBoundary d := by
    simpa only [boundary_contract,boundary_declared] using congrArg callBoundary eq
  have source := Check.declaration_origins h.declarations m
  have law := translated (Check.declaration_lookup h.declarations) source
  rw [h.image,Methods.inherit_records,ByteLiterals.intern_records]
  apply boundary_described.mp
  rw [same]
  exact boundary_described.mpr law

end Vive.Core.Admission

namespace Vive.Core

theorem check_described (hit : check program = .ok p) (mem : q ∈ p.procs) : Typing.Described p.records q.decl := by
  obtain ⟨_,origin⟩ := check_bodies hit
  exact origin.described mem

theorem KeyLower.ConcreteImage.recheck_described {image : KeyLower.ConcreteImage} (hit : image.recheck = .ok p)
    (mem : q ∈ p.procs) : Typing.Described p.records q.decl := by
  obtain ⟨_,origin⟩ := image.recheck_bodies hit
  exact origin.described mem

end Vive.Core
