-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Specialization.Image

/-! Declaration provenance across cloning, structural-key generation, rechecking and pruning. -/
namespace ViveProofs.Diagnostics.Specialization
open Vive.Core

open Signatures (Retains Linked Links FaultAt)

/-- The source of a declaration in an instantiated program. The
    structural-key library is itself read by the production frontend. -/
inductive Input (program : Program) : Program → Prop
  | submitted : Input program program
  | bundled (found : Vive.Frontend.fromFiles KeySources.files = .ok lib) : Input program lib.program

private def library := match Vive.Frontend.fromFiles KeySources.files with
  | .ok d => d.program.procs
  | .error _ => []

def catalog (p : Program) := p.procs ++ library

private theorem parent {p : Program} (mem : d ∈ catalog p) : ∃ q, Input p q ∧ d ∈ q.procs := by
  rcases List.mem_append.mp mem with direct|builtin
  · exact ⟨p,.submitted,direct⟩
  cases hit : Vive.Frontend.fromFiles KeySources.files <;> simp [library,hit] at builtin
  exact ⟨_,.bundled hit,builtin⟩

private theorem original {p : Program} (h : Linked p.procs out) : Linked (catalog p) out := by
  cases h with
  | ordinary h => exact .ordinary h
  | derived parent mem keep => exact .derived parent (List.mem_append_left _ mem) keep

theorem image {o : Admission.Origin} (accepted : o.Produces p concrete excluded g)
    (built : KeyLower.ConcreteImage.build g root inst requests = .ok img) : Links (catalog p) img.program.procs := by
  intro w member
  cases producer accepted built member with
  | copy source => exact original source.linked
  | template _ read parent shape => exact .derived _ (List.mem_append_right _ (by simpa [library,read] using parent)) shape
  | direct _ shape =>
    apply Linked.ordinary
    intro row mem
    obtain ⟨i,hit⟩ := Array.mem_iff_getElem?.mp mem
    exact shape.noFault hit

theorem keyless {o : Admission.Origin} (accepted : o.Produces p concrete excluded g)
    (site : Sites.FaultRow g root target pc) (no : site.recheck.keys = []) : Nonempty (FaultAt p target.decl pc) := by
  obtain ⟨raw⟩ := Signatures.concrete site
  have built := site.recheck.built
  rw [no] at built
  have src := keylessImage accepted built _ raw.member
  exact (src.after raw.related).linked.faultAt site.current site.words

/-- The host fault belongs to a declaration in its original checker
    input or the bundled library, with the same source identity. -/
theorem origin {o : Admission.Origin} (accepted : o.Produces p concrete excluded g)
    (site : Sites.FaultRow g root target pc) :
    ∃ program, Input p program ∧ Nonempty (FaultAt program target.decl pc) := by
  obtain ⟨raw⟩ := Signatures.concrete site
  have prior := (image accepted site.recheck.built _ raw.member).after raw.related
  obtain ⟨src,mem,kept,idx,row,hit,eq⟩ := prior.source site.current site.words
  obtain ⟨program,input_,member⟩ := parent mem
  refine ⟨program,input_,⟨⟨src,member,kept,idx,row,hit,?_,site.line,site.current,eq⟩⟩⟩
  exact (congrArg Line.words eq).trans site.words

end ViveProofs.Diagnostics.Specialization
