-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Retained.Headers
import ViveProofs.Packages.Retained.Scalar
import ViveProofs.Inputs.Scalar.Agreement

/-! An imported read-only permission must name a position of the
    provided worker. This property follows the actual body and
    header selected by coalescing, through loading and rebasing. -/
namespace ViveProofs.Packages.Retained
open Vive.Core Vive.Compiler.Package
open Inputs.Scalar (provider? Bounded)
open Inputs (Uniform)

def Fits (q : Proc) (abi : LinkedWorker) := ∀ i ∈ abi.readOnly, i < q.args.length
def Attached (q : Proc) := ∀ w, provider? q = some w → Fits q w.toLinkedWorker

structure Sized (m : Member) : Prop where
  advertised : Fits m.signature m.abi
  supplied : ∀ b, m.body = some b → Attached b.decl

def Supplied (units : List Vive.Compiler.Package.Unit) := ∀ m ∈ Loaded.members units, Sized m

theorem Frame.attached (f : Frame q d) (h : Attached d) : Attached q := by
  intro w e i m
  have read : provider? d = some w := by unfold provider?; rw [←f.2]; exact e
  rw [f.1]
  exact h w read i m

private theorem select (h : Supplied units) (found : retainedMember? (Loaded.members units) n = some m) : Sized m := by
  let cs := Loaded.candidates (Loaded.members units) n
  change Member.retain? cs = some m at found
  obtain ⟨q,at_,rfl⟩ := Option.map_eq_some.mp found
  have first : q ∈ cs := List.mem_of_getElem? (by rw [←List.head?_eq_getElem?]; exact at_)
  refine ⟨(h _ (List.mem_filter.mp first).1).advertised,?_⟩
  intro b m
  obtain ⟨q,from_,body⟩ := List.exists_of_findSome?_eq_some m
  exact (h q (List.mem_filter.mp from_).1).supplied b body

private theorem opened {m : Member} (h : Sized m) : Attached (Loaded.restored img pool m).decl := by
  unfold Loaded.restored Loaded.opened
  cases x : m.body
  · intro w e i slot
    cases Option.some.inj e
    exact h.advertised i slot
  · exact h.supplied _ x

theorem Supplied.bounded (h : Supplied units) (done : link units = .ok p) : Bounded p := by
  intro n q w read hit
  obtain ⟨img,pool,valid⟩ := Loaded.linked done
  rw [valid.find] at read
  obtain ⟨m,yes,rfl⟩ := Option.map_eq_some.mp read
  exact opened (select h yes) _ hit

theorem uniform (b : NativeWorkers.Basis p ns trust pub w g v) (plain : w.named = []) (known : Bounded p) : Uniform w.graph := by
  refine ⟨by rw [b.renamed]; rfl,?_,?_⟩
  · intro n r x get h
    obtain ⟨q,m,_,_,rfl⟩ := Reselection.origin b plain get
    have live := ((Reselection.original (Reselection.selected b plain)).mp m).2
    exact known _ q _ (Instances.procedure_iff.mp live) h
  · intro n q x read supplied
    have local_ := entire b plain read
    have leaf := (Inputs.Scalar.provider_iff q.decl).mp supplied
    have no : ¬q.LocalBody := by simp [CheckedProc.LocalBody,leaf]
    rcases (CheckedProc.allReachable_iff q).mp local_ with c|empty_
    · exact (no c.1).elim
    · simpa using empty_.2

end ViveProofs.Packages.Retained
