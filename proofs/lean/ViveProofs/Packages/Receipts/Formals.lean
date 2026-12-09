-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Placement

/-! An opaque signature retains the declared argument types and cold
    flag even when the compiler renames formal slots. A worker without
    public linkage also retains the name and origin used for placement. -/
namespace ViveProofs.Packages.Receipts
open Vive.Core Vive.Compiler.Package

def source (l : Placement) (n : String) := l.workers.byName[n]!

def localName (q : Proc) := if q.linkageOrigin.isSome then none else some (q.name,q.origin)

def formals (q : Proc) := (q.args.map (·.ty),q.cold,localName q)

theorem publicTypes (q : Proc) : formals (clientSignature q) = formals q := by
  unfold clientSignature
  dsimp only
  repeat' first | rfl | split
  all_goals simp [formals,List.map_map,Function.comp_def,Id.run,localName, *]

theorem headerTypes (q : Proc) : formals (Admission.header q) = formals q := by
  simp [formals,localName,Admission.header,List.map_map,Function.comp_def]

theorem opaqueTypes (q : CheckedProc) (w : LinkedWorker) : formals (opaqueBody q w).decl = formals q.decl := by
  change formals (clientSignature (Admission.header q.decl)) = _
  rw [publicTypes,headerTypes]

def Quoted (l : Placement) := ∀ n, formals (l.facts.read n).body.decl = formals (source l n).decl

theorem quoted (h : Layout.Derived l p es trust summaries objects archive closed selection) : Quoted l := by
  intro n
  obtain ⟨_,_,fact⟩ := h.facts
  cases eq : suppliedLeaf l.workers.graph.records l.workers.byName[n]!.decl with
  | some v => rw [(fact n).installed (by simp [eq])]; rfl
  | none =>
    obtain ⟨abi,_,made⟩ := (fact n).defined eq
    rw [made]
    exact opaqueTypes _ _

def byteInput (l : Placement) (n : String) := (source l n).decl.args.any (·.ty.isByteView)
def owner (l : Placement) (n : String) := (source l n).decl.args.head?.any (·.ty == .owner)

theorem formals_eq {a b : Proc} (same : formals a = formals b) :
    a.args.any (·.ty.isByteView) = b.args.any (·.ty.isByteView) ∧
      a.args.head?.any (·.ty == .owner) = b.args.head?.any (·.ty == .owner) := by
  have has := congrArg (fun row => row.1.any Ty.isByteView) same
  have head (q : Proc) : (formals q).1.head?.any (· == .owner) = q.args.head?.any (·.ty == .owner) := by
    unfold formals; cases q.args <;> rfl
  exact ⟨by simpa [formals,Function.comp_def] using has,by rw [←head,←head,same]⟩

theorem sameImport {a b : CheckedProc} (same : formals a.decl = formals b.decl) :
    (a.decl.linkageOrigin.isSome || !externalWorker separate origin a) =
    (b.decl.linkageOrigin.isSome || !externalWorker separate origin b) := by
  have eq := (Prod.mk.inj (Prod.mk.inj same).2).2
  unfold localName at eq
  cases ha : a.decl.linkageOrigin.isSome <;> cases hb : b.decl.linkageOrigin.isSome <;>
    simp [ha,hb] at eq ⊢
  simp only [externalWorker,eq.1,eq.2]

end ViveProofs.Packages.Receipts
