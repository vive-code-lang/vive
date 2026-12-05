-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Memo
import ViveProofs.Packages.Retained.Projection
import ViveProofs.Inputs.Guarantee

/-! VC-012/013/017. A retained worker ABI either inherits a supplier
    position, borrows an incoming shared reference, or preserves an
    input at every visit and either return under its provider contract. -/
namespace ViveProofs.Packages.Retained
open Vive.Core Vive.Compiler.Package
open Inputs (Distinct)

def Published (g : Checked) (members : List Member) :=
  ∀ m ∈ members, ∀ i ∈ m.abi.retained, Inputs.Position g m.signature.name i

theorem members (run : Publication.Published snap g lib hidden ms) (names : Distinct g) : Published g ms := by
  intro m member i selected
  obtain ⟨_,_,row⟩ := run.fromSource m member
  exact ((described row names).mp selected).guarantee names

theorem admitted (refines : Memo.Refines refine_)
    (ran : admit identity modules deps previous origins hidden refine_ edits symbols = .ok product) :
    ∃ combined source headers imported_ s graph,
      coalesce deps = .ok combined ∧
      Vive.Frontend.packageDeclarations modules ([combined].flatMap (·.headers)) = .ok (source,headers) ∧
      imported [combined] = .ok imported_ ∧
      checkPackage (admissionProgram (bindData source.program symbols) origins edits) imported_
        (packageMemo identity (previous.openRows source.program.records) refine_) = .ok s ∧
      Publication.Published s graph [combined] hidden product.image.members ∧
      Distinct graph ∧ Published graph product.image.members := by
  obtain ⟨u,s,h,lib,snap,g,a,b,_,c,d,_,_,_,names,pub,_⟩ := Memo.admitted refines ran
  exact ⟨u,s,h,lib,snap,g,a,b,c,d,pub,names,members pub names⟩

theorem refreshed (ok : refresh image deps = .ok result) :
    ∃ p g, Publication.Refreshed image result deps p g ∧ Distinct g ∧ Published g result.members := by
  obtain ⟨p,g,h,d,exact_⟩ := refreshes ok
  exact ⟨p,g,h,d,fun m x i mem => ((exact_ m x i).mp mem).guarantee d⟩

def Returned (g : Checked) (q : CheckedProc) (n : String) (mask : List Nat) :=
  ∀ i ∈ mask, Inputs.HoldsRef q i ∨ Inputs.Guarantee g n q i

def Issues (l : Placement) (out : LinkPlan) :=
  ∀ n b, (n,b) ∈ out.facts → ∃ q, l.workers.graph.findProc? n = some q ∧
    (q.decl.nativeLeaf = none → ∃ abi, b.body = Body.pack (opaqueBody q abi) ∧ Returned l.workers.graph q n abi.retained)

theorem issued (h : Plans.Certificate p es trust opts obj pub mode sel out l ws hs)
    (d : Distinct l.workers.graph) : Issues l out := by
  intro n b m
  obtain ⟨q,read⟩ := h.layout.installed (h.worker_request.mp (h.fact.mp m).1)
  refine ⟨q,read,?_⟩
  obtain ⟨_,_,v⟩ := h.layout.sources
  have eq : l.workers.byName[n]! = q := by
    rw [Std.HashMap.getElem!_eq_get!_getElem?,v.lookup,Typing.Contracts.indexed,read]; rfl
  have emits_ := emits h d n b m
  rw [eq] at emits_
  intro local_
  obtain ⟨abi,body,positions⟩ := emits_ (by simp [suppliedLeaf,local_])
  refine ⟨abi,body,fun i m => ?_⟩
  obtain ⟨r,found,claim⟩ := ((positions i).mp m).guarantee d
  cases Option.some.inj (found.symm.trans read)
  rcases claim with ⟨_,leaf,_⟩|value
  · rw [local_] at leaf
    cases leaf
  · exact value

theorem promised {req : LinkRequest} (run : req.compile units = .ok out) (plain : out.specialized = false) :
    ∃ p l, link units = .ok p ∧ Receipts.before req units = .ok l ∧ Distinct l.workers.graph ∧ Issues l out := by
  obtain ⟨p,read,more⟩ := Result.bind_ok run
  obtain ⟨l,prepared,prod⟩ := Result.bind_ok more
  obtain ⟨_,_,a⟩ := Products.linked prod
  have layout := Layout.derived prepared
  obtain ⟨_,_,b⟩ := layout.sources
  have d := worker_names b (by simpa [a.specialized] using plain)
  exact ⟨p,l,read,by rw [Receipts.before,read]; exact prepared,d,issued ⟨layout,a⟩ d⟩

end ViveProofs.Packages.Retained
