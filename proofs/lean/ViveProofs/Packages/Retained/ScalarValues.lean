-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Scalar.Simulation
import ViveProofs.Packages.Retained.ReadOnly

/-! The declared read-only interface supports the value invariant on
    its checked graph, independently of the physical calling convention. -/
namespace ViveProofs.Packages.Retained
open Vive.Core Vive.Compiler.Package
open Inputs.Scalar (Assured)

theorem Reads.assured (h : Reads g m) (ok : i ∈ m.abi.readOnly) : Assured g (m.signature.name,i) := by
  obtain ⟨q,hit,eq⟩ := h
  rw [eq,checked_iff] at ok
  exact Inputs.Scalar.obligations ok.2 hit

def Preserves (g : Checked) (m : Member) := ∀ i ∈ m.abi.readOnly, Assured g (m.signature.name,i)

theorem values (refines : Memo.Refines refine_)
    (ran : admit identity modules deps previous origins hidden refine_ edits symbols = .ok product) :
    ∃ snap graph combined, coalesce deps = .ok combined ∧ Inputs.Distinct graph ∧
      Publication.Published snap graph [combined] hidden product.image.members ∧
      ∀ m ∈ product.image.members, Reads graph m ∧ Captured graph m ∧ Preserves graph m := by
  obtain ⟨snap,graph,combined,h,d,pub,seen⟩ := captured_reads refines ran
  refine ⟨snap,graph,combined,h,d,pub,fun m mem => ?_⟩
  obtain ⟨x,y⟩ := seen m mem
  exact ⟨x,y,fun _ r => x.assured r⟩

private theorem claimed {g : Checked} (read : g.findProc? n = some q) (p : i ∈ (promisedRead g q).getD []) :
    Assured g (n,i) := by
  apply Inputs.Scalar.obligations _ read
  unfold promisedRead Inputs.Scalar.provider? at p
  by_cases given : (suppliedLeaf g.records q.decl).isSome
  · rw [if_pos given] at p
    cases e : q.decl.nativeLeaf
    · simp [e] at p
    rename_i leaf
    rw [Inputs.Scalar.examined,Inputs.Scalar.Decision,e]
    cases leaf <;> simp [e] at p
    exact p
  simp only [if_neg given,Option.getD_some,checked_iff] at p
  exact p.2

def Protected (l : Placement) (plan_ : LinkPlan) :=
  ∀ n b, (n,b) ∈ plan_.facts → ∃ q, l.workers.graph.findProc? n = some q ∧
    readPositions b = promisedRead l.workers.graph q ∧
    ∀ i ∈ (readPositions b).getD [], Assured l.workers.graph (n,i)

theorem protected_ (plan_ : Plans.Certificate p es trust opts obj pub mode sel out l ws hs)
    (d : Inputs.Distinct l.workers.graph) : Protected l out := by
  intro n b m
  obtain ⟨used,rfl⟩ := plan_.fact.mp m
  obtain ⟨q,read⟩ := plan_.layout.installed (plan_.worker_request.mp used)
  have eq := boundary_read plan_.layout d read
  exact ⟨q,read,eq,fun _ r => claimed read (eq ▸ r)⟩

theorem compiled_values {req : LinkRequest} (ran : req.compile units = .ok out) (plain : out.specialized = false) :
    ∃ p l, link units = .ok p ∧ Receipts.before req units = .ok l ∧ Inputs.Distinct l.workers.graph ∧
      Protected l out ∧ Issues l out := by
  obtain ⟨p,read,more⟩ := Result.bind_ok ran
  obtain ⟨l,prepared,prod⟩ := Result.bind_ok more
  obtain ⟨_,_,a⟩ := Products.linked prod
  have layout := Layout.derived prepared
  obtain ⟨_,_,b⟩ := layout.sources
  have d := worker_names b (by simpa [a.specialized] using plain)
  exact ⟨p,l,read,by rw [Receipts.before,read]; exact prepared,d,protected_ ⟨layout,a⟩ d,issued ⟨layout,a⟩ d⟩

end ViveProofs.Packages.Retained
