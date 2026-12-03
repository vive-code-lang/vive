-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Local
import ViveProofs.Typing.Producer.Invocations

/-! Mask fidelity across calls to any described signature. Each
    actual call in the source uses the formal slots and ordinary exits
    of the declaration in the published graph. Recursion is allowed. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing

instance : Decidable (Names d) := by unfold Names; infer_instance
instance : Decidable (StablePolicy code) := by unfold StablePolicy; infer_instance
instance : Decidable (Unbounded d op) :=
  decidable_of_iff (d.childWindows.isEmpty = true ∨ coordinates op = false) (by simp [Unbounded])

def linkedOp (d : Proc) (op : Op) := !primitive op ||
  (decide (Unrooted d) && Plain.localOp op && decide (Unbounded d op))

def LinkedBody (q : CheckedProc) := Names q.decl ∧ StablePolicy q.code ∧ Every q.code (linkedOp q.decl)

def LinkedProgram (p : Checked) := ∀ q ∈ p.procs, body q → LinkedBody q

instance : Decidable (LinkedBody q) := by unfold LinkedBody; infer_instance
instance : Decidable (LinkedProgram p) := by unfold LinkedProgram; infer_instance

theorem LocalBody.linked (h : LocalBody q) : LinkedBody q := by
  refine ⟨h.roots.names,h.policy.2,?_⟩
  intro pc op y n hit
  simp [linkedOp,h.roots,h.operations _ _ _ _ hit,h.bounds _ _ _ _ hit]

theorem LinkedBody.agrees (h : LinkedBody q) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalAssignment (env p q.decl plan) q.code a) (typed : Resolved p root plan)
    (mem : q ∈ p.procs) (impl : body q) : Agreement c (env p q.decl plan) q.code a := by
  constructor
  · intro s hit
    exact sent.start h.1 hit
  · intro pc s op r y n hit raw map
    exact links.branch sent h.2.1 best hit r raw map
  intro pc s op r y n row held a b hit _ map _ ran
  have shape := shape_of_resolved typed mem impl best hit map
  have allowed := h.2.2 _ _ _ _ map
  by_cases prim : primitive op
  · simp only [linkedOp,primitive_eq,prim,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at allowed
    exact sent.effect allowed.1.1 links.records r allowed.1.2 allowed.2 shape s row ran
  unfold primitive at prim
  split at prim <;> try contradiction
  exact links.invokes sent h.1 typed r rfl shape s row ran

theorem Published.linked_masks (made : Published p) (typed : Resolved p root plan) (mem : q ∈ p.procs) (impl : body q)
    (linked : LinkedBody q) (inside : pc < q.code.size) (needed : RequiredSite (env p q.decl plan) q.code pc) :
    FaithfulRow (env p q.decl plan) q pc := by
  obtain ⟨_,best⟩ := principal_of_resolved typed mem impl
  obtain ⟨_,_,sent,links⟩ := made q mem impl
  exact sent.agreement best (linked.agrees sent links best typed mem impl) inside needed

theorem Published.faithful (made : Published p) (linked : LinkedProgram p) (typed : Resolved p root plan) :
    MaskFidelity p plan :=
  fun q member real _ inside needed => made.linked_masks typed member real (linked q member real) inside needed

theorem Published.certifies (made : Published p) (linked : LinkedProgram p) :
    (certifyWith p root plan).isOk ↔ Resolved p root plan :=
  certifyWith_iff_faithful.trans ⟨And.left,fun h => ⟨h,made.faithful linked h⟩⟩

theorem check_linked (hit : Vive.Core.check input = .ok p) (linked : LinkedProgram p) :
    (certifyWith p root plan).isOk ↔ Resolved p root plan := (check_published hit).certifies linked

theorem recheck_linked {image : KeyLower.ConcreteImage} (hit : image.recheck = .ok p) (linked : LinkedProgram p) :
    (certifyWith p root plan).isOk ↔ Resolved p root plan := (recheck_published hit).certifies linked

theorem files_linked (hit : Vive.Compiler.fromFiles files configure = .ok p) (linked : LinkedProgram p) :
    (certify p root).isOk ↔ Resolved p root (CallFrame.infer p) := (files_published hit).certifies linked

theorem source_linked (hit : Vive.Compiler.fromSource text = .ok p) (linked : LinkedProgram p) :
    (certify p root).isOk ↔ Resolved p root (CallFrame.infer p) := (source_published hit).certifies linked

end ViveProofs.Typing.Producer
