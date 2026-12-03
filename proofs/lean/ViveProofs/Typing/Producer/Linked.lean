-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Aggregates

/-! Mask fidelity across calls to any described signature. Each
    actual call in the source uses the formal slots and ordinary exits
    of the declaration in the published graph. Recursion is allowed. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing

instance : Decidable (Names d) := by unfold Names; infer_instance
instance : Decidable (StablePolicy code) := by unfold StablePolicy; infer_instance
instance : Decidable (Unbounded d op) :=
  decidable_of_iff (d.childWindows.isEmpty = true ∨ coordinates op = false) (by simp [Unbounded])

def ReadyWrite (d : Proc) (op : Op) :=
  Plain.localOp op ∧ Unbounded d op ∧ Stationary d op ∧ (Unrooted d ∨ Created d op ∨ Check.Flow.Product.composite op)

instance : Decidable (ReadyWrite d op) := by unfold ReadyWrite; infer_instance

def linkedOp (d : Proc) (op : Op) := !primitive op || decide (ReadyWrite d op)

def LinkedBody (q : CheckedProc) := Names q.decl ∧ StablePolicy q.code ∧ Every q.code (linkedOp q.decl)

def LinkedProgram (p : Checked) := ∀ q ∈ p.procs, body q → LinkedBody q

instance : Decidable (LinkedBody q) := by unfold LinkedBody; infer_instance
instance : Decidable (LinkedProgram p) := by unfold LinkedProgram; infer_instance

theorem LocalBody.linked (h : LocalBody q) : LinkedBody q := by
  refine ⟨h.roots.names,h.policy.2,?_⟩
  intro pc op y n hit
  simp [linkedOp,ReadyWrite,h.roots,h.operations _ _ _ _ hit,h.bounds _ _ _ _ hit,h.roots.stationary]

theorem LinkedBody.write {pc : Nat} (h : LinkedBody q) (prim : primitive op) (hit : q.code[pc]? = some (.step op y n)) :
    ReadyWrite q.decl op := by
  simpa [linkedOp,prim] using h.2.2 _ _ _ _ hit

theorem LinkedBody.stationary {pc : Nat} (h : LinkedBody q) (hit : q.code[pc]? = some (.step op y n)) :
    Stationary q.decl op := by
  by_cases prim : primitive op
  · exact (h.write prim hit).2.2.1
  unfold primitive at prim
  split at prim <;> first | contradiction | exact .inl rfl

theorem LinkedBody.ordinary {pc : Nat} (h : LinkedBody q) (hit : q.code[pc]? = some (.step op y n)) :
    op ≠ .bank .cleanup ∧ retire (env p q.decl plan) f op = f := by
  refine ⟨fun e => ?_,(h.stationary hit).retired⟩
  subst op
  exact Bool.noConfusion (h.write rfl hit).1

theorem LinkedBody.action {pc : Nat} (h : LinkedBody q) (sent : Issued q c t) (links : Links p q c) (r : ReadMap)
    (map : q.code[pc]? = some (.step (r.operation op) y n))
    (ready : Applicable (env p q.decl plan) (r.operation op))
    (registry : AggregateSite (env p q.decl plan) (r.operation op)) (pt : Point) (row : Check.Flow.Payload)
    (ran : Check.transfer c.scope pc held (Check.Flow.promote c (.step op y n) row).live op = .ok (a,b)) :
    a = (advance (env p q.decl plan) {pt with frame := row.live} (r.operation op) true).frame ∧
    b = (advance (env p q.decl plan) {pt with frame := row.live} (r.operation op) false).frame := by
  by_cases prim : primitive op
  · obtain ⟨ok,bound,stationary,mode⟩ := h.write ((primitive_eq r op).trans prim) map
    by_cases roots : Unrooted q.decl
    · exact sent.effect roots links.records r ok bound ready.1 pt row ran
    rcases mode.resolve_left roots with created | group_
    · exact sent.create h.1 r created stationary bound ready.1 pt row ran
    obtain ⟨schema,types⟩ := registry roots group_
    exact sent.compose links h.1 r schema group_ types stationary pt row ran
  unfold primitive at prim
  split at prim <;> try contradiction
  exact links.invokes sent h.1 r rfl ready.2 pt row ran

theorem LinkedBody.agree (h : LinkedBody q) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalAssignment (env p q.decl plan) q.code a)
    (valid : ∀ pc s op y n, a pc = some s → q.code[pc]? = some (.step op y n) →
      Applicable (env p q.decl plan) op ∧ AggregateSite (env p q.decl plan) op) :
    Agreement c (env p q.decl plan) q.code a := by
  constructor
  · intro s hit
    exact sent.start h.1 hit
  · intro pc s op r y n hit raw map
    exact links.branch sent h.2.1 best hit r raw map
  intro pc s op r y n row held a b hit _ map _ ran
  obtain ⟨shape,site⟩ := valid _ _ _ _ _ hit map
  exact h.action sent links r map shape site s row ran

theorem LinkedBody.agrees (h : LinkedBody q) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalAssignment (env p q.decl plan) q.code a) (typed : Resolved p root plan)
    (mem : q ∈ p.procs) (impl : body q) : Agreement c (env p q.decl plan) q.code a :=
  h.agree sent links best (fun _ _ _ _ _ hit map =>
    ⟨applicable_shape (shape_of_resolved typed mem impl best hit map),aggregate_of_resolved typed mem impl best hit map⟩)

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

