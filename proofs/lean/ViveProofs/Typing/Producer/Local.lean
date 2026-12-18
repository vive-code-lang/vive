-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Agreement
import ViveProofs.Typing.Producer.Records
import ViveProofs.Typing.Producer.Suffix
import ViveProofs.Typing.Producer.Stationary

/-! Principal occupancy and unwind masks emitted by the ordinary
    checker for a syntactic fragment with local operations. It includes
    branching, loops, scoped local loans and in-place nominal products.
    Rechecking through the concrete specialization has the same guarantee. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing
open Plain (creates localOp)

def coordinates : Op → Bool
  | .openSlice _ 0 (.reg _) (.reg _) => true
  | _ => false

theorem coordinates_eq (r : ReadMap) (op : Op) : coordinates (r.operation op) = coordinates op := by
  cases op <;> try rfl
  case destination a | object a | host a | protocol a | bank a => cases a <;> rfl
  case openSlice _ a start count => cases a <;> cases start <;> cases count <;> rfl

def Unbounded (d : Proc) (op : Op) := d.childWindows = [] ∨ coordinates op = false

instance : Decidable (Unbounded d op) :=
  decidable_of_iff (d.childWindows.isEmpty = true ∨ coordinates op = false) (by simp [Unbounded])

theorem Unbounded.window (none_ : Unbounded d (.openSlice dst src start count)) :
    ChildLoans.window? d src start count = none := by
  cases start <;> cases count <;> cases src <;> try rfl
  have nil := none_.resolve_right (by simp [coordinates])
  simp [ChildLoans.window?,nil,guard]

theorem Unbounded.creates (h : Unbounded d op) : Plain.creates d op ty = (loanSource op ty).elim .live .loan := by
  unfold Plain.creates
  split <;> try rfl
  simp [Unbounded.window h,Id.run,pure,bind]

theorem Issued.creates {ty : Ty} (sent : Issued q c t) (r : ReadMap) (bound : Unbounded q.decl (r.operation op)) :
    Plain.creates c.scope.decl op ty = Plain.creates q.decl (r.operation op) ty := by
  have raw : Unbounded c.scope.decl op := by simpa [Unbounded,sent.childWindows,coordinates_eq] using bound
  rw [bound.creates,raw.creates,Allocation.loanSource_eq r op ty]

theorem take_eq (r : ReadMap) (op : Op) : takeState g f (r.operation op) = takeState g f op := by
  cases op <;> try rfl
  case destination a | object a | host a | protocol a | bank a => cases a <;> rfl
  case unpack a fields =>
    have same : r.operation (.unpack a fields) = .unpack a fields := by
      simp [ReadMap.operation,Operation.mapOperands,Operation.traverse,Id.run,List.mapM_id,ReadMap.operand]
      exact List.map_id _
    rw [same]

theorem Issued.effect (sent : Issued q c t) (roots : Unrooted q.decl)
    (records : Check.SameLookup c.scope.program.records p.records) (r : ReadMap)
    (ok : localOp (r.operation op)) (bound : Unbounded q.decl (r.operation op))
    (apart : Plain.Apart (r.operation op)) (pt : Point) (row : Check.Flow.Payload)
    (seen : Check.Flow.Retirement.Observed c pc op y n row)
    (ran : Check.transfer c.scope pc held (Check.Flow.promote c (.step op y n) row).live op = .ok (a,b)) :
    a = (advance (env p q.decl plan) {pt with frame := row.live} (r.operation op) true).frame ∧
    b = (advance (env p q.decl plan) {pt with frame := row.live} (r.operation op) false).frame := by
  have local_ : localOp op := by rwa [Plain.local_eq] at ok
  rw [Plain.apart_eq] at apart
  have use_ := (roots.source sent).produces (sent.products (plan := plan) records)
    (s := retire (env p q.decl plan) row.live (r.operation op)) (pc := pc) (held := held) apart local_
  unfold Result.Ensures at use_
  rw [sent.retired (p:=p) (plan:=plan) (r:=r) seen] at ran
  obtain ⟨yes,no⟩ := Prod.mk.inj (use_ _ ran)
  simp only [advance]
  rw [Plain.failure ok,roots.locals.result ok,take_eq]
  refine ⟨yes.trans (Plain.run_eq r _ ?_),no⟩
  intro i
  rw [sent.ty i]
  exact sent.creates r bound

/-- Conditions on the emitted graph, decidable without running flow
    inference or consulting mask contents. -/
structure LocalBody (q : CheckedProc) : Prop where
  roots : Unrooted q.decl
  policy : LocalPolicy q.code
  operations : Every q.code localOp
  bounds : ∀ (pc : Nat) op y n, q.code[pc]? = some (.step op y n) → Unbounded q.decl op

def LocalProgram (p : Checked) := ∀ q ∈ p.procs, body q → LocalBody q

theorem LocalBody.agrees (h : LocalBody q) (sent : Issued q c t)
    (records : Check.SameLookup c.scope.program.records p.records)
    (best : PrincipalAssignment (env p q.decl plan) q.code a) (typed : Resolved p root plan)
    (mem : q ∈ p.procs) (impl : body q) : Agreement c (env p q.decl plan) q.code a := by
  constructor
  · intro s hit
    exact sent.start h.roots.names hit
  · intro pc s op r y n hit raw map
    exact sent.branch h.policy best hit r raw map
  intro pc s op r y n row held a b hit _ map _ obs ran
  exact sent.effect h.roots records r (h.operations _ _ _ _ map) (h.bounds _ _ _ _ map)
    (Plain.apart_of_shape (shape_of_resolved typed mem impl best hit map)) s row obs ran

/-- A procedure can satisfy the local fragment even when its callers
    perform interprocedural transfers. -/
theorem Emitted.local_masks (made : Emitted p) (typed : Resolved p root plan) (mem : q ∈ p.procs) (impl : body q)
    (local_ : LocalBody q) (inside : pc < q.code.size) (needed : RequiredSite (env p q.decl plan) q.code pc) :
    FaithfulRow (env p q.decl plan) q pc := by
  obtain ⟨_,best⟩ := principal_of_resolved typed mem impl
  obtain ⟨_,_,sent,records⟩ := made q mem impl
  exact sent.agreement best (local_.agrees sent records best typed mem impl) inside needed

theorem Emitted.corresponds (made : Emitted p) (local_ : LocalProgram p) (typed : Resolved p root plan) :
    Corresponds p plan := by
  intro q mem impl a best
  obtain ⟨c,t,sent,records⟩ := made q mem impl
  exact ⟨c,t,sent,(local_ q mem impl).agrees sent records best typed mem impl⟩

theorem Emitted.faithful (made : Emitted p) (local_ : LocalProgram p) (typed : Resolved p root plan) :
    MaskFidelity p plan := (made.corresponds local_ typed).faithful typed

theorem Emitted.certifies (made : Emitted p) (local_ : LocalProgram p) :
    (certifyWith p root plan).isOk ↔ Resolved p root plan :=
  certifyWith_iff_faithful.trans ⟨And.left,fun h => ⟨h,made.faithful local_ h⟩⟩

/-- Ordinary admission produces the principal masks on locally
    typable graphs. Acceptance by the independent checker is then
    equivalent to typability with arbitrary mask annotations. -/
theorem check_local (compile : Vive.Core.check program = .ok p) (local_ : LocalProgram p) :
    (certifyWith p root plan).isOk ↔ Resolved p root plan := (check_emitted compile).certifies local_

theorem recheck_local {image : KeyLower.ConcreteImage} (compile : image.recheck = .ok p) (local_ : LocalProgram p) :
    (certifyWith p root plan).isOk ↔ Resolved p root plan := (recheck_emitted compile).certifies local_

def allSteps (code : Array Instr) (p : Op → Bool) :=
  code.all fun ins => match ins with | .step op .. => p op | _ => true

theorem allSteps_iff : allSteps code p ↔ Every code p := by
  unfold allSteps
  rw [Array.all_eq_true]
  constructor
  · intro h pc op y n hit
    obtain ⟨hi,eq⟩ := Array.getElem?_eq_some_iff.mp hit
    simpa [eq] using h pc hi
  intro h i hi
  cases at_ : code[i] <;> try rfl
  exact h _ _ _ _ (by rw [getElem?_pos code i hi,at_])

instance : Decidable (Every code p) := decidable_of_iff _ allSteps_iff

private theorem facts_iff : UsesFacts code ↔ code.any VacantSuffix.seeds ∧ ¬Every code (fun op => !(literal op)) := by
  simp [UsesFacts,Every]

instance : Decidable (UsesFacts code) := decidable_of_iff _ facts_iff.symm
instance : Decidable (LocalPolicy code) := by unfold LocalPolicy; infer_instance
instance : Decidable (Unrooted d) := by unfold Unrooted; infer_instance

private theorem body_iff : LocalBody q ↔ Unrooted q.decl ∧ LocalPolicy q.code ∧ Every q.code localOp ∧
    Every q.code (fun op => q.decl.childWindows.isEmpty || !(coordinates op)) := by
  simp only [Every,Bool.or_eq_true,Bool.not_eq_true',List.isEmpty_iff]
  exact ⟨fun h => ⟨h.roots,h.policy,h.operations,h.bounds⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

instance : Decidable (LocalBody q) := decidable_of_iff _ body_iff.symm
instance : Decidable (LocalProgram p) := by unfold LocalProgram; infer_instance

end ViveProofs.Typing.Producer
