-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Aggregates
import ViveProofs.Typing.Producer.Cleanup
import ViveProofs.Typing.Producer.Children

/-! Mask fidelity across calls to any described signature. Each
    actual call in the source uses the formal slots and ordinary exits
    of the declaration in the published graph. Recursion is allowed. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing

instance : Decidable (Names d) := by unfold Names; infer_instance
instance : Decidable (StablePolicy code s) := by unfold StablePolicy; infer_instance

def ReadyWrite (d : Proc) (op : Op) :=
  Unrooted d ∨ Created d op ∨ Check.Flow.Product.composite op

instance : Decidable (ReadyWrite d op) := by unfold ReadyWrite; infer_instance

def linkedOp (d : Proc) (op : Op) :=
  if Plain.localOp op then decide (ReadyWrite d op) else !primitive op || decide (Retained d)

private theorem cleanup (prim : primitive op) (plain : ¬Plain.localOp op) : op = .bank .cleanup := by
  unfold Plain.localOp at plain
  split at plain <;> first | contradiction | rfl

def StationaryBody (q : CheckedProc) := Every q.code (fun op => decide (Stationary q.decl op))

instance : Decidable (StationaryBody q) := by unfold StationaryBody; infer_instance

/-- The standalone transfer correspondence uses stationary windows.
    The full issuer can instead establish the window plan at each site. -/
def LinkedBody (q : CheckedProc) (s : Supply := noClaims) (windows : Prop := StationaryBody q) :=
  StablePolicy q.code s ∧ Every q.code (linkedOp q.decl) ∧ windows

def LinkedProgram (p : Checked) := ∀ q ∈ p.procs, body q → LinkedBody q

instance [Decidable windows] : Decidable (LinkedBody q s windows) := by unfold LinkedBody; infer_instance
instance : Decidable (LinkedProgram p) := by unfold LinkedProgram; infer_instance

theorem LinkedBody.more (h : LinkedBody q s windows) (inc : Supply.Includes s t) : LinkedBody q t windows :=
  ⟨h.1.more inc,h.2⟩

theorem LocalBody.linked (h : LocalBody q) : LinkedBody q := by
  refine ⟨StablePolicy.legacy h.policy.2,?_,fun _ _ _ _ _ => decide_eq_true h.roots.stationary⟩
  intro pc op y n hit
  simp [linkedOp,ReadyWrite,h.roots,h.operations _ _ _ _ hit]

theorem LinkedBody.write {pc : Nat} (h : LinkedBody q support windows) (plain : Plain.localOp op) (hit : q.code[pc]? = some (.step op y n)) :
    ReadyWrite q.decl op := by
  simpa [linkedOp,plain] using h.2.1 _ _ _ _ hit

theorem LinkedBody.stationary {pc : Nat} (h : LinkedBody q support) (hit : q.code[pc]? = some (.step op y n)) :
    Stationary q.decl op := of_decide_eq_true (h.2.2 _ _ _ _ hit)

theorem LinkedBody.retained {pc : Nat} (h : LinkedBody q support windows) (hit : q.code[pc]? = some (.step (.bank .cleanup) y n)) :
    Retained q.decl := by
  simpa [linkedOp,Plain.localOp,primitive] using h.2.1 _ _ _ _ hit

theorem LinkedBody.action {pc : Nat} (h : LinkedBody q support windows) (sent : Issued q c t) (links : Links p q c) (r : ReadMap)
    (raw : c.code[pc]? = some (.step op y n)) (map : q.code[pc]? = some (.step (r.operation op) y n))
    (ready : Applicable (env p q.decl plan) (r.operation op))
    (registry : AggregateSite (env p q.decl plan) (r.operation op)) (pt : Point) (row : Check.Flow.Payload)
    (promoted : Check.Flow.Retirement.Ready (env p q.decl plan) row.live (r.operation op))
    (width : row.live.size = (env p q.decl plan).slots.size)
    (ran : Check.transfer c.scope pc held (Check.Flow.promote c (.step op y n) row).live op = .ok (a,b)) :
    a = (advance (env p q.decl plan) {pt with frame := row.live} (r.operation op) true).frame ∧
    b = (advance (env p q.decl plan) {pt with frame := row.live} (r.operation op) false).frame := by
  by_cases prim : primitive op
  · by_cases plain : Plain.localOp op
    case neg =>
      cases cleanup prim plain
      exact sent.clear (h.retained map) pt row width ran
    by_cases bound : Unbounded q.decl (r.operation op)
    case neg => exact sent.child links.origins r raw map bound pt row ran
    have ok := (Plain.local_eq r op).trans plain
    have mode := h.write ok map
    by_cases roots : Unrooted q.decl
    · exact sent.effect roots links.records r ok bound ready.1 pt row ran
    rcases mode.resolve_left roots with created | group_
    · exact sent.create links.origins r created bound ready.1 pt row promoted ran
    obtain ⟨schema,types⟩ := registry roots group_
    exact sent.compose links links.origins r schema group_ types pt row ran
  unfold primitive at prim
  split at prim <;> try contradiction
  exact links.invokes sent links.origins r rfl ready.2 pt row ran

def WindowsReady (g : Env) (code : Array Instr) (at_ : Flow.AtPC) :=
  ∀ {pc : Nat} {pt op y n}, at_ pc = some pt → code[pc]? = some (.step op y n) → Check.Flow.Retirement.Ready g pt.frame op

theorem LinkedBody.agreeWith (h : LinkedBody q (supported p q plan) windows) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalAssignment (env p q.decl plan) q.code a)
    (ready : WindowsReady (env p q.decl plan) q.code a)
    (valid : ∀ pc s op y n, a pc = some s → q.code[pc]? = some (.step op y n) →
      Applicable (env p q.decl plan) op ∧ AggregateSite (env p q.decl plan) op) :
    Agreement c (env p q.decl plan) q.code a := by
  constructor
  · intro s hit
    exact sent.start links.origins hit
  · intro pc s op r y n hit raw map
    exact links.branch sent h.1 best hit r raw map
  intro pc s op r y n row held a b hit raw map fit ran
  obtain ⟨shape,site⟩ := valid _ _ _ _ _ hit map
  exact h.action sent links r raw map shape site s row ((ready hit map).narrow fit) fit.1 ran

theorem LinkedBody.agree (h : LinkedBody q (supported p q plan)) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalAssignment (env p q.decl plan) q.code a)
    (valid : ∀ pc s op y n, a pc = some s → q.code[pc]? = some (.step op y n) →
      Applicable (env p q.decl plan) op ∧ AggregateSite (env p q.decl plan) op) :
    Agreement c (env p q.decl plan) q.code a :=
  h.agreeWith sent links best (fun _ map => (h.stationary map).ready) valid

theorem LinkedBody.agrees (h : LinkedBody q) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalAssignment (env p q.decl plan) q.code a) (typed : Resolved p root plan)
    (mem : q ∈ p.procs) (impl : body q) : Agreement c (env p q.decl plan) q.code a :=
  (h.more Supply.Includes.empty).agree sent links best (fun _ _ _ _ _ hit map =>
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
