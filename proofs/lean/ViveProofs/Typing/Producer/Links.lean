-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Join.Formation
import Vive.Core.Check.Anchors
import Vive.Core.Check.CallBoundary
import ViveProofs.Typing.Producer.Images
import Vive.Core.Check.MethodNames
import Vive.Core.Check.ProcedureNames
import ViveProofs.Typing.Producer.Cleanup
import ViveProofs.Typing.Producer.Exits
import ViveProofs.Typing.Producer.Records
import ViveProofs.Typing.Producer.Operands
import ViveProofs.Typing.Producer.Forwarding
import ViveProofs.Typing.Producer.TablePolicy
import Vive.Compiler.Check
import ViveProofs.ControlFlow

/-! Ordinary admission checks a body against the signatures and exit
    policy of the procedures ultimately published with that body. -/
namespace ViveProofs.Typing.Producer

open Vive.Core
open Typing (env body)

def predicate (g : Vive.Core.Typing.Env) (code : Array Instr) :=
  VacantSuffix.possible (VacantSuffix.analyze code g.plan (g.caller.mayRefuse g.withoutErr))

structure Links (p : Checked) (q : CheckedProc) (c : Check.Flow.Config) : Prop where
  graph : ControlFlow.Graph q.code
  origins : Names q.decl
  exits : ExitNames q.decl
  retained : Retained q.decl
  scope : ∀ plan, Check.Join.Source (env p q.decl plan)
  operands : ∀ plan, ResolvedCode (env p q.decl plan) c.code
  records : Check.SameLookup c.scope.program.records p.records
  anchors : ∀ r ∈ p.records, Typing.Anchors r
  roles : Typing.PairRoles p.records
  calls : Admission.Binds c.scope.program p
  names : ∀ d ∈ c.scope.program.procs, (d.args.map (·.name)).Nodup
  inputs : ∀ d ∈ c.scope.program.procs, Vive.Core.Typing.Described c.scope.program.records d
  policy : ∃ plan, c.possible = predicate (env p q.decl plan) c.code ∧
    (∀ known, Supply.Includes (supported p q known) plan.contains) ∧ (Sparse q.decl → Tables.Agrees q.code plan (CallFrame.infer p))

def Published (p : Checked) := ∀ q ∈ p.procs, body q → ∃ c t, Issued q c t ∧ Links p q c

theorem publishes {o : Admission.Origin} (made : o.Produces source concrete exclude p)
    (names : (p.procs.map (·.decl.name)).Nodup) (methods : p.methods.Unique) : Published p := by
  intro q mem impl
  obtain ⟨d,decl,b,t,resolved,frame,sent⟩ := emitted_frame made mem impl
  let raw := o.candidate b
  obtain ⟨leaf,method⟩ := Bool.and_eq_true_iff.mp impl
  have graph := (ControlFlow.produced made mem leaf (by simpa using method)).toGraph
  have local_ : q.LocalBody := by simpa [Typing.body,CheckedProc.LocalBody] using impl
  have origins := Names.produced made mem
  refine ⟨o.config raw,t,sent,graph,origins,ExitNames.produced made mem,Retained.produced made mem,
    fun _ => Check.Join.Source.produced made mem local_,fun _ => candidate_operands made decl resolved frame,?_,?_,?_,made.binds,
    fun _ mem => Check.declaration_args_distinct made.declarations mem,fun _ mem => Check.declaration_origins made.declarations mem,?_⟩
  · rw [made.image,Methods.inherit_records,ByteLiterals.intern_records]
    exact Check.declaration_lookup made.declarations
  · rw [made.image,Methods.inherit_records,ByteLiterals.intern_records]
    exact fun _ mem => Check.declaration_anchors made.declarations mem
  · rw [made.image,Methods.inherit_records,ByteLiterals.intern_records]
    exact Check.declaration_roles made.declarations
  let plan := o.batch.plan raw
  have quiet := quiet_names (d:=q.decl) (plan:=plan) made names methods
  refine ⟨plan,?_,?_,Tables.agreed made names decl resolved frame⟩
  · change VacantSuffix.possible (VacantSuffix.analyze raw.code plan (raw.input.mayRefuse o.batch.withoutErr.contains)) = _
    rw [quiet]
    rfl
  intro known key hit
  obtain ⟨sparse,valid,need,found⟩ := supported_iff.mp hit
  exact promised made names decl resolved frame sparse valid need found

theorem Links.initial (links : Links p q c) :
    Check.MergeableFrame (env p q.decl plan).slots (Typing.entry (env p q.decl plan)) :=
  (links.scope plan).initial

theorem Links.produces {pc : Nat} (links : Links p q c) (made : Issued q c t)
    (fetch : q.code[pc]? = some (.step op y n)) : Check.Produces (env p q.decl plan) op :=
  (links.scope plan).produces (made.resolved (links.operands plan) fetch).resolved

theorem check_published (hit : check program = .ok q) : Published q := by
  obtain ⟨_,made⟩ := check_bodies hit
  exact publishes made (check_unique hit) (check_methodNames hit)

theorem recheck_published {img : KeyLower.ConcreteImage} (hit : img.recheck = .ok q) : Published q := by
  obtain ⟨_,made⟩ := img.recheck_bodies hit
  exact publishes made (img.recheck_unique hit) (img.recheck_methodNames hit)

theorem modules_published (hit : Vive.Compiler.check modules configure = .ok p) : Published p := by
  obtain ⟨_,_,hit⟩ := Result.bind_ok hit
  obtain ⟨_,_,hit⟩ := Result.bind_ok hit
  exact check_published hit

theorem files_published (hit : Vive.Compiler.fromFiles files configure = .ok p) : Published p := by
  obtain ⟨_,_,hit⟩ := Result.bind_ok hit
  exact modules_published hit

theorem source_published (hit : Vive.Compiler.fromSource text = .ok p) : Published p := by
  obtain ⟨_,_,hit⟩ := Result.bind_ok hit
  exact modules_published hit

theorem Links.feasible (h : Links p q c) (sent : Issued q c t) (stable : StablePolicy q.code (supported p q plan))
    (best : Vacancies.PrincipalFacts (env p q.decl plan) q.code a) (hit : a pc = some f) (r : ReadMap)
    (source : c.code[pc]? = some (.step op y n)) (target : q.code[pc]? = some (.step (r.operation op) y n)) :
    c.possible pc op = Producer.feasible (env p q.decl plan) pc f (r.operation op) := by
  obtain ⟨pre,eq,known,_⟩ := h.policy
  rw [eq]
  exact stable.agrees (known plan) supported_plan sent.graph best hit r source target

/-- Calls either carry a preservation proof for every observed
    occurrence, or consult the exact claims inferred for this graph. -/
def FramePolicy (p : Checked) (q : CheckedProc) (plan : CallFrame.Plan) :=
  StablePolicy q.code (supported p q plan) ∨ Tables.Matching q.code (CallFrame.infer p) plan

theorem FramePolicy.inferred (p : Checked) (q : CheckedProc) : FramePolicy p q (CallFrame.infer p) :=
  .inr (Tables.Matching.refl _ _)

theorem Links.frame_policy (h : Links p q c) (sent : Issued q c t) (policy : FramePolicy p q plan)
    (best : Vacancies.PrincipalFacts (env p q.decl plan) q.code a) (hit : a pc = some f) (r : ReadMap)
    (source : c.code[pc]? = some (.step op y n)) (target : q.code[pc]? = some (.step (r.operation op) y n)) :
    c.possible pc op = Producer.feasible (env p q.decl plan) pc f (r.operation op) := by
  rcases policy with stable | matches_
  · exact h.feasible sent stable best hit r source target
  obtain ⟨pre,eq,_,known⟩ := h.policy
  rw [eq]
  exact Tables.Matching.feasible sent (sent.resolved (h.operands plan))
    (fun sparse => (known sparse).matching.trans matches_) best hit source target

theorem Links.branch (h : Links p q c) (sent : Issued q c t) (policy : FramePolicy p q plan)
    (best : PrincipalAssignment (env p q.decl plan) q.code a) (atPC : a pc = some s) (r : ReadMap)
    (source : c.code[pc]? = some (.step op y n)) (target : q.code[pc]? = some (.step (r.operation op) y n)) :
    c.possible pc op = Vive.Core.Typing.refuses (env p q.decl plan) pc s (r.operation op) := by
  exact h.frame_policy sent policy (Vacancies.principal_facts best)
    (show Vacancies.project a pc = some s.vacancy by simp [Vacancies.project,atPC]) r source target

end ViveProofs.Typing.Producer
