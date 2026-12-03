-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallBoundary
import Vive.Core.Check.ProcedureNames
import ViveProofs.Typing.Producer.Exits
import ViveProofs.Typing.Producer.Records
import ViveProofs.Typing.Producer.Suffix
import Vive.Compiler.Load

/-! Ordinary admission checks a body against the signatures and exit
    policy of the procedures ultimately published with that body. -/
namespace ViveProofs.Typing.Producer

open Vive.Core
open Typing (env body)

private theorem basis {d t : Proc} (site : d.body = t.body) (quiet : String → Bool) :
    d.mayRefuse quiet = t.mayRefuse quiet := by
  funext pc op
  simp only [Proc.mayRefuse,site]

def predicate (g : Vive.Core.Typing.Env) (code : Array Instr) :=
  VacantSuffix.possible (VacantSuffix.analyze code g.plan (g.caller.mayRefuse g.withoutErr))

structure Links (p : Checked) (q : CheckedProc) (c : Check.Flow.Config) : Prop where
  records : Check.SameLookup c.scope.program.records p.records
  calls : Admission.Binds c.scope.program p
  policy : ∃ plan, c.possible = predicate (env p q.decl plan) c.code

def Published (p : Checked) := ∀ q ∈ p.procs, body q → ∃ c t, Issued q c t ∧ Links p q c

theorem publishes {o : Admission.Origin} (made : o.Produces source concrete exclude p)
    (names : (p.procs.map (·.decl.name)).Nodup) (methods : p.methods.Unique) : Published p := by
  intro q mem impl
  obtain ⟨d,_,b,t,_,sent⟩ := emitted made mem impl
  let raw := o.candidate b
  refine ⟨o.config raw,t,sent,?_,made.binds,?_⟩
  · rw [made.image,Methods.inherit_records,ByteLiterals.intern_records]
    exact Check.declaration_lookup made.declarations
  let plan := o.batch.plan raw
  have bodies : raw.input.body = q.decl.body := sent.body
  have quiet := quiet_names (d:=q.decl) (plan:=plan) made names methods
  refine ⟨plan,?_⟩
  change VacantSuffix.possible (VacantSuffix.analyze raw.code plan (raw.input.mayRefuse o.batch.withoutErr.contains)) = _
  rw [basis bodies,quiet]
  rfl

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

def StablePolicy (code : Array Instr) := UsesFacts code → Every code stable

theorem StablePolicy.apply_ (h : StablePolicy code) : Compatible (env p d a) (env p d b) raw code := by
  intro r pc op y n _ hit
  refine ⟨(Allocation.mayRefuse_eq _ _ _).symm,?_⟩
  intro need i ok
  have local_ := h need _ _ _ _ hit
  rw [stable_eq] at local_
  exact keeps_eq r op local_

theorem Links.branch (h : Links p q c) (sent : Issued q c t) (stable : StablePolicy q.code)
    (best : PrincipalAssignment (env p q.decl plan) q.code a) (atPC : a pc = some s) (r : ReadMap)
    (source : c.code[pc]? = some (.step op y n)) (target : q.code[pc]? = some (.step (r.operation op) y n)) :
    c.possible pc op = Vive.Core.Typing.refuses (env p q.decl plan) pc s (r.operation op) := by
  obtain ⟨pre,eq⟩ := h.policy
  rw [eq]
  exact (stable.apply_ (a:=pre)).possible sent.graph best atPC r source target

end ViveProofs.Typing.Producer
