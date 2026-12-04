-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.ActivePolicy
import Vive.Core.Check.Declared.Permissions

/-! The direct branch of structural authorization. Without owned records,
    generic procedures, destinations or workers, disposal is a structural
    property of all slot types. Clearance additionally uses occupied-site
    evidence from the inferred principal frame. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing

private def Existing (g : Env) (op : Op) :=
  ∀ v ∈ usedBy g op, Requirements.Valid g.records v.1 v.2

def Primitive (g : Env) (op : Op) :=
  (∃ i, op = .clear i) ∨ (∃ i, op = .drop i) ∨ (∃ n ts xs ws, op = .call n ts xs ws) ∨ Existing g op

def PrimitiveUses (p : Checked) (plan : CallFrame.Plan) :=
  ∀ q ∈ p.procs, body q → ∀ pc op y no, ProcFlow.Visited q.code pc → q.code[pc]? = some (.step op y no) →
    Primitive (env p q.decl plan) op

theorem produced_primitives {o : Admission.Origin} (ok : o.Produces input mode excluded p) (plan) : PrimitiveUses p plan := by
  intro q mem _ pc op y z _ hit
  by_cases plain : Check.OperandScope.delayed op = false
  · exact .inr (.inr (.inr (fun _ claim => produced_permissions ok mem hit plain claim)))
  unfold Check.OperandScope.delayed at plain
  split at plain
  · exact .inr (.inr (.inl ⟨_,_,_,_,rfl⟩))
  · exact .inl ⟨_,rfl⟩
  · exact .inr (.inl ⟨_,rfl⟩)
  contradiction

theorem Bodies.scheduled {n : Notes} (bodies : Bodies p n.plan) (ctx : Contexts p n.plan p.procs n.frames)
    (unique : (p.procs.map (·.decl.name)).Nodup) (member : q ∈ p.procs) (impl : body q)
    (active : n.active q.decl.name pc) (read_ : q.code[pc]? = some ins) : ∃ pt, Local (env p q.decl n.plan) pt ins := by
  obtain ⟨t,lookup,_,ops⟩ := bodies.installed ctx unique member impl
  have at_ : n.point q.decl.name pc = Flow.lookup t pc := by simp [Notes.point,lookup,Flow.lookup]
  obtain ⟨pt,here⟩ := Option.isSome_iff_exists.mp active
  exact ⟨pt,ops pc pt ins (at_.symm.trans here) read_⟩

private theorem checked_uses (checked : Vive.Core.check raw = .ok p) (off : Requirements.needsInference p = false)
    (external : Requirements.External p) (member : q ∈ p.procs) :
    ∀ v ∈ declaredUses (env p q.decl plan), Requirements.Valid p.records v.1 v.2 := by
  obtain ⟨_,made⟩ := check_bodies checked
  exact fun _ h => made.declaration_permits off (external.headers made) member h

theorem Primitive.valid (off : Requirements.needsInference p = false) (nom : Typing.Nominals.Admitted p.records)
    (fields : ∀ r ∈ p.records, Nominal p.records r) (hd : Requirements.Header p.records q)
    (types : ∀ d ∈ p.procs, Signature (env p d.decl plan)) (member : q ∈ p.procs)
    (live : Local (env p q.decl plan) pt (.step op y no)) (site : Primitive (env p q.decl plan) op) :
    Existing (env p q.decl plan) op := by
  rcases site with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨_,_,_,_,rfl⟩ | done
  · intro v hit
    cases List.mem_singleton.mp hit
    exact hd.clear live
  · intro v hit
    cases List.mem_singleton.mp hit
    exact Requirements.disposal off nom fields (types q member) member i
  · intro v h
    rw [Requirements.disabled_call off types] at h
    contradiction
  exact done

private def immediate (g : Env) (q : CheckedProc) (pc : Nat) : Instr → List Permit
  | .step .joinStart .. => captures g q pc
  | .step op .. => usedBy g op
  | _ => []

theorem primitive_duties {ins : Instr} (g : Env) (n : Notes) (q : CheckedProc) (pc : Nat)
    (dispose : ∀ i, Requirements.Valid g.records .dispose (g.ty i))
    (step_ : ∀ op a b, ins = .step op a b → op ≠ .joinStart ∧ Existing g op) :
    ∀ v ∈ needs g n q pc ins, Requirements.Valid g.records v.1 v.2 := by
  intro v used
  have allowed (h : v ∈ immediate g q pc ins) : Requirements.Valid g.records v.1 v.2 := by
    unfold immediate at h
    split at h
    · exact ((step_ _ _ _ rfl).1 rfl).elim
    · exact (step_ _ _ _ rfl).2 v h
    contradiction
  unfold needs at used
  cases e : ins.faultArgsWith (fun name _ => n.faulty.contains name) <;> simp only [e] at used
  · exact allowed used
  rcases List.mem_append.mp used with prior | unwind
  · exact allowed prior
  obtain ⟨i,_,eq⟩ := List.mem_filterMap.mp unwind
  split at eq <;> try contradiction
  cases Option.some.inj eq
  exact dispose i

private theorem permits {n : Notes} (checked : Vive.Core.check raw = .ok p) (off : Requirements.needsInference p = false)
    (external : Requirements.External p) (uses_ : PrimitiveUses p n.plan)
    (bodies : Bodies p n.plan) (ctx : Contexts p n.plan p.procs n.frames) :
    Contracts.Authorizes p.records (Contracts.roots p n declaredUses needs) := by
  have unique := check_unique checked
  have seen := Protocol.visits (n:=n) ctx (fun _ m => findDecl?_named unique m)
  apply Requirements.authorizes (check_nominals checked)
  apply (Contracts.all_roots (fun (v : Permit) => Requirements.Valid p.records v.1 v.2)).mpr
  intro q mem
  refine ⟨checked_uses checked off external mem,?_⟩
  intro pc ins impl active read_
  have dispose := Requirements.disposal off (check_nominals checked)
    (admitted_nominal checked).fields (check_signatures checked _ mem n.plan) mem
  apply primitive_duties _ n q pc dispose
  rintro op a b rfl
  obtain ⟨pt,valid⟩ := Bodies.scheduled bodies ctx unique mem impl active read_
  have local_ : q.LocalBody := by simpa [body,CheckedProc.LocalBody] using impl
  have site := uses_ q mem impl pc op a b (seen q mem pc local_ active (Array.getElem?_eq_some_iff.mp read_).1) read_
  obtain ⟨_,made⟩ := check_bodies checked
  exact ⟨fun eq => Requirements.no_gate off mem (eq ▸ read_),
    Primitive.valid off (check_nominals checked) (admitted_nominal checked).fields (external.headers made q mem)
      (fun d m => check_signatures checked d m _) mem valid site⟩

theorem Primitive.copies (nom : Typing.Nominals.Admitted g.records) (site : Primitive g op)
    (calls : ∀ name ts args ws, usedBy g (.call name ts args ws) = []) : NoScopedCopies g op := by
  rcases site with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨_,_,_,_,rfl⟩ | done
  · simp [NoScopedCopies,usedBy]
  · simp [NoScopedCopies,usedBy]
  · intro t h
    rw [calls] at h
    contradiction
  obtain ⟨_,_,ps,kept⟩ := Requirements.authorizes nom (usedBy g op) done
  exact ps.noScopedCopies kept

private theorem direct_positions (checked : Vive.Core.check raw = .ok p) (off : Requirements.needsInference p = false)
    (external : Requirements.External p) (uses_ : PrimitiveUses p plan)
    (member : q ∈ p.procs) (impl : body q) : PositionPermissions (env p q.decl plan) q.code := by
  let g := env p q.decl plan
  obtain ⟨_,_,closed,allowed⟩ := Requirements.authorizes (check_nominals checked) (declaredUses g)
    (checked_uses checked off external member)
  have secure : Protects g := fun _ => closed.protects allowed
  have calls : Headers g := by
    intro name d found
    obtain ⟨target,hit,rfl⟩ := Option.map_eq_some.mp found
    exact check_signatures checked _ (findDecl?_member hit).1 _
  refine ⟨secure,fun pc op y no live hit => decide_eq_true ⟨calls.atOp op,?_⟩⟩
  exact Primitive.copies (check_nominals checked) (uses_ q member impl pc op y no live hit)
    (fun _ _ _ _ => Requirements.disabled_call off (fun d m => check_signatures checked d m _))

theorem check_policy_direct {n : Notes} (checked : Vive.Core.check raw = .ok p) (off : Requirements.needsInference p = false)
    (plain : Admission.Ordinary p) (external : Requirements.External p)
    (uses_ : PrimitiveUses p n.plan) (bodies : Bodies p n.plan) (ctx : Contexts p n.plan p.procs n.frames)
    (chosen : Faults.collect p n = .ok n.faulty) : IssuedPolicy p n := by
  have unique := check_unique checked
  have visits := Protocol.visits (n:=n) ctx (fun _ m => findDecl?_named unique m)
  refine ⟨permits checked off external uses_ bodies ctx,
    shares_active (check_shares checked (fun _ m => Requirements.disabled_params off m) plain visits),
    (Faults.collected chosen).1,?_,fun _ m => check_interface checked m _⟩
  exact fun _ => (Protocol.admitted checked plain).active chosen visits external.callback (check_visible_faults checked n)

theorem check_certified_policy (checked : Vive.Core.check raw = .ok p) (mono : Reference.Typed.Monomorphic p)
    (methods : p.methods = []) (external : Requirements.External p)
    (sites : ∀ q ∈ p.procs, body q → Storage p q)
    (entry : p.findProc? root = some q) (impl : body q) :
    (∃ n, WellTyped p root n) ∧ (certify p root).isOk := by
  let plan := CallFrame.infer p
  have header : ∀ d ∈ p.procs, Signature (env p d.decl plan) := fun d m => check_signatures checked d m plan
  have plain : Admission.Ordinary p := ⟨methods,Signature.logical header mono⟩
  obtain ⟨_,src⟩ := check_bodies checked
  have uses_ := produced_primitives src plan
  cases run : Requirements.needsInference p with
  | true => exact check_certified_active checked mono plain run external (fun d m b => (sites d m b).inspected) entry impl
  | false =>
    have had := check_published checked
    have nominal := admitted_nominal checked
    have bodies : Bodies p plan := fun d m b => had.recognized m b
      ⟨(sites _ m b).inspected,.inr (.inr ⟨header d m,nominal.fields⟩),direct_positions checked run external uses_ m b⟩
    obtain ⟨table,ctx⟩ := bodies.contexts
    let seed : Notes := {plan,frames := table}
    obtain ⟨s,ran⟩ := Faults.terminates p seed
    let n := {seed with faulty := s}
    have authority := check_policy_direct (n:=n) checked run plain external uses_ bodies ctx ran
    obtain ⟨_,ok⟩ := authority.implicit ctx bodies (CallFrame.inferred_valid p) nominal (check_unique checked) ⟨q,entry,impl⟩
    exact ⟨⟨_,ok.typed⟩,certify_iff.mpr ⟨_,ok⟩⟩

end ViveProofs.Typing.Producer

