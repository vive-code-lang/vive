-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Control
import Vive.Core.KeyLower.Workers
import ViveProofs.Typing.Producer.Inferred

/-! Only the callee and refusal promise named by an instruction can
    affect its flow constraints. Matching these at reachable instructions
    preserves the complete principal assignment. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing
open KeyLower (unhide)

def name? : Op → Option String
  | .call n .. => some n
  | _ => none

def focus (g : Env) (op : Op) : Env :=
  { g with
    caller := header g.caller
    callee := fun _ => ((name? op).bind g.callee).map header
    withoutErr := fun _ => (name? op).any g.withoutErr }

private theorem focused_updates (g : Env) (op : Op) : updates (focus g op) f op b = updates g f op b := by
  cases op <;> try rfl
  case bank sub => cases sub <;> rfl
  case call n ts args ws =>
    dsimp only [updates,focus,name?,Option.bind]
    cases g.callee n <;> rfl

private theorem focused_policy (g : Env) (op : Op) :
    (focus g op).caller.mayRefuse (focus g op).withoutErr pc op = g.caller.mayRefuse g.withoutErr pc op := by
  cases op <;> try rfl
  case call _ _ _ windows => cases windows <;> rfl

private theorem focused_advance (g : Env) (op : Op) : advance (focus g op) pt op b = advance g pt op b := by
  unfold advance result
  rw [focused_updates]
  rfl

def Mentions (code : Array Instr) (name : String) :=
  ∃ ts, ProcFlow.Direct code name ts

structure Context (g h : Env) (code : Array Instr) : Prop where
  records : g.records = h.records
  caller : header g.caller = header h.caller
  slots : g.slots = h.slots
  plan : g.plan = h.plan
  calls : ∀ n, Mentions code n → (g.callee n).map header = (h.callee n).map header ∧ g.withoutErr n = h.withoutErr n

private theorem sameCache {α : Type} {v : α} (a b : Thunk {x // x = v}) : a = b :=
  Thunk.ext (Subtype.ext (a.get.property.trans b.get.property.symm))

/-- The slot array determines every cached lookup. -/
private theorem sameEnv {a b : Env}
    (rs : a.records = b.records) (cs : a.callee = b.callee)
    (ws : a.withoutErr = b.withoutErr) (proc : a.caller = b.caller)
    (slots : a.slots = b.slots) (plan : a.plan = b.plan) : a = b := by
  cases a; cases b
  cases rs; cases cs; cases ws; cases proc; cases slots; cases plan
  congr 1 <;> exact sameCache _ _

theorem Context.withoutCall (c : Context g h code) (plain : name? op = none) :
    Producer.focus g op = Producer.focus h op := by
  refine sameEnv c.records ?_ ?_ c.caller c.slots c.plan <;>
    simp only [Producer.focus,plain,Option.bind,Option.any]

theorem Context.focus (c : Context g h code) (active : ProcFlow.Visited code pc) (read : code[pc]? = some (.step op y n)) :
    Producer.focus g op = Producer.focus h op := by
  cases op <;> try exact c.withoutCall rfl
  case call name ts args ws =>
    obtain ⟨sig,policy⟩ := c.calls name ⟨_,_,_,_,_,_,active,read⟩
    refine sameEnv c.records ?_ ?_ c.caller c.slots c.plan <;>
      simp only [Producer.focus,name?,Option.bind,Option.any,sig,policy]

theorem Context.effects (c : Context g h code) (active : ProcFlow.Visited code pc) (hit : code[pc]? = some (.step op y n)) :
    updates g f op b = updates h f op b := by
  rw [←focused_updates,c.focus active hit,focused_updates]

theorem Context.policy (c : Context g h code) (active : ProcFlow.Visited code pc) (hit : code[pc]? = some (.step op y n)) :
    g.caller.mayRefuse g.withoutErr pc op = h.caller.mayRefuse h.withoutErr pc op := by
  rw [←focused_policy g,c.focus active hit,focused_policy]

theorem Context.symm (c : Context g h code) : Context h g code :=
  ⟨c.records.symm,c.caller.symm,c.slots.symm,c.plan.symm,fun n m => ⟨(c.calls n m).1.symm,(c.calls n m).2.symm⟩⟩

theorem Context.next (c : Context g h code) (active : ProcFlow.Visited code pc) (hit : code[pc]? = some ins) (step : Next g pc s ins k t) : Next h pc s ins k t := by
  cases step with
  | jump => exact .jump
  | preflight ws => exact .preflight ws
  | success =>
    rw [←focused_advance,c.focus active hit,focused_advance]
    exact .success
  | refusal ok =>
    rw [←focused_advance,c.focus active hit,focused_advance]
    rw [refuses,c.policy active hit] at ok
    exact .refusal ok

theorem Context.entry (c : Context g h code) : Typing.entry g = Typing.entry h := by
  change Typing.entry (Producer.focus g .joinStart) = Typing.entry (Producer.focus h .joinStart)
  rw [c.withoutCall (op := .joinStart) rfl]

theorem Context.windows (c : Context g h code) : returnedWindows g = returnedWindows h := by
  change returnedWindows (Producer.focus g .joinStart) = returnedWindows (Producer.focus h .joinStart)
  rw [c.withoutCall (op := .joinStart) rfl]

theorem Context.reaching (c : Context g h code) (prop : SlotState → Bool) :
    Residence.every prop g code = Residence.every prop h code := by
  apply Residence.every_eq prop c.slots c.entry
  intro pc active
  unfold Residence.destinations
  split <;> try rfl
  rename_i hit
  unfold Residence.writes Residence.rebasing
  rw [c.windows,c.entry,c.policy active hit,c.effects (b := true) active hit,c.effects (b := false) active hit]

theorem Context.weaker (c : Context g h code) : Weaker g = Weaker h := by
  funext a b
  simp only [Weaker,Fits,Env.slot,c.slots]

def Grounded (code : Array Instr) (a : Flow.AtPC) :=
  ∀ {pc : Nat} {s}, pc < code.size → a pc = some s → ProcFlow.Visited code pc

theorem grounded (best : PrincipalAssignment g code a) : Grounded code a :=
  fun bound hit => best.1.visited best.2 bound hit

theorem Context.solution (c : Context g h code) (valid : Flow.Solution g code a) (seen : Grounded code a) :
    Flow.Solution h code a := by
  constructor
  · simpa only [Flow.Bounded,Flow.Scoped,c.slots] using valid.scope
  · simpa only [Flow.Accepts,c.weaker,c.entry] using valid.entry
  intro pc s ins at_ fetch k t move
  have active := seen (Array.getElem?_eq_some_iff.mp fetch).1 at_
  simpa only [Flow.Accepts,c.weaker] using valid.next _ _ _ at_ fetch _ _ (c.symm.next active fetch move)

theorem Context.principal (c : Context g h code) (best : PrincipalAssignment g code a) : PrincipalAssignment h code a := by
  refine ⟨c.solution best.1 (grounded best),?_⟩
  intro u b pc bound s hit
  have clipped := c.symm.solution b.restrict (fun _ read => (Flow.restrict_some.mp read).1)
  obtain ⟨v,at_,fit⟩ := best.2 _ clipped pc bound s hit
  exact ⟨v,(Flow.restrict_some.mp at_).2,c.weaker ▸ fit⟩

theorem Context.aggregates (c : Context g h code) (ok : AggregateBody g code) : AggregateBody h code := by
  have same : localRegistry g = localRegistry h :=
    sameEnv c.records rfl rfl c.caller c.slots rfl
  have reduced (g : Env) : AggregateBody (localRegistry g) code = AggregateBody g code := by
    simp only [AggregateBody,AggregateTypes,localSignature]
    rfl
  rw [←reduced h,←same,reduced g]; exact ok

theorem support_transfer (same : unhide a = unhide b) (carry : Portable p plan → Portable q plan) :
    Supply.Includes (supported p a plan) (supported q b plan) := by
  intro k has
  have slots := congrArg (fun d : CheckedProc => Sparse d.decl) same
  change Sparse a.decl = Sparse b.decl at slots
  have code := congrArg CheckedProc.code same
  change a.code = b.code at code
  simp only [supported_iff,slots,code] at has ⊢
  exact ⟨has.1,carry has.2.1,has.2.2⟩

theorem FramePolicy.transfer (h : FramePolicy p a plan) (same : unhide a = unhide b) (carry : Portable p plan → Portable q plan)
    (match_ : Tables.Matching a.code (CallFrame.infer q) (CallFrame.infer p)) : FramePolicy q b plan := by
  have code : a.code = b.code := by have eq := congrArg CheckedProc.code same; exact eq
  rcases h with existing | exact_
  · left
    rw [←code]
    exact existing.more (support_transfer same carry)
  right
  rw [←code]
  exact match_.trans exact_

theorem Context.formed {plan : CallFrame.Plan} (c : Context (env p a.decl plan) (env q b.decl plan) a.code)
    (same : unhide a = unhide b) (carry : FramePolicy p a plan → FramePolicy q b plan) (formed : FormedBody p a plan) : FormedBody q b plan := by
  have code : a.code = b.code := by have eq := congrArg CheckedProc.code same; exact eq
  exact ⟨carry formed.1,code ▸ c.aggregates formed.2⟩

theorem Context.report (c : Context g h a.code) (same : unhide a = unhide b) (r : Reports g a t) : Reports h b t := by
  have code : a.code = b.code := by have eq := congrArg CheckedProc.code same; exact eq
  have occ : a.occupancy = b.occupancy := by have eq := congrArg CheckedProc.occupancy same; exact eq
  have occupied : a.occupiedAt = b.occupiedAt := by have eq := congrArg CheckedProc.occupiedAt same; exact eq
  have unwind : a.unwindAt = b.unwindAt := by have eq := congrArg CheckedProc.unwindAt same; exact eq
  constructor
  · rw [←code]; exact c.principal r.principal
  · intro pc point hi hit
    simpa only [Recorded,Env.ty,Env.slot,c.slots,occ,occupied,unwind] using r.row (code ▸ hi) hit
  · intro pc hi hit
    rw [←occ,←unwind]; exact r.blank (code ▸ hi) hit

namespace Context

open Vive.Analysis

private theorem domain (same : Producer.Context g h code) :
    (Flow.rules g).domain.le = (Flow.rules h).domain.le := by
  have eq := same.slots
  cases g
  cases h
  cases eq
  funext x y
  cases x <;> cases y <;> rfl

private theorem order (same : Producer.Context g h code) :
    (Flow.tables g).le = (Flow.tables h).le := by
  funext a b
  simp only [Flow.tables,Propagation.tables,Domain.arrays_iff,same.domain]

private theorem earlier (seen : Grounded code (Flow.lookup b)) (le : (Flow.tables g).le a b) :
    Grounded code (Flow.lookup a) := by
  intro pc s bound read
  have hit : a[pc]? = some (some s) := by
    unfold Flow.lookup at read
    cases found : a[pc]? <;> rw [found] at read
    · contradiction
    exact congrArg some read
  obtain ⟨v,at_,fit⟩ := Propagation.at_index (g:=Flow.rules g) le hit
  cases v
  · contradiction
  rename_i v
  exact seen (s:=v) bound (by simp [Flow.lookup,at_])

private theorem edge (same : Producer.Context g h code) (s : Propagation.ClosedInto (Flow.rules g) code a b)
    (ground : Grounded code (Flow.lookup a)) : Propagation.ClosedInto (Flow.rules h) code a b := by
  intro pc point ins hit fetch k out step
  have here := ground (s:=point) (Array.getElem?_eq_some_iff.mp fetch).1 (by simp [Flow.lookup,hit])
  obtain ⟨v,hit,le⟩ := s pc point ins hit fetch k out (same.symm.next here fetch step)
  exact ⟨v,hit,same.domain ▸ le⟩

private theorem layer (same : Producer.Context g h code) (s : Propagation.Layer (Flow.rules g) code a b)
    (ground : Grounded code (Flow.lookup a)) : Propagation.Layer (Flow.rules h) code a b := by
  have eq : (Propagation.tables (Flow.rules g)).le = (Propagation.tables (Flow.rules h)).le := same.order
  refine ⟨eq ▸ s.includes,same.edge s.edges ground,fun c le closed => ?_⟩
  rw [←eq] at le ⊢
  exact s.least c le (same.symm.edge closed ground)

private theorem saturates (same : Producer.Context g h code) (s : Propagation.Saturates (Flow.rules g) code a b)
    (ground : Grounded code (Flow.lookup b)) : Propagation.Saturates (Flow.rules h) code a b := by
  induction s with
  | stable s => exact .stable (same.edge s ground)
  | grow l neq more ih =>
    exact .grow (same.layer l (earlier (g:=g) ground (Propagation.Saturates.grow l neq more).closed.1)) neq (ih ground)

theorem table (same : Producer.Context g h code) (ok : Flow.Inferred g code t) (best : PrincipalAssignment g code (Flow.lookup t)) :
    Flow.Inferred h code t := by
  have start : Propagation.start (Flow.rules g) code = Propagation.start (Flow.rules h) code := by
    simp only [Propagation.start,Flow.rules,same.entry]
  have run := same.saturates ok (grounded best)
  rwa [start] at run

end Context

theorem Context.inferred (c : Context g h a.code) (same : unhide a = unhide b)
    (r : Inferred g a) : Inferred h b := by
  obtain ⟨_,_,reports⟩ := r
  exact (c.report same reports).inferred

end ViveProofs.Typing.Producer
