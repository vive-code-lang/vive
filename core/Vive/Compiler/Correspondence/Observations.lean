-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Alignment.Refusal
import Vive.Compiler.Correspondence.Order
import Vive.Core.Reference.Provider.Execution

namespace Vive.Compiler.Correspondence.Frame.Order
open Core Reference

/-- A window's start and count are reads. Its destination, argument
    positions and prepared parents are part of the observation. -/
structure Invocation where
  name : String
  types : List Ty
  args : List Nat
  windows : List (Nat × Result UInt64 × Result UInt64 × Nat)
  prepared : Result (Option (Slots × List (Nat × ByteView)))

def invocation (s : Slots) (name : String) (ts : List Ty) (args : List Nat) (ws : List CallWindow) : Invocation :=
  ⟨name,ts,args,ws.map (windowRead s),prepareCall s args ws⟩

/-- A returning call passed its preflight. A local worker has a
    Reference history ending at the observed return. At a provider the
    reported frame comes from its declaration's external reply. In both
    cases the caller regains its saved window parents. -/
inductive Reply (graph : Checked) (policy : RunPolicy) (call : Invocation) : Bool → Slots → Prop where
  | process (prepared : call.prepared = .ok (some (values,parents)))
      (target : graph.findProc? call.name = some callee)
      (history : Provider.History graph policy supply callee (entrySlots callee values) pc returned)
      (exitAt : callee.code[pc]? = some (.ret ok)) :
      Reply graph policy call ok (restoreParents parents returned)
  | host (prepared : call.prepared = .ok (some (values,parents)))
      (target : graph.findProc? call.name = some callee) (provider : callee.decl.nativeLeaf = some leaf) :
      Reply graph policy call ok (restoreParents parents returned)

theorem Reply.prepared (reply : Reply graph policy call ok out) :
    ∃ values parents returned, call.prepared = .ok (some (values,parents)) ∧
      out = restoreParents parents returned := by
  cases reply <;> exact ⟨_,_,_,by assumption,rfl⟩

theorem Reply.worker (reply : Reply graph policy call ok out) (target : graph.findProc? call.name = some callee)
    (ordinary : callee.decl.nativeLeaf = none) :
    ∃ values parents supply pc returned, call.prepared = .ok (some (values,parents)) ∧
      Provider.History graph policy supply callee (entrySlots callee values) pc returned ∧
      callee.code[pc]? = some (.ret ok) ∧ out = restoreParents parents returned := by
  cases reply with
  | process prepared found history ret =>
    cases Option.some.inj (found.symm.trans target)
    exact ⟨_,_,_,_,_,prepared,history,ret,rfl⟩
  | host _ found provider =>
    cases Option.some.inj (found.symm.trans target)
    rw [ordinary] at provider
    cases provider

/-- Without a window projection, the reply is exactly the frame
    returned by the resolved worker. -/
theorem Reply.plain (reply : Reply graph policy (invocation s n ts args []) ok out)
    (target : graph.findProc? n = some callee) (ordinary : callee.decl.nativeLeaf = none) :
    ∃ supply pc, Provider.History graph policy supply callee
      (entrySlots callee ((args.map fun i => s[i]!).toArray)) pc out ∧ callee.code[pc]? = some (.ret ok) := by
  obtain ⟨_,_,supply,pc,_,ready,ran,exit_,rfl⟩ := reply.worker target ordinary
  simp only [invocation,prepare_empty,Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at ready
  obtain ⟨rfl,rfl⟩ := ready
  exact ⟨supply,pc,ran,exit_⟩

/-- Include the full frame and memory from a primitive and the exact call
    with its outcome, including a failed window preflight. -/
inductive Event where
  | primitive (before : Memory) (out : Reference.Effect)
  | denied (request : Homes.Request)
  | scheduled (operation : Op) (ok : Bool) (after : Slots)
  | declined (call : Invocation)
  | returned (call : Invocation) (ok : Bool) (returned : Slots)

inductive Performs (graph : Checked) (dec : Proc) (policy : RunPolicy) (s : Slots) : Op → Event → Bool → Slots → Prop where
  | primitive (result : runOp policy s m op = .ok out) :
      Performs graph dec policy s op (.primitive m out) out.ok out.slots
  | denied (eligible : Provider.canRefuse op = true) : Performs graph dec policy s op (.denied (Homes.request s op)) false s
  | scheduled (effect : Provider.Observed dec op s ok t) :
      Performs graph dec policy s op (.scheduled op ok t) ok t
  | declined (refused : prepareCall s args (first::ws) = .ok none) :
      Performs graph dec policy s (.call n ts args (first::ws)) (.declined (invocation s n ts args (first::ws))) false s
  | returned (reply : Reply graph policy (invocation s n ts args ws) ok out) :
      Performs graph dec policy s (.call n ts args ws) (.returned (invocation s n ts args ws) ok out)
      ok (restoreArgs (moveArgs s args) args out)

theorem Performs.compare (effect : Performs p dec policy s (.cmp cmp u v) e ok t) :
    ∃ x y, readArg s u = .ok x ∧ readArg s v = .ok y ∧ ok = cmp.eval x y ∧ s = t := by
  cases effect with
  | denied no => cases no
  | scheduled obs => cases obs
  | primitive h =>
    obtain ⟨x,left,h⟩ := Result.bind_ok h
    obtain ⟨y,right,eq⟩ := Result.bind_ok h
    cases eq
    exact ⟨x,y,left,right,rfl,rfl⟩

private theorem Performs.rename (match_ : Homes.matchesOp facts a b = true)
    (held : Homes.Holds facts s) (ran : Performs graph dec policy s b sample ok out) :
    Performs graph dec policy s a sample ok out := by
  cases ran with
  | primitive raw => exact .primitive (Homes.same_effect match_ held raw)
  | denied eligible =>
    obtain ⟨allowed,same⟩ := Homes.same_request match_ held eligible
    rw [←same]
    exact .denied allowed
  | scheduled event => rw [Homes.same_scheduled match_ event]; exact .scheduled event
  | @declined args first ws n ts refused =>
    obtain ⟨us,rfl,eq,prep⟩ := Homes.same_call match_ held
    cases us with
    | nil => cases eq
    | cons u rest =>
      have same : invocation s n ts args (first::ws) = invocation s n ts args (u::rest) := by
        simp only [invocation,eq,prep]
      rw [same]
      exact .declined (prep.trans refused)
  | @returned n ts args ws ok out reply =>
    obtain ⟨us,rfl,eq,prep⟩ := Homes.same_call match_ held
    have same : invocation s n ts args ws = invocation s n ts args us := by
      simp only [invocation,eq,prep]
    rw [same]
    exact .returned (same ▸ reply)

theorem Performs.enabled (ran : Performs g dec policy s op sample ok t) (failed : ok = false) :
    Alignment.refusal g g op = true := by
  cases ran with
  | primitive raw => exact Alignment.refused raw failed
  | denied eligible => cases Provider.mayDeny eligible <;> rfl
  | scheduled event => cases event <;> first | rfl | contradiction
  | declined => rfl
  | returned reply =>
    cases reply with
    | process _ found _ ret => rw [failed] at ret; exact Alignment.localRefusal found ret
    | host _ found leaf => exact Alignment.foreign found leaf

def Event.callOutcome (g : Checked) (policy : RunPolicy) : Event → Prop
  | .declined call => call.prepared = .ok none
  | .returned call ok out => Reply g policy call ok out
  | _ => True

private theorem Performs.calls (step : Performs g dec policy s op sample ok out) :
    sample.callOutcome g policy := by
  cases step <;> first | assumption | trivial

/-- Histories append an observation after its predecessors. An edge-local
    transfer changes physical occupancy without advancing the source cursor. -/
inductive History (graph : Checked) (dec : Proc) (read : Nat → Option Instr) (extra : Nat → Op → Bool) (policy : RunPolicy) (initial : Slots) :
    Nat → Slots → List Event → Prop where
  | start : History graph dec read extra policy initial 0 initial []
  | jump (prior : History graph dec read extra policy initial pc s log)
      (entry : read pc = some (.jump dest)) : History graph dec read extra policy initial dest s log
  | act (prior : History graph dec read extra policy initial pc s log)
      (entry : read pc = some (.step op y n))
      (effect : Performs graph dec policy s op sample ok t) :
      History graph dec read extra policy initial (if ok then y else n) t (log ++ [sample])
  | localTransfer (prior : History graph dec read extra policy initial pc s log)
      (allowed : extra pc op = true) (effect : Performs graph dec policy s op sample ok t) :
      History graph dec read extra policy initial pc t (log ++ [sample])

abbrev Actual (g : Checked) (q : CheckedProc) := History g q.decl (q.code[·]?) (fun _ _ => false)
abbrev Authored (s : Program) (decl : Proc) := History s.graph decl s.read (allowed s.script)

/-- An invocation in the history records either the actual preflight
    refusal or the prepared call and its reply. This also applies to the
    source history obtained by projecting a selected worker. -/
theorem History.callOutcome (h : History g d fetch extra policy initial pc s log) (hit : sample ∈ log) :
    sample.callOutcome g policy := by
  induction h with
  | start => simp at hit
  | jump _ _ ih => exact ih hit
  | act _ _ ran ih | localTransfer _ _ ran ih =>
    rcases List.mem_append.mp hit with earlier|last
    · exact ih earlier
    · cases List.mem_singleton.mp last
      exact ran.calls

/-- Each observed source command is in the selection proof, including
    on refusal and after any intervening local transfer. -/
theorem Authored.live (h : Authored s dec policy start i slots events) :
    Alignment.Live s.schedule.code i (Alignment.refusal s.graph s.graph) := by
  induction h with
  | start => exact .entry
  | jump _ hit ih => exact ih.jump hit
  | act _ hit ran ih =>
    apply ih.choose hit
    split
    · exact .inl rfl
    · rename_i no
      exact .inr ⟨ran.enabled (Bool.eq_false_iff.mpr no),rfl⟩
  | localTransfer _ _ _ ih => exact ih

theorem Actual.visit (ran : Actual g q policy start pc slots events) :
    Analysis.Visit (RawStep q policy) start pc slots := by
  induction ran with
  | start => exact .entry
  | jump _ at_ prior =>
    exact .next prior (.jump at_)
  | act _ at_ step prior =>
    cases step with
    | primitive raw => exact .next prior (.op at_ raw)
    | denied eligible => exact .next prior (.denied at_ (Provider.mayDeny eligible))
    | scheduled event => exact .next prior (.scheduled at_ event)
    | declined => exact .next prior (.windowRefused at_)
    | returned => exact .next prior (.call at_ _ _)
  | localTransfer _ no => contradiction

theorem traced (path : Provider.History g policy supplied q start pc slots) :
    ∃ events, Actual g q policy start pc slots events := by
  induction path with
  | entry => exact ⟨_,.start⟩
  | jump _ at_ prior =>
    obtain ⟨_,trace⟩ := prior
    exact ⟨_,.jump trace at_⟩
  | op _ at_ raw prior =>
    obtain ⟨_,trace⟩ := prior
    exact ⟨_,.act trace at_ (.primitive raw)⟩
  | scheduled _ at_ observed prior =>
    obtain ⟨_,trace⟩ := prior
    exact ⟨_,.act trace at_ (.scheduled observed)⟩
  | denied _ at_ eligible prior =>
    obtain ⟨_,trace⟩ := prior
    exact ⟨_,.act trace at_ (.denied eligible)⟩
  | windowRefused _ at_ refused prior =>
    obtain ⟨_,trace⟩ := prior
    exact ⟨_,.act trace at_ (.declined refused)⟩
  | call _ at_ ready found body ret prior _ =>
    rw [←Checked.findProc?_eq] at found
    obtain ⟨_,trace⟩ := prior
    exact ⟨_,.act trace at_ (.returned (.process ready found body ret))⟩
  | native _ at_ ready found leaf _ prior =>
    rw [←Checked.findProc?_eq] at found
    obtain ⟨_,trace⟩ := prior
    exact ⟨_,.act trace at_ (.returned (.host ready found leaf))⟩

/-- A rearrangement in a projected history is an instruction of the
    concrete worker. Its action and lexical eligibility are recorded. -/
noncomputable def emitted (s : Program) (q : CheckedProc) (i : Nat) (op : Op) : Bool := by
  classical
  exact allowed s.script i op && decide (∃ y n, IR.Instruction.step op y n ∈ q.code.toList)

theorem emitted_iff : emitted s q i op = true ↔
    allowed s.script i op = true ∧ ∃ y n, IR.Instruction.step op y n ∈ q.code.toList := by
  classical simp [emitted]

abbrev Projected (s : Program) (q : CheckedProc) :=
  History s.graph q.decl s.read (emitted s q)

theorem Projected.authored (ran : Projected s q policy start pc slots events) :
    Authored s q.decl policy start pc slots events := by
  induction ran with
  | start => exact .start
  | jump _ entry ih => exact .jump ih entry
  | act _ entry effect ih => exact .act ih entry effect
  | localTransfer _ permit effect ih => exact .localTransfer ih (emitted_iff.mp permit).1 effect

/-- One observed transition between visits. An inserted target jump
    can leave the source cursor at the same lexical position. -/
inductive Tick (graph : Checked) (dec : Proc) (read : Nat → Option Instr) (extra : Nat → Op → Bool) (policy : RunPolicy) :
    Nat → Slots → List Event → Nat → Slots → List Event → Prop
  | stay : Tick graph dec read extra policy pc s log pc s log
  | jump (entry : read pc = some (.jump dest)) : Tick graph dec read extra policy pc s log dest s log
  | act (entry : read pc = some (.step op y n)) (effect : Performs graph dec policy s op sample ok t) :
      Tick graph dec read extra policy pc s log (if ok then y else n) t (log ++ [sample])
  | localTransfer (allowed : extra pc op = true) (effect : Performs graph dec policy s op sample ok t) :
      Tick graph dec read extra policy pc s log pc t (log ++ [sample])

abbrev Physical (g : Checked) (q : CheckedProc) := Tick g q.decl (q.code[·]?) (fun _ _ => false)
abbrev SourceTick (p : Program) (q : CheckedProc) := Tick p.graph q.decl p.read (emitted p q)

theorem History.tick {start : Slots} (h : History g d fetch extras policy start pc s log)
    (step : Tick g d fetch extras policy pc s log dest t log') :
    History g d fetch extras policy start dest t log' := by
  cases step with
  | stay => exact h
  | jump hit => exact .jump h hit
  | act hit effect => exact .act h hit effect
  | localTransfer slot effect => exact .localTransfer h slot effect

def Corresponding (s : Program) (q : CheckedProc) (i pc : Nat) :=
  ∀ op y n, s.read i = some (.step op y n) →
    ∃ physical yes no, q.code[pc]? = some (.step physical yes no) ∧ Homes.matchesOp (Homes.known q pc) op physical

theorem Valid.advance_with_site (valid : Valid s q) (size : start.size = q.decl.slots.length)
    (actual : Actual s.graph q policy start pc slots events) (at_ : Reached s q i pc)
    (step : Physical s.graph q policy pc slots events next result log) :
    ∃ j, Reached s q j next ∧ SourceTick s q policy i slots events j result log ∧
      (i ≠ j → Corresponding s q i pc) := by
  cases step with
  | stay => exact ⟨_,at_,.stay,fun no => (no rfl).elim⟩
  | jump entry =>
    obtain ⟨_,rel,edges⟩ := valid _ _ at_
    cases rel <;> simp only [entry,Option.some.injEq,reduceCtorEq,IR.Instruction.jump.injEq] at *
    case jump a b =>
      subst_vars
      exact ⟨_,edges _ (List.mem_cons_self ..),.jump a,fun _ _ _ _ h => by simp [a] at h⟩
    case insertedJump b =>
      subst_vars
      exact ⟨_,edges _ (List.mem_cons_self ..),.stay,fun no => (no rfl).elim⟩
  | act entry effect =>
    obtain ⟨_,rel,edges⟩ := valid _ _ at_
    cases rel with
    | halt _ b | fault _ b | jump _ b | insertedJump b => simp [entry] at b
    | action a b same permitted =>
      simp only [entry,Option.some.injEq,IR.Instruction.step.injEq] at b
      obtain ⟨rfl,rfl,rfl⟩ := b
      have held := Homes.knowledge size (Actual.visit actual)
      have next := edges _ (path_mem effect.enabled)
      have matches_ : Corresponding s q i pc := by
        intro u v w hit
        cases Option.some.inj (hit.symm.trans a)
        exact ⟨_,_,_,entry,same⟩
      refine ⟨_,?_,.act a (Performs.rename same held effect),fun _ => matches_⟩
      split at next <;> rename_i choose <;> simpa only [choose,Bool.false_eq_true,↓reduceIte] using next
    | rearrange b allowed =>
      simp only [entry,Option.some.injEq,IR.Instruction.step.injEq] at b
      obtain ⟨rfl,rfl,rfl⟩ := b
      simp only [ite_self]
      have seen := List.mem_of_getElem? (l := q.code.toList) (by simpa using entry)
      exact ⟨_,edges _ (List.mem_cons_self ..),.localTransfer (emitted_iff.mpr ⟨allowed.1,_,_,seen⟩) effect,fun no => (no rfl).elim⟩
  | localTransfer no => contradiction

theorem Valid.advance (valid : Valid s q) (size : start.size = q.decl.slots.length)
    (actual : Actual s.graph q policy start pc slots events) (at_ : Reached s q i pc)
    (step : Physical s.graph q policy pc slots events next result log) :
    ∃ j, Reached s q j next ∧ SourceTick s q policy i slots events j result log := by
  obtain ⟨j,next_,tick,_⟩ := valid.advance_with_site size actual at_ step
  exact ⟨j,next_,tick⟩

/-- Every finite execution prefix has the same ordered observations in
    the typed source commands. Reads that changed homes have equal values
    at this very visit, including after call returns and loop backedges. -/
theorem Valid.project (valid : Valid s q) (size : start.size = q.decl.slots.length)
    (actual : Actual s.graph q policy start pc slots events) :
    ∃ i, Reached s q i pc ∧ Projected s q policy start i slots events := by
  induction actual with
  | start => exact ⟨0,.root (by simp),.start⟩
  | jump prev entry prior =>
    obtain ⟨_,at_,h⟩ := prior
    obtain ⟨j,r,t⟩ := valid.advance size prev at_ (.jump entry)
    exact ⟨j,r,h.tick t⟩
  | act prev entry effect prior =>
    obtain ⟨_,at_,h⟩ := prior
    obtain ⟨j,r,t⟩ := valid.advance size prev at_ (.act entry effect)
    exact ⟨j,r,h.tick t⟩
  | localTransfer _ no => contradiction

theorem Valid.prefix (valid : Valid s q) (size : start.size = q.decl.slots.length)
    (actual : Actual s.graph q policy start pc slots events) :
    ∃ i, Reached s q i pc ∧ Authored s q.decl policy start i slots events := by
  obtain ⟨i,at_,h⟩ := valid.project size actual
  exact ⟨i,at_,h.authored⟩

theorem Valid.exit (valid : Valid s q) (at_ : Reached s q i pc)
    (ret : q.code[pc]? = some (.ret ok)) : s.script.forms[i]? = some (.halt ok) := by
  obtain ⟨_,rel,_⟩ := valid _ _ at_
  cases rel with
  | action _ b _ _ | fault _ b | jump _ b | insertedJump b | rearrange b _ => simp [ret] at b
  | halt a b =>
    simp only [ret,Option.some.injEq,IR.Instruction.ret.injEq] at b
    cases b
    exact s.schedule.halt a

theorem execution (run : Provider.Execution graph policy oracle (Machine.frame q args) [] m state
    (.returned ok slots) mem final) :
    ∃ pc events, Actual graph q policy (entrySlots q args) pc slots events ∧ q.code[pc]? = some (.ret ok) := by
  obtain ⟨pc,prior,ret⟩ := run.history (supplied := fun _ _ _ _ => True) (by unfold Provider.Supplies; intros; trivial)
  obtain ⟨events,path⟩ := traced prior
  exact ⟨pc,events,path,ret⟩

/-- Apply the prefix theorem to an execution of the real value machine
    with any provider oracle. No assumption about foreign return values. -/
theorem Valid.returned (valid : Valid s q) (size : args.size = q.decl.args.length)
    (run : Provider.Execution s.graph policy oracle (Machine.frame q args) [] m state
      (.returned ok slots) mem final) :
    ∃ pc i events, Actual s.graph q policy (entrySlots q args) pc slots events ∧
      Authored s q.decl policy (entrySlots q args) i slots events ∧ s.script.forms[i]? = some (.halt ok) := by
  obtain ⟨pc,events,path,ret⟩ := execution run
  obtain ⟨i,at_,story⟩ := valid.prefix (entrySlots_width size) path
  exact ⟨pc,i,events,path,story,valid.exit at_ ret⟩

end Vive.Compiler.Correspondence.Frame.Order
