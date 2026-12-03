-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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
  windows : List (Nat × Result UInt64 × Result UInt64)
  prepared : Result (Option (Slots × List (Nat × ByteView)))

def invocation (s : Slots) (name : String) (ts : List Ty) (args : List Nat) (ws : List CallWindow) : Invocation :=
  ⟨name,ts,args,ws.map (windowRead s),prepareCall s args ws⟩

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
  | declined : Performs graph dec policy s (.call n ts args (first::ws)) (.declined (invocation s n ts args (first::ws))) false s
  | returned (allowed : ok = false → Alignment.refusal graph graph (.call n ts args ws) = true) :
      Performs graph dec policy s (.call n ts args ws) (.returned (invocation s n ts args ws) ok out)
      ok (restoreArgs (moveArgs s args) args out)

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
  | @declined n ts args first ws =>
    obtain ⟨us,rfl,eq,prep⟩ := Homes.same_call match_ held
    cases us with
    | nil => cases eq
    | cons u rest =>
      have same : invocation s n ts args (first::ws) = invocation s n ts args (u::rest) := by
        simp only [invocation,eq,prep]
      rw [same]
      exact .declined
  | @returned ok n ts args ws out allowed =>
    obtain ⟨us,rfl,eq,prep⟩ := Homes.same_call match_ held
    have same : invocation s n ts args ws = invocation s n ts args us := by
      simp only [invocation,eq,prep]
    rw [same]
    apply Performs.returned
    cases us with
    | nil =>
      cases ws
      · exact allowed
      · cases eq
    | cons => exact fun _ => rfl

theorem Performs.enabled (ran : Performs g dec policy s op sample ok t) (failed : ok = false) :
    Alignment.refusal g g op = true := by
  cases ran with
  | primitive raw => exact Alignment.refused raw failed
  | denied eligible => cases Provider.mayDeny eligible <;> rfl
  | scheduled event => cases event <;> rfl
  | declined => rfl
  | returned supplied => exact supplied failed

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

/-- Each observed source command is in the selection proof, including
    on refusal and after any intervening local transfer. -/
theorem Authored.live (h : Authored s dec policy start i slots events) :
    Alignment.Live s.schedule.code i := by
  induction h with
  | start => exact .entry
  | jump _ hit ih => exact ih.jump hit
  | act _ hit _ ih => exact ih.branch hit (by split <;> simp)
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
  | windowRefused _ at_ _ prior =>
    obtain ⟨_,trace⟩ := prior
    exact ⟨_,.act trace at_ .declined⟩
  | call _ at_ _ found _ ret prior _ =>
    rw [←List.findM?_id] at found

    obtain ⟨_,trace⟩ := prior
    refine ⟨_,.act trace at_ (.returned ?_)⟩
    intro failed
    rw [failed] at ret
    exact Alignment.localRefusal found ret
  | native _ at_ _ found leaf _ prior =>
    rw [←List.findM?_id] at found

    obtain ⟨_,trace⟩ := prior
    exact ⟨_,.act trace at_ (.returned (fun _ => Alignment.foreign found leaf))⟩

/-- Every finite execution prefix has the same ordered observations in
    the typed source commands. Reads that changed homes have equal values
    at this very visit, including after call returns and loop backedges. -/
theorem Valid.prefix (valid : Valid s q) (size : start.size = q.decl.slots.length)
    (actual : Actual s.graph q policy start pc slots events) :
    ∃ i, Reached s q i pc ∧ Authored s q.decl policy start i slots events := by
  induction actual with
  | start => exact ⟨0,.root (by simp),.start⟩
  | jump _ entry prior =>
    obtain ⟨i,at_,path⟩ := prior
    obtain ⟨_,rel,edges⟩ := valid _ _ at_
    cases rel <;> simp only [entry,Option.some.injEq,reduceCtorEq,IR.Instruction.jump.injEq] at *
    case jump a b =>
      subst_vars
      exact ⟨_,edges _ (List.mem_cons_self ..),.jump path a⟩
    case insertedJump b =>
      subst_vars
      exact ⟨_,edges _ (List.mem_cons_self ..),path⟩
  | act history entry effect ih =>
    obtain ⟨i,at_,prior⟩ := ih
    obtain ⟨_,rel,edges⟩ := valid _ _ at_
    cases rel with
    | halt _ b | fault _ b | jump _ b | insertedJump b => simp [entry] at b
    | action a b same permitted =>
      simp only [entry,Option.some.injEq,IR.Instruction.step.injEq] at b
      obtain ⟨rfl,rfl,rfl⟩ := b
      have held := Homes.knowledge size (Actual.visit history)
      have source := History.act prior a (Performs.rename same held effect)
      have next := edges _ (path_mem effect.enabled)
      refine ⟨_,?_,source⟩
      split at next <;> rename_i choose <;> simpa only [choose,Bool.false_eq_true,↓reduceIte] using next
    | rearrange b allowed =>
      simp only [entry,Option.some.injEq,IR.Instruction.step.injEq] at b
      obtain ⟨rfl,rfl,rfl⟩ := b
      simp only [ite_self]
      exact ⟨_,edges _ (List.mem_cons_self ..),.localTransfer prior allowed.1 effect⟩
  | localTransfer _ no => contradiction

theorem Valid.exit (valid : Valid s q) (at_ : Reached s q i pc)
    (ret : q.code[pc]? = some (.ret ok)) : s.script.forms[i]? = some (.halt ok) := by
  obtain ⟨_,rel,_⟩ := valid _ _ at_
  cases rel with
  | action _ b _ _ | fault _ b | jump _ b | insertedJump b | rearrange b _ => simp [ret] at b
  | halt a b =>
    simp only [ret,Option.some.injEq,IR.Instruction.ret.injEq] at b
    cases b
    exact s.schedule.halt a

/-- Apply the prefix theorem to an execution of the real value machine
    with any provider oracle. No assumption about foreign return values. -/
theorem Valid.returned (valid : Valid s q) (size : args.size = q.decl.args.length)
    (run : Provider.Execution s.graph policy oracle (Machine.frame q args) [] m state
      (.returned ok slots) mem final) :
    ∃ pc i events, Actual s.graph q policy (entrySlots q args) pc slots events ∧
      Authored s q.decl policy (entrySlots q args) i slots events ∧ s.script.forms[i]? = some (.halt ok) := by
  obtain ⟨pc,prior,ret⟩ := run.history (supplied := fun _ _ _ _ => True) (by unfold Provider.Supplies; intros; trivial)
  obtain ⟨events,path⟩ := traced prior
  obtain ⟨i,at_,story⟩ := valid.prefix (by simp [entrySlots,Proc.slots,size]) path
  exact ⟨pc,i,events,path,story,valid.exit at_ ret⟩

end Vive.Compiler.Correspondence.Frame.Order
