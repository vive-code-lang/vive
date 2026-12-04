-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.ProviderEffects
import Vive.Compiler.Correspondence.Phases
import Vive.Compiler.Correspondence.Continuations

/-! Locate the action at a named lexical position on the current
    evaluation, including its memory and host just before and after. -/
namespace Vive.Compiler.Correspondence.Frame.Order
open Core Reference

def Event.status : Event → Bool
  | .primitive _ out => out.ok
  | .denied _ | .declined _ => false
  | .scheduled _ ok _ | .returned _ ok _ => ok

theorem Performs.status (ran : Performs g decl policy s op e ok out) : e.status = ok := by cases ran <;> rfl

def Event.slots (s : Slots) : Event → Slots
  | .primitive _ out => out.slots
  | .denied _ | .declined _ => s
  | .scheduled _ _ out => out
  | .returned call _ out => restoreArgs (moveArgs s call.args) call.args out

theorem Performs.result_slots (ran : Performs g decl policy s op e ok out) : e.slots s = out := by
  cases ran <;> rfl

theorem History.result_slots (ran : History g decl fetch extra policy initial pc slots log) :
    log.foldl Event.slots initial = slots := by
  induction ran with
  | start => rfl
  | jump => assumption
  | act _ _ one ih | localTransfer _ _ one ih =>
    simpa only [List.foldl_append,List.foldl_cons,List.foldl_nil,ih] using one.result_slots

private theorem last_inj {xs ys : List α} {x y : α} (h : xs ++ [x] = ys ++ [y]) : xs = ys ∧ x = y := by
  have same := congrArg List.reverse h
  simp [List.reverse_append] at same
  exact ⟨same.2,same.1⟩

/-- Split at the designated occurrence of an event, even if equal
    events occur elsewhere in the same activation. -/
theorem Actual.at_event (path : Actual g q policy start pc slots events) (eq : events = earlier ++ e::later) :
    ∃ at_ s op y n ok t, Actual g q policy start at_ s earlier ∧
      q.code[at_]? = some (.step op y n) ∧ Performs g q.decl policy s op e ok t ∧
      Continuation g q policy (if ok then y else n) t (earlier++[e]) pc slots events := by
  induction path generalizing later with
  | start => simp at eq
  | jump _ hit ih =>
    obtain ⟨_,_,_,_,_,_,_,past,site,performed,tail_⟩ := ih eq
    exact ⟨_,_,_,_,_,_,_,past,site,performed,tail_.next (.jump hit)⟩
  | act before hit one ih =>
    cases tail : later.reverse with
    | nil =>
      have done : later = [] := by simpa using congrArg List.reverse tail
      rw [done] at eq
      obtain ⟨rfl,rfl⟩ := last_inj eq
      exact ⟨_,_,_,_,_,_,_,before,hit,one,.here⟩
    | cons end_ ys =>
      have done : later = ys.reverse ++ [end_] := by simpa using congrArg List.reverse tail
      rw [done,←List.cons_append,←List.append_assoc] at eq
      obtain ⟨_,_,_,_,_,_,_,past,site,performed,tail_⟩ := ih (last_inj eq).1
      exact ⟨_,_,_,_,_,_,_,past,site,performed,tail_.next (.act hit one)⟩
  | localTransfer _ no => contradiction

theorem Actual.returned_call (path : Actual g q policy start pc slots events)
    (eq : events = earlier ++ Event.returned call ok reply :: later) :
    ∃ at_ s ws y n, Actual g q policy start at_ s earlier ∧
      q.code[at_]? = some (.step (.call call.name call.types call.args ws) y n) ∧
      invocation s call.name call.types call.args ws = call ∧ Reply g policy call ok reply ∧
      Continuation g q policy (if ok then y else n) (restoreArgs (moveArgs s call.args) call.args reply)
        (earlier++[.returned call ok reply]) pc slots events := by
  obtain ⟨_,_,_,_,_,_,_,before,site,action,tail_⟩ := path.at_event eq
  cases action
  exact ⟨_,_,_,_,_,before,site,rfl,by assumption,tail_⟩

def Departed (p : Program) (q : CheckedProc) (policy : RunPolicy) (initial : Slots)
    (k : Nat) (seen : Visit) (op : Op) (events : List Event) :=
  Projected p q policy initial k seen.slots seen.events ∧
    ∃ e ok slots rest, Performs p.graph q.decl policy seen.slots op e ok slots ∧ events = seen.events ++ e::rest

variable {p : Program} {q : CheckedProc} {policy : RunPolicy} {initial s : Slots} {v : Visit} {op : Op}

private theorem Departed.extend (h : Departed p q policy initial k v op log) :
    Departed p q policy initial k v op (log++more) := by
  obtain ⟨past,e,ok,slots,ys,act,rfl⟩ := h
  exact ⟨past,e,ok,slots,ys++more,act,by simp [List.append_assoc]⟩

theorem Segment.departed (run : Segment p q policy initial start i s log trail)
    (used : (k,v) ∈ trail) (site : p.read k = some (.step op y n)) :
    Departed p q policy initial k v op log := by
  induction run with
  | begin_ => cases used
  | jump _ hit _ ih =>
    rcases List.mem_cons.mp used with same|tail_
    · have eq := (Prod.mk.inj same).1
      rw [eq,hit] at site
      cases site
    · exact ih tail_
  | act prev hit one _ ih =>
    rcases List.mem_cons.mp used with same|tail_
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      cases Option.some.inj (hit.symm.trans site)
      exact ⟨prev.history,_,_,_,[],one,rfl⟩
    · exact (ih tail_).extend
  | transfer _ _ _ ih => exact (ih used).extend

theorem Phases.Samples.departed {xs : Phases} (h : xs.Samples p q policy initial s log seen)
    (at_ : xs.Marker k) (earlier : k < xs.stop) (site : p.read k = some (.step op y n)) :
    Departed p q policy initial k (seen k) op log := by
  obtain ⟨trail,run,recorded⟩ := h.once
  have mem := (List.mem_cons.mp (recorded k at_)).resolve_left (fun eq => Nat.ne_of_lt earlier (Prod.mk.inj eq).1)
  exact run.departed mem site

def ObservedAction (p : Program) (q : CheckedProc) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (initial : Slots) (k : Nat) (v : Visit) (op : Op) (m : Memory) (h : σ)
    (events : List Event) (mem : Memory) (host : σ) :=
  Projected p q policy initial k v.slots v.events ∧
    ∃ e ok slots tail_ before caller after reply,
      Performs p.graph q.decl policy v.slots op e ok slots ∧ events = v.events ++ e::tail_ ∧
      Effects p.graph policy oracle v.events m h before caller ∧ EffectOf p.graph policy oracle e before caller after reply ∧
      Effects p.graph policy oracle tail_ after reply mem host

theorem Departed.observed (act : Departed p q policy initial k v op log)
    (chain : Effects p.graph policy oracle log m h mem host) :
    ObservedAction p q policy oracle initial k v op m h log mem host := by
  obtain ⟨past,e,ok,out,rest,raw,rfl⟩ := act
  obtain ⟨_,_,left,right⟩ := chain.split
  cases right with | cons one next => exact ⟨past,e,ok,out,rest,_,_,_,_,raw,rfl,left,one,next⟩

theorem Phases.Samples.observed {xs : Phases} (points : xs.Samples p q policy initial s log seen)
    (chain : Effects p.graph policy oracle log m h mem host)
    (mark : xs.Marker k) (departed : k < xs.stop) (site : p.read k = some (.step op y n)) :
    ObservedAction p q policy oracle initial k (seen k) op m h log mem host :=
  (points.departed mark departed site).observed chain

/-- The visible source action has a corresponding concrete invocation
    prefix with the same slot values, memory and host state. Physical
    operand homes can differ from the lexical ones at that site. -/
theorem ObservedAction.physical {root : Serial.Entry σ} {entry : Serial.Entry σ}
    (action : ObservedAction p entry.proc policy oracle (entrySlots entry.proc entry.args) k v op entry.mem entry.host events mem host)
    (active : Serial.Activation p.graph policy oracle entry pc slots events mem host)
    (saved : Serial.Stack p.graph policy oracle root entry ks) :
    ∃ e ok out before h after state rest at_ other y n,
      Provider.Prefix p.graph policy oracle root.proc root.args root.mem root.host ⟨entry.proc,at_,v.slots⟩ ks before h ∧
      entry.proc.code[at_]? = some (.step other y n) ∧
      Performs p.graph entry.proc.decl policy v.slots op e ok out ∧ Performs p.graph entry.proc.decl policy v.slots other e ok out ∧
      EffectOf p.graph policy oracle e before h after state ∧
      events = v.events ++ e :: rest ∧ Effects p.graph policy oracle rest after state mem host := by
  obtain ⟨vis,e,ok,out,rest,before,h,after,state,act,eq,history,tick,tail_⟩ := action
  obtain ⟨at_,old,other,y,n,_,_,actual,fetch,performed,_⟩ := active.actual.at_event eq
  have same := actual.result_slots.symm.trans vis.result_slots
  subst old
  cases performed.status.symm.trans act.status
  cases performed.result_slots.symm.trans act.result_slots
  exact ⟨e,ok,out,before,h,after,state,rest,at_,other,y,n,actual.extend history saved.entered,fetch,act,performed,tick,eq,tail_⟩

/-- Recover an actual suspended worker with the exact slots at a
    designated earlier observation in the current history. -/
theorem Serial.Activation.earlier {root entry : Serial.Entry σ}
    (active : Serial.Activation p.graph policy oracle entry pc slots events mem host)
    (stack : Serial.Stack p.graph policy oracle root entry ks)
    (old : Projected p entry.proc policy (entrySlots entry.proc entry.args) i v.slots v.events)
    (earlier : v.events <+: events) :
    ∃ at_ before state rest,
      Provider.Prefix p.graph policy oracle root.proc root.args root.mem root.host ⟨entry.proc,at_,v.slots⟩ ks before state ∧
      events = v.events ++ rest ∧ Effects p.graph policy oracle v.events entry.mem entry.host before state ∧
      Effects p.graph policy oracle rest before state mem host := by
  obtain ⟨rest,equal⟩ := earlier
  cases rest with
  | nil =>
    simp only [List.append_nil] at equal
    subst events
    have same := active.actual.result_slots.symm.trans old.result_slots
    subst slots
    exact ⟨pc,mem,host,[],active.actual.extend active.effects stack.entered,by simp,active.effects,.nil⟩
  | cons x xs =>
    obtain ⟨at_,prior,_,_,_,_,_,walk,_⟩ := active.actual.at_event equal.symm
    have trace := active.effects
    rw [←equal] at trace
    obtain ⟨_,_,left,right⟩ := trace.split
    have same := walk.result_slots.symm.trans old.result_slots
    subst prior
    exact ⟨at_,_,_,_,walk.extend left stack.entered,equal.symm,left,right⟩

end Vive.Compiler.Correspondence.Frame.Order
