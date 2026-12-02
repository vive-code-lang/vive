-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Requires.Trail
import Vive.Core.Reference.Interleaving.Hosted

namespace Vive.Core.Reference.Provider.Requires
open Machine Interleaving.Hosted
open Scheduler (Activation Task)

inductive Parents (p : Checked) (policy : RunPolicy) (root : CheckedProc) (initial : Slots)
    (base : List Continuation) : CheckedProc → Slots → List Continuation → List Reply → Prop
  | root : Parents p policy root initial base root initial base []
  | push (outer : Parents p policy root initial base q start stack past)
      {path : Interleaving.Hosted.Path p policy q start pc slots} (recorded : Trail path replies)
      (site : q.code[pc]? = some (.step (.call name ts xs ws) y n))
      (prepare : prepareCall slots xs ws = .ok (some (actual,parents)))
      (found : p.procs.find? (·.decl.name == name) = some child) :
      Parents p policy root initial base child (entrySlots child actual)
        (⟨⟨q,pc,moveArgs slots xs⟩,xs,parents,y,n⟩ :: stack) (past ++ replies)

private theorem Parents.depth (parents : Parents p policy q args base child start ks log) :
    base.length ≤ ks.length := by
  induction parents <;> simp_all <;> omega

def During (p : Checked) (policy : RunPolicy) (q : CheckedProc) (args : Slots)
    (base : List Continuation) (f : Frame) (stack : List Continuation) (log : List Reply) :=
  ∃ start prior calls, Parents p policy q (entrySlots q args) base f.proc start stack prior ∧
    (∃ path : Interleaving.Hosted.Path p policy f.proc start f.pc f.slots, Trail path calls) ∧ log = prior ++ calls

theorem During.begin : During p policy q args base (frame q args) base [] :=
  ⟨_,_,_,.root,⟨.entry,.entry⟩,rfl⟩

theorem During.atRoot (prior : During p policy q args base f ks log) (depth : ks.length = base.length) :
    f.proc = q ∧ ∃ path : Interleaving.Hosted.Path p policy q (entrySlots q args) f.pc f.slots, Trail path log := by
  obtain ⟨_,_,_,saved,⟨path,seen⟩,rfl⟩ := prior
  obtain ⟨q',pc,s⟩ := f
  cases saved with
  | root => exact ⟨rfl,path,seen⟩
  | push outer _ _ _ _ => have := outer.depth; simp only [List.length_cons] at depth; omega

private theorem During.advance (prior : During p policy q args base f ks log)
    (step : InstructionStep p policy f ks m next) :
    ∀ g js n, next = .next g js n → base.length ≤ js.length → During p policy q args base g js log := by
  obtain ⟨_,_,_,saved,⟨path,seen⟩,rfl⟩ := prior
  intro g js n run deep
  cases step <;> try cases run
  case jump.refl site => exact ⟨_,_,_,saved,⟨.jump path site,.jump (site := site) seen⟩,rfl⟩
  case op.refl site ran => exact ⟨_,_,_,saved,⟨.op path site ran,.op (site := site) (ran := ran) seen⟩,rfl⟩
  case refused.refl site no => exact ⟨_,_,_,saved,⟨.windowRefused path site no,.refused (site := site) (refused := no) seen⟩,rfl⟩
  case call.refl site prep got _ =>
    refine ⟨_,_,_,.push saved seen site prep got,⟨.entry,.entry⟩,?_⟩
    simp
  case ret site =>
    obtain ⟨here,pc,slots⟩ := f
    cases saved with
    | root => cases base <;> cases run; simp at deep; omega
    | push outer earlier ins prep got =>
      cases run
      refine ⟨_,_,_,outer,⟨.call (by assumption) ins prep got path site,.call (site := ins) (prepared := prep) (found := got) (ret := site) earlier seen⟩,?_⟩
      exact List.append_assoc ..

def focus : List Bool → Task → Option Activation
  | [],.active a => some a
  | false :: path,.joining _ _ _ l _ => focus path l
  | true :: path,.joining _ _ _ _ r => focus path r
  | _,_ => none

private theorem onActive (found : focus route (.active a) = some b) : route = [] ∧ a = b := by
  cases route <;> simp_all [focus]

private theorem During.ordinary (prior : During p policy q args base a.frame a.stack log)
    (act : Action p policy m t u n) (start : focus route t = some a) (stop : focus route u = some b)
    (deep : base.length ≤ b.stack.length) : During p policy q args base b.frame b.stack log := by
  cases act with
  | same => cases start.symm.trans stop; exact prior
  | stop _ => obtain ⟨rfl,_⟩ := onActive start; contradiction
  | joined => obtain ⟨rfl,_⟩ := onActive stop; contradiction
  | launch _ _ _ => obtain ⟨rfl,_⟩ := onActive start; contradiction
  | advance ran =>
    obtain ⟨rfl,rfl⟩ := onActive start
    cases stop
    exact prior.advance (InstructionStep.observed ran) _ _ _ rfl deep
  | denied site can =>
    obtain ⟨rfl,rfl⟩ := onActive start
    cases stop
    obtain ⟨_,_,_,saved,⟨path,seen⟩,rfl⟩ := prior
    exact ⟨_,_,_,saved,⟨.denied path site can,.denied (site := site) (can := can) seen⟩,rfl⟩
  | scheduled site action =>
    obtain ⟨rfl,rfl⟩ := onActive start
    cases stop
    obtain ⟨_,_,_,saved,⟨path,seen⟩,rfl⟩ := prior
    exact ⟨_,_,_,saved,⟨.scheduled path site action,.scheduled (site := site) (effect := action) seen⟩,rfl⟩

/-- A wait, a primitive or a step in a different worker contributes
    no reply. A completed foreign call records its actual operands. -/
inductive Picked {p : Checked} {driver : Interleaving.Hosted.Driver σ} {cfg : Runtime.Service.RunOptions}
    {policy : RunPolicy} : List Bool → {t : Task} → {w : Scheduler.World} → {host : σ} →
    {u : Task} → {v : Scheduler.World} → {next : σ} →
    Event driver p cfg policy t w host u v next → List Reply → Prop where
  | ordinary : Picked route (.ordinary ran action) []
  | wait : Picked [] (.wait r waiting) []
  | call {w : Scheduler.World} {r : Request p a} (h : Receipt driver r w.memory host out next) :
      Picked [] (.call h) [⟨r.leaf,r.actual,out.ok,out.slots⟩]
  | left (h : Picked route event calls) : Picked (false::route) (.left event) calls
  | right (h : Picked route event calls) : Picked (true::route) (.right event) calls
  | leftOnly : Picked (true::route) (.left event) []
  | rightOnly : Picked (false::route) (.right event) []

theorem During.step (event : Event driver p cfg policy t w host u v next)
    (start : focus route t = some a) (stop : focus route u = some b)
    (prior : During p policy q args base a.frame a.stack log)
    (deep : base.length ≤ b.stack.length) :
    ∃ extra, Picked route event extra ∧ During p policy q args base b.frame b.stack (log ++ extra) := by
  induction event generalizing route with
  | ordinary step action =>
    exact ⟨[],.ordinary (ran := step) (action := action),by simpa using prior.ordinary action start stop deep⟩
  | wait r waiting =>
    obtain ⟨rfl,rfl⟩ := onActive start
    cases stop
    exact ⟨[],.wait (r := r) (waiting := waiting),by simpa using prior⟩
  | @call a w out host after r receipt =>
    obtain ⟨rfl,rfl⟩ := onActive start
    cases stop
    obtain ⟨_,_,_,saved,⟨path,seen⟩,rfl⟩ := prior
    have logged := Trail.native (site := r.site) (prepared := r.prepared) (found := resolved r.found)
      seen receipt.supplied r.native
    exact ⟨_,.call receipt,_,_,_,saved,⟨_,logged⟩,List.append_assoc ..⟩
  | left e ih =>
    cases route with
    | nil => contradiction
    | cons dir rest =>
      cases dir
      · obtain ⟨cs,h,after⟩ := ih (route := rest) start stop
        exact ⟨cs,.left h,after⟩
      · simp only [focus] at start stop
        cases start.symm.trans stop
        exact ⟨[],.leftOnly (event := e),by simpa using prior⟩
  | right e ih =>
    cases route with
    | nil => contradiction
    | cons dir rest =>
      cases dir
      · simp only [focus] at start stop
        cases start.symm.trans stop
        exact ⟨[],.rightOnly (event := e),by simpa using prior⟩
      · obtain ⟨cs,h,after⟩ := ih (route := rest) start stop
        exact ⟨cs,.right h,after⟩

variable {driver : Interleaving.Hosted.Driver σ} {cfg : Runtime.Service.RunOptions}
  {policy : RunPolicy} {admit : Nat → Activation → Bool}

/-- Chronological projection of the actual steps at one location of
    the join tree. A sibling may change shared memory between replies. -/
inductive Transcript (driver : Interleaving.Hosted.Driver σ) (p : Checked)
    (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) (admit : Nat → Activation → Bool)
    (route : List Bool) : Task → Scheduler.World → σ → List Nat → Task → Scheduler.World → σ → List Reply → Prop
  | empty : Transcript driver p cfg policy admit route t w host [] t w host []
  | next (ran : step driver p cfg policy tick (w,host) t (admit tick) = .ok (u,v,h))
      {event : Event driver p cfg policy t w host u v h} (first : Picked route event xs)
      (rest : Transcript driver p cfg policy admit route u v h ticks last world final ys) :
      Transcript driver p cfg policy admit route t w host (tick :: ticks) last world final (xs ++ ys)

/-- Select one dynamic invocation. From its entry to the observed site
    the worker does not itself fork or pop the invocation's frame. -/
def Active (driver : Interleaving.Hosted.Driver σ) (p : Checked) (cfg : Runtime.Service.RunOptions)
    (policy : RunPolicy) (admit : Nat → Activation → Bool) (route : List Bool) (depth : Nat)
    (t : Task) (w : Scheduler.World) (host : σ) (ticks : List Nat) :=
  ∀ pre post, ticks = pre ++ post → ∀ task mem state,
    run driver p cfg policy t (w,host) pre admit = .ok (task,mem,state) →
    ∃ a, focus route task = some a ∧ depth ≤ a.stack.length

private theorem During.run {base : List Continuation}
    (scope : Active driver p cfg policy admit route base.length t w host ticks)
    (valid : Forest source p names policy root init t) (safe : Control p names)
    (hosted : Respondent p names driver)
    (start : focus route t = some a) (past : During p policy q args base a.frame a.stack log)
    (done : Interleaving.Hosted.run driver p cfg policy t (w,host) ticks admit = .ok (u,v,next))
    (last : focus route u = some b) :
    ∃ calls, Transcript driver p cfg policy admit route t w host ticks u v next calls ∧
      During p policy q args base b.frame b.stack (log ++ calls) := by
  induction ticks generalizing t w host a log with
  | nil => cases done; cases start.symm.trans last; exact ⟨[],.empty,by simpa using past⟩
  | cons tick ts ih =>
    obtain ⟨⟨middle,mem,state⟩,first,many⟩ := Result.bind_ok done
    have active : Active driver p cfg policy admit route base.length middle mem state ts := by
      intro pre post part task world h ran
      apply scope (tick :: pre) post (by simp [part]) task world h
      simp only [Interleaving.Hosted.run,first,bind,Except.bind,ran]
    obtain ⟨mid,atMid,depth⟩ := active [] ts rfl _ _ _ rfl
    obtain ⟨new,event⟩ := valid.step safe hosted first
    obtain ⟨takes,picked,prior⟩ := past.step event start atMid depth
    obtain ⟨rest,walk,result⟩ := ih active new atMid prior many
    exact ⟨_,.next first picked walk,by simpa only [List.append_assoc] using result⟩

/-- The interval may start deep inside an arbitrary scheduled worker.
    Its final program counter and slots have a history using exactly
    that invocation's provider responses, in time order. -/
theorem scheduled {a b : Activation}
    (valid : Forest source p names policy root init t) (safe : Control p names)
    (hosted : Respondent p names driver)
    (start : focus route t = some a) (entry : a.frame = Machine.frame q args)
    (scope : Active driver p cfg policy admit route a.stack.length t w host ticks)
    (done : Interleaving.Hosted.run driver p cfg policy t (w,host) ticks admit = .ok (u,v,next))
    (last : focus route u = some b) (level : b.stack.length = a.stack.length) :
    b.frame.proc = q ∧
    ∃ calls, Transcript driver p cfg policy admit route t w host ticks u v next calls ∧
      ∃ path : Interleaving.Hosted.Path p policy q (entrySlots q args) b.frame.pc b.frame.slots, Trail path calls := by
  have initial : During p policy q args a.stack a.frame a.stack [] := by rw [entry]; exact .begin
  obtain ⟨_,transcript,history⟩ := initial.run scope valid safe hosted start done last
  obtain ⟨same,path,recorded⟩ := history.atRoot level
  exact ⟨same,_,transcript,path,recorded⟩

theorem scheduled_before {a b : Activation}
    (accepted : check p test cut = true) (guarded : (avoids? cut q target).isSome = true)
    (valid : Forest source p names policy root init t) (safe : Control p names)
    (hosted : Respondent p names driver)
    (start : focus route t = some a) (entry : a.frame = Machine.frame q args)
    (scope : Active driver p cfg policy admit route a.stack.length t w host ticks)
    (done : Interleaving.Hosted.run driver p cfg policy t (w,host) ticks admit = .ok (u,v,next))
    (last : focus route u = some b) (level : b.stack.length = a.stack.length)
    (site : b.frame.proc.code[b.frame.pc]? = some ins) (hit : target ins = true) :
    ∃ calls, Transcript driver p cfg policy admit route t w host ticks u v next calls ∧
      ∃ r ∈ calls, test r.leaf = true ∧ r.ok = true := by
  obtain ⟨same,_,transcript,_,recorded⟩ := scheduled valid safe hosted start entry scope done last level
  rw [same] at site
  exact ⟨_,transcript,recorded.before accepted guarded site hit⟩

end Vive.Core.Reference.Provider.Requires
