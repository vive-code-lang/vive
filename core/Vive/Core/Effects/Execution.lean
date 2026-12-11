-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Effects.Host
import Vive.Core.Reference.FrameOccupancy.Composition.Sound

/-! An invariant over arbitrary interleavings of actual interpreter steps.
    Memory is a parameter of each step, so the proof need not assume a
    serial order for byte writes. Blocking is defined by provider contracts. -/
namespace Vive.Core.Effects.Control

variable {contracts : Contracts}
open Progress (World Cursor Actor History Step update spawn)
open Reference.FrameOccupancy hiding entry

structure Live where
  frame : Reference.Machine.Frame
  stack : List Reference.Machine.Continuation

def Live.cursor (a : Live) : Reference.Machine.Next → Cursor Live
  | .next f stack _ => .run ⟨f,stack⟩
  | .stop (.returned ok slots) _ => .done ok ⟨{a.frame with slots},[]⟩
  | .stop (.fault _) _ => .done false a

inductive Resembles (env : Handles) : Cursor Thread → Cursor Live → Prop where
  | active (h : Tracks env t a.frame a.stack) : Resembles env (.run t) (.run a)
  | waiting (h : Tracks env t a.frame a.stack) : Resembles env (.join t) (.join a)
  | done (h : Matches env t.active.slots a.frame.slots) : Resembles env (.done ok t) (.done ok a)

structure Execution (cert : Certificate p entry contracts) (env : Handles)
    (w : World Thread) (v : World Live) : Prop where
  history : History (network p cert.proc contracts) w
  resources : w.resources = v.resources
  actors : Progress.Related (Resembles env) w.actors v.actors

namespace Execution
variable {cert : Certificate p entry contracts} {env : Handles} {a : Live} {who : Actor}

theorem start (size : env.inputs.size = cert.proc.decl.args.length) :
    Execution cert env (network p cert.proc contracts).initial
      {actors := [([],.run ⟨Reference.Machine.frame cert.proc env.inputs,[]⟩)]} :=
  ⟨.entry,rfl,.cons (.active (Tracks.initial size)) .nil⟩

theorem active (h : Execution cert env w v) (pick : v.actors.lookup who = some (.run a)) :
    ∃ t, w.actors.lookup who = some (.run t) ∧ Tracks env t a.frame a.stack := by
  obtain ⟨_,hit,_,ok,_⟩ := h.actors.at pick
  cases ok with | active frames => exact ⟨_,hit,frames⟩

private theorem edit (h : Execution cert env w v)
    (step : Step (network p cert.proc contracts) w (update w who c)) (next : Resembles env c d) :
    Execution cert env (update w who c) (update v who d) :=
  ⟨.step h.history step,h.resources,h.actors.set next who⟩

private theorem successor (h : Execution cert env w v)
    (next : Represented (network p cert.proc contracts) w who t env out) :
    ∃ u, Execution cert env u (update v who (a.cursor out)) := by
  cases out with
  | next f stack mem =>
    obtain ⟨k,agrees,edge⟩ := next
    exact ⟨_,h.edit edge (.active (a := ⟨f,stack⟩) agrees)⟩
  | stop stop mem =>
    cases stop with
    | fault => contradiction
    | returned b slots => exact ⟨_,h.edit next.2 (.done (a := ⟨{a.frame with slots},[]⟩) next.1)⟩

/-- The actual transition determines the branch and value updates. No
    hypothesis about the correctness of an inferred call summary is used. -/
theorem step (h : Execution cert env w v) (pick : v.actors.lookup who = some (.run a))
    (found : p.procedure a.frame.proc.decl.name = .ok a.frame.proc)
    (local_ : a.frame.proc.decl.nativeLeaf.isSome = false)
    (outside : ∀ y n, a.frame.proc.code[a.frame.pc]? ≠ some (.step .joinStart y n))
    (shape : ∀ op y n, a.frame.proc.code[a.frame.pc]? = some (.step op y n) → Shaped op a.frame.slots)
    (ran : Reference.Machine.advance p policy a.frame a.stack mem = .ok out) :
    ∃ u, Execution cert env u (update v who (a.cursor out)) := by
  obtain ⟨_,hit,taken⟩ := h.active pick
  apply h.successor
  exact ordinary_step cert.closed h.history hit taken found local_ outside shape ran

/-- Derive the only layout premise of ordinary simulation from the
    independent ownership certificate of the active worker. -/
theorem checkedStep (h : Execution cert env w v) (pick : v.actors.lookup who = some (.run a))
    (frames : Composition.Certificate source p name hosted)
    (resolved : p.findProc? name = some root) (inputs : Composition.Inputs p.records root.decl args)
    (current : Reference.Provider.Current p policy (Composition.Supply p.records)
      root (Reference.entrySlots root args) a.frame a.stack)
    (found : p.procedure a.frame.proc.decl.name = .ok a.frame.proc)
    (local_ : a.frame.proc.decl.nativeLeaf.isSome = false)
    (outside : ∀ y n, a.frame.proc.code[a.frame.pc]? ≠ some (.step .joinStart y n))
    (ran : Reference.Machine.advance p policy a.frame a.stack mem = .ok out) :
    ∃ u, Execution cert env u (update v who (a.cursor out)) := by
  apply h.step pick found local_ outside _ ran
  intro op y n site src ids vs eq held
  subst op
  exact frames.unpacks resolved inputs current site held

/-- An allocation denied by the scheduler leaves the actual frame unchanged. -/
theorem denied (h : Execution cert env w v) (pick : v.actors.lookup who = some (.run a))
    (found : p.procedure a.frame.proc.decl.name = .ok a.frame.proc)
    (local_ : a.frame.proc.decl.nativeLeaf.isSome = false)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (eligible : Reference.Provider.allocation op) :
    ∃ u, Execution cert env u (update v who (.run ⟨{a.frame with pc := n},a.stack⟩)) := by
  obtain ⟨t,hit,hf⟩ := h.active pick
  let slots := t.active.slots
  have head := classified cert.closed h.history hit
  rw [observed_at hf.current found local_ site] at head
  have opts : (network p cert.proc contracts).head t =
      .silent [t.move y (keep slots op true),t.move n (keep slots op false)] := by
    cases op <;> try contradiction
    all_goals simp only [instruction,transfer,batch,ite_self] at head
    all_goals exact (Except.ok.inj head).symm
  have held : Matches env (keep slots op false) a.frame.slots :=
    hf.current.slots.footprint rfl (fun _ _ => rfl)
  refine ⟨_,h.edit (.localStep hit opts (List.mem_cons_of_mem _ List.mem_cons_self)) ?_⟩
  exact .active ⟨⟨hf.current.name,rfl,held⟩,hf.stack⟩

/-- Bank primitives may also move saved words or dispose of owned
    places. Their implicit writes erase handle identities conservatively. -/
theorem bank (h : Execution cert env w v) (pick : v.actors.lookup who = some (.run a))
    (found : p.procedure a.frame.proc.decl.name = .ok a.frame.proc)
    (local_ : a.frame.proc.decl.nativeLeaf.isSome = false)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.bank op) y n))
    (ran : Reference.Provider.Observed a.frame.proc.decl (.bank op) a.frame.slots ok after) :
    ∃ u, Execution cert env u (update v who (.run ⟨{a.frame with pc := if ok then y else n,slots := after},a.stack⟩)) := by
  obtain ⟨t,hit,hf⟩ := h.active pick
  have head := classified cert.closed h.history hit
  rw [observed_at hf.current found local_ site] at head
  let slots := keep t.active.slots (.bank op)
  have opts : (network p cert.proc contracts).head t = .silent [t.move y (slots true),t.move n (slots false)] := by
    simp only [instruction,transfer,batch,ite_self] at head
    exact (Except.ok.inj head).symm
  have held : Matches env (slots ok) after :=
    hf.current.slots.footprint ran.size (fun _ kept => by cases kept)
  have edge : t.move (if ok then y else n) (slots ok) ∈ [t.move y (slots true),t.move n (slots false)] := by
    cases ok <;> simp
  exact ⟨_,h.edit (.localStep hit opts edge) (.active ⟨⟨hf.current.name,rfl,held⟩,hf.stack⟩)⟩

theorem enter (h : Execution cert env w v) (pick : v.actors.lookup who = some (.run a))
    (found : p.procedure a.frame.proc.decl.name = .ok a.frame.proc)
    (local_ : a.frame.proc.decl.nativeLeaf.isSome = false)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts args ws) y n))
    (prepared : Reference.prepareCall a.frame.slots args ws = .ok (some (values,parents)))
    (called : p.procedure name = .ok target) :
    ∃ u, Execution cert env u (update v who (.run
      ⟨Reference.Machine.frame target values,
        ⟨{a.frame with slots := Reference.moveArgs a.frame.slots args},args,parents,y,n⟩::a.stack⟩)) := by
  obtain ⟨_,hit,taken⟩ := h.active pick
  obtain ⟨go,holds⟩ := enter_call cert.closed h.history hit taken found local_ site prepared called
  exact ⟨_,h.edit go (.active holds)⟩

theorem dispatch (h : Execution cert env w v) (pick : v.actors.lookup who = some (.run a))
    (found : p.procedure a.frame.proc.decl.name = .ok a.frame.proc)
    (local_ : a.frame.proc.decl.nativeLeaf.isSome = false)
    (fork : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart y n))
    (site : Parallel.site a.frame.proc a.frame.pc = .ok j) :
    ∃ l r, p.procedure j.left.name = .ok l ∧ p.procedure j.right.name = .ok r ∧
      (∃ u, Execution cert env u (spawn v who a
        ⟨Reference.Machine.frame l ((j.left.slots.map fun i => a.frame.slots[i]!).toArray),[]⟩
        ⟨Reference.Machine.frame r ((j.right.slots.map fun i => a.frame.slots[i]!).toArray),[]⟩)) ∧
      (∃ u, Execution cert env u (update v who (.run ⟨{a.frame with pc := j.unstarted},a.stack⟩))) := by
  obtain ⟨_,hit,taken⟩ := h.active pick
  obtain ⟨l,r,lf,rf,x,z,go,no⟩ := dispatch_step cert.closed h.history hit taken found local_ fork site
  exact ⟨l,r,lf,rf,⟨_,.step h.history go,h.resources,
    .cons (.active x) (.cons (.active z) (h.actors.set (.waiting taken) who))⟩,
    ⟨_,h.edit no (.active ⟨⟨taken.current.name,rfl,taken.current.slots⟩,taken.stack⟩)⟩⟩

theorem join (h : Execution cert env w v) (pick : v.actors.lookup who = some (.join a))
    (left : v.actors.lookup (who ++ [true]) = some (.done b x))
    (right : v.actors.lookup (who ++ [false]) = some (.done c y))
    (found : p.procedure a.frame.proc.decl.name = .ok a.frame.proc)
    (site : Parallel.site a.frame.proc a.frame.pc = .ok j) :
    let slots := Reference.moveArgs a.frame.slots (j.left.slots ++ j.right.slots)
    let returned := Reference.restoreArgs (Reference.restoreArgs slots j.left.slots x.frame.slots)
      j.right.slots y.frame.slots
    ∃ u, Execution cert env u (Progress.resume v who
      ⟨{a.frame with pc := j.continuation b c,slots := returned},a.stack⟩) := by
  obtain ⟨_,hit,_,gate,_⟩ := h.actors.at pick
  obtain ⟨_,lh,_,le,_⟩ := h.actors.at left
  obtain ⟨_,rh,_,re,_⟩ := h.actors.at right
  cases gate with
  | waiting parent =>
    cases le with
    | done child =>
      cases re with
      | done other =>
        have edge := rejoin_step (contracts := contracts) (q := cert.proc) hit lh rh
          (parent.current.name ▸ found) (parent.current.pc ▸ site)
        have next := parent.rejoin (gate := j) (a := b) (b := c) child other
        exact ⟨_,.step h.history edge,h.resources,
          (h.actors.filter (fun i => i != who ++ [true] && i != who ++ [false])).set (.active next) who⟩


theorem callback (h : Execution cert env w v) (pick : v.actors.lookup who = some (.run a))
    (found : p.procedure a.frame.proc.decl.name = .ok a.frame.proc)
    (native : a.frame.proc.decl.nativeLeaf.isSome)
    (cb : a.frame.proc.decl.callback = some (name,types)) (first : a.frame.pc = 0)
    (target : p.procedure name = .ok callee) (arity : others.size + 1 = callee.decl.args.length) :
    (∃ u, Execution cert env u (update v who (.run
      ⟨Reference.Machine.frame callee (#[a.frame.slots[0]!] ++ others),
        ⟨{a.frame with slots := Reference.moveArgs a.frame.slots [0]},[0],[],0,0⟩::a.stack⟩))) ∧
    (∃ u, Execution cert env u (update v who (.run ⟨{a.frame with pc := 1},a.stack⟩))) := by
  obtain ⟨_,hit,taken⟩ := h.active pick
  obtain ⟨_,eq,go,no⟩ := callback_step cert.closed h.history hit (taken.current.name ▸ found)
    native cb (taken.current.pc.trans first)
  cases Except.ok.inj (eq.symm.trans target)
  exact ⟨⟨_,h.edit go (.active (taken.callback arity))⟩,
    ⟨_,h.edit no (.active ⟨⟨taken.current.name,rfl,taken.current.slots⟩,taken.stack⟩)⟩⟩

theorem reply (h : Execution cert env w v) (pick : v.actors.lookup who = some (.run a))
    (site : w.actors.lookup who = some (.run t))
    (found : p.procedure a.frame.proc.decl.name = .ok a.frame.proc)
    (native : a.frame.proc.decl.nativeLeaf.isSome) (contract : contracts a.frame.proc.decl = some c)
    (ready : a.frame.pc = 1 ∨ (a.frame.pc = 0 ∧ a.frame.proc.decl.callback = none))
    (issued_ : Supplies contracts env t a.frame.proc.decl c ok (Reference.Provider.commit a.frame.proc.decl a.frame.slots staged ok))
    (agrees : Honors a.frame.proc.decl c who v.resources after t ok) :
    ∃ u, Execution cert env u (update {v with resources := after} who (.run
      ⟨{a.frame with pc := if ok then 2 else 3,
                     slots := Reference.Provider.commit a.frame.proc.decl a.frame.slots staged ok},a.stack⟩)) := by
  obtain ⟨_,hit,taken⟩ := h.active pick
  cases Cursor.run.inj (Option.some.inj (hit.symm.trans site))
  have go := provider_step (q := cert.proc) site (taken.current.name ▸ found)
    native contract (taken.current.pc ▸ ready) (h.resources ▸ agrees)
    (recognizes h.history site (taken.current.name ▸ found) native contract (taken.current.pc ▸ ready))
  refine ⟨_,.step h.history go,rfl,h.actors.set ?_ who⟩
  refine .active ⟨⟨?_,rfl,taken.current.slots.response issued_⟩,taken.stack⟩
  exact taken.current.name

theorem exit (h : Execution cert env w v) (pick : v.actors.lookup who = some (.run a))
    (found : p.procedure a.frame.proc.decl.name = .ok a.frame.proc)
    (native : a.frame.proc.decl.nativeLeaf.isSome) (contract : contracts a.frame.proc.decl = some c)
    (pc : a.frame.pc = if ok then 2 else 3) (mem) :
    ∃ u, Execution cert env u (update v who (a.cursor (match a.stack with
      | [] => .stop (.returned ok a.frame.slots) mem
      | k::ks => .next {k.caller with pc := if ok then k.yes else k.no
                                      slots := Reference.restoreArgs k.caller.slots k.args
                                        (Reference.restoreParents k.parents a.frame.slots)} ks mem))) := by
  obtain ⟨_,hit,taken⟩ := h.active pick
  exact h.successor (provider_exit hit (taken.current.name ▸ found) native contract
    (taken.current.pc.trans pc) taken mem)

end Execution


/-- A blocking request is read from the actual ABI arguments before
    any output is published. A fresh result has no handle yet. -/
def Request (env : Handles) (a : Live) (c : Provider) (e : Event) : Prop :=
  ∀ mem, ∃ got, Reference.Provider.observe a.frame.proc.decl [] c a.frame.slots ⟨false,#[],mem⟩ = some got ∧
    got.label = e.label ∧ got.wait = e.wait ∧ got.payload = e.payload ∧
    observed got.mode [] = env.word e.mode ∧
    observed got.resource [] = (if c.fresh then none else env.word e.resource)

structure Blocked (p : Checked) (env : Handles) (v : World Live) (who : Actor) (a : Live)
    (c : Provider) (contracts : Contracts := Proc.providerEffect) : Prop where
  found : p.procedure a.frame.proc.decl.name = .ok a.frame.proc
  native : a.frame.proc.decl.nativeLeaf.isSome
  contract : contracts a.frame.proc.decl = some c
  pending : a.frame.pc = 1 ∨ (a.frame.pc = 0 ∧ a.frame.proc.decl.callback = none)
  waits : c.wait ≠ .immediate
  unavailable : ∀ e rs, Request env a c e → Progress.event v.resources who e = .ok rs → rs = []

/-- A global wait requires all live actors to be waiting at an
    unavailable provider and every join to lack a completed child. -/
structure Stalled (p : Checked) (env : Handles) (v : World Live) (contracts : Contracts := Proc.providerEffect) : Prop where
  waits : ∀ id a, v.actors.lookup id = some (.run a) → ∃ c, Blocked p env v id a c contracts
  joins : ∀ id a l r x y, v.actors.lookup id = some (.join a) →
    v.actors.lookup (id ++ [true]) = some (.done l x) →
    v.actors.lookup (id ++ [false]) ≠ some (.done r y)

namespace Execution
variable {cert : Certificate p entry contracts} {env : Handles}

private theorem pending (h : Execution cert env w v) (stalled : Stalled p env v contracts)
    (picked : w.actors.lookup who = some (.run t)) :
    ∃ e y n, (network p cert.proc contracts).head t = .act e y n ∧
      ∀ rs, Progress.event w.resources who e = .ok rs → rs = [] := by
  obtain ⟨_,actual,_,pair,_⟩ := h.actors.flip.at picked
  cases pair with
  | @active _ a tracks =>
    obtain ⟨c,no⟩ := stalled.waits _ _ actual
    have hit := classified cert.closed h.history picked
    have found := no.found
    rw [← tracks.current.name] at found
    have ready := tracks.current.pc ▸ no.pending
    have port := recognizes h.history picked found no.native no.contract ready
    rw [provider_observed found no.native no.contract ready] at hit
    cases e : interaction a.frame.proc.decl c t with
    | none => simp [issue,port,no.waits,e] at hit
    | some named =>
      simp only [issue,port,bind,Except.bind,pure,Except.pure,beq_iff_eq,no.waits,↓reduceIte,e,Bool.or_eq_true] at hit
      split at hit
      · contradiction
      · rename_i known
        have id : named.resource ≠ .unknown := fun bad => known (.inl bad)
        have mode : named.mode ≠ .unknown := fun bad => known (.inr bad)
        have request : Request env a c named := by
          intro mem
          have fresh : Issued env t c false #[] := by intro i wrong; contradiction
          simpa using identifies tracks.current.slots ⟨false,#[],mem⟩ fresh e id mode
        refine ⟨_,_,_,(Except.ok.inj hit).symm,?_⟩
        intro rs ok
        rw [h.resources] at ok
        exact no.unavailable named rs request ok

theorem no_deadlock (h : Execution cert env w v) (stalled : Stalled p env v contracts) : Progress.complete v := by
  rcases Progress.no_deadlock cert.closed h.history with done | ⟨_,step⟩
  · have actors := h.actors
    simp only [Progress.complete] at done
    split at done
    · rename_i who ok f eq
      rw [eq] at actors
      cases v
      cases actors with
      | cons pair rest => cases pair; cases rest; rfl
    · contradiction
  · cases step with
    | rejoin picked left right =>
      obtain ⟨_,here,_,pair,_⟩ := h.actors.flip.at picked
      obtain ⟨_,lh,_,lp,_⟩ := h.actors.flip.at left
      obtain ⟨_,rh,_,rp,_⟩ := h.actors.flip.at right
      cases pair; cases lp; cases rp
      exact (stalled.joins _ _ _ _ _ _ here lh rh).elim
    | act pick head go take =>
      obtain ⟨_,_,_,current,disabled⟩ := h.pending stalled pick
      rw [head] at current
      cases current
      rw [disabled _ go] at take
      contradiction
    | localStep pick head _ | launch pick head | refuse pick head | retire pick head =>
      obtain ⟨_,_,_,current,_⟩ := h.pending stalled pick
      rw [head] at current
      cases current
end Execution
end Vive.Core.Effects.Control
