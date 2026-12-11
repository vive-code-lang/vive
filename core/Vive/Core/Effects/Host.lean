-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Effects.Simulation
import Vive.Core.Reference.Provider.Observation

namespace Vive.Core.Effects.Control

variable {contracts : Contracts}

/-- The successful creation of a resource fixes its handle for this
    occurrence. A refused allocation places no restriction on the word. -/
def Issued (env : Handles) (t : Thread) (c : Provider) (ok : Bool) (out : Reference.Slots) :=
  ∀ i, ok → c.fresh → c.slot = some i → out[i]! = some (.word (env.issued (t.sites.map Prod.snd)))

/-- The transmitted buffer is identified at the receiving slot.
    Unmentioned payloads carry no additional name obligation. -/
def Delivered (contracts : Contracts) (env : Handles) (d : Proc) (c : Provider) (ok : Bool) (out : Reference.Slots) :=
  ∀ (i : Nat), Known env (contracts.incoming d c i ok) out[i]!

def Supplies (contracts : Contracts) (env : Handles) (t : Thread) (d : Proc) (c : Provider) (ok : Bool) (out : Reference.Slots) :=
  if contracts.batches.isNone then Issued env t c ok out
  else Issued env t c ok out ∧ Delivered contracts env d c ok out

theorem Supplies.fresh (supply : Supplies contracts env t d c ok out) : Issued env t c ok out := by
  unfold Supplies at supply
  split at supply <;> first | exact supply | exact supply.1

theorem Supplies.received (supply : Supplies contracts env t d c ok out) : Delivered contracts env d c ok out := by
  unfold Supplies at supply
  split at supply
  · rename_i nil
    intro i
    simp only [Contracts.incoming,Contracts.carrier,nil,↓reduceIte,Option.getD_none,ite_self]
    exact .hidden
  · exact supply.2

theorem Supplies.make (fresh : Issued env t c ok out) (got : Delivered contracts env d c ok out) :
    Supplies contracts env t d c ok out := by
  unfold Supplies
  split <;> first | exact fresh | exact ⟨fresh,got⟩

theorem Matches.response (before : Matches env t.active.slots actual)
    (reply : Supplies contracts env t d c ok (Reference.Provider.commit d actual staged ok)) :
    Matches env (response d c t ok contracts).active.slots (Reference.Provider.commit d actual staged ok) := by
  let result := (Control.response d c t ok contracts).active.slots
  have length : result.size = d.args.length := by simp [result,Control.response,Thread.move]
  refine ⟨by simp [Control.response,Thread.move,Reference.Provider.commit],?_⟩
  intro i
  change Known env result[i]! _
  by_cases bound : i < d.args.length
  · rw [getElem!_pos result i (by rwa [length])]
    simp only [result, Control.response,Thread.move,Array.getElem_mapIdx,List.getElem_toArray]
    cases live : d.liveOnExit ok d.args[i]
    · simp [Known.opaque]
    · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
      split
      · rename_i new_
        simp only [Bool.and_eq_true,beq_iff_eq] at new_
        rw [reply.fresh _ new_.1.1 new_.1.2 new_.2]
        exact Known.issued _ _
      · by_cases input : d.args[i].live <;> simp only [input,↓reduceIte]
        · rw [Reference.Provider.commit_at (getElem?_pos d.args i bound),live,input]
          exact before.slot i
        · exact reply.received i
  · rw [getElem!_neg result i (by rwa [length])]
    exact Known.opaque _ _

private theorem read_atom (x : Identity) : atPath (one x) [] = x := by
  cases x <;> rfl

private theorem named (slots : Slots) (i : Nat) :
    atPath (slots.map (one ∘ Name.whole))[i]! [] = slots[i]!.whole := by
  by_cases inside : i < slots.size
  · rw [getElem!_pos (slots.map _) i (by simpa using inside),getElem!_pos slots i inside]
    simp [read_atom]
  · rw [getElem!_neg (slots.map _) i (by simpa using inside),getElem!_neg slots i inside]
    rfl

/-- A modeled lock or channel event names the exact provider argument
    and wait mode. Creation instead names the newly returned handle. -/
theorem identifies (tracks : Matches env t.active.slots actual)
    (out : Reference.Effect) (fresh : Issued env t c out.ok out.slots)
    (action : interaction d c t = some e)
    (resource : e.resource ≠ .unknown) (mode : e.mode ≠ .unknown) :
    ∃ got, Reference.Provider.observe d [] c actual out = some got ∧
      got.label = e.label ∧ got.wait = e.wait ∧ got.payload = e.payload ∧
      observed got.mode [] = env.word e.mode ∧
      observed got.resource [] = (if c.fresh && !out.ok then none else env.word e.resource) := by
  cases pos : c.slot with
  | none => simp [interaction,Provider.event,pos] at action
  | some i =>
    let ask := c.mode.elim (.literal 1 : Identity) (fun j => t.active.slots[j]!.whole)
    let handle := if c.fresh then issued t else t.active.slots[i]!.whole
    have exact_ : e = ⟨c.effect,handle,c.wait,ask,c.payload d []⟩ := by
      cases issued_ : c.fresh <;> simp [interaction,Provider.event,pos,named,issued_,handle,ask] at action ⊢ <;>
        exact action.symm
    subst e
    simp only [Reference.Provider.observe,pos,Option.map_some,Option.some.injEq]
    refine ⟨_,rfl,rfl,rfl,rfl,?_,?_⟩
    · cases requested : c.mode with
      | none => simp [ask,requested,observed,bare,Handles.word]
      | some j =>
        have used : t.active.slots[j]!.whole ≠ .unknown := by simpa [ask,requested] using mode
        simpa [ask,requested] using (tracks.slot _).handle used
    · cases created : c.fresh
      · have used : t.active.slots[i]!.whole ≠ .unknown := by simpa [handle,created] using resource
        simpa [handle,created] using (tracks.slot i).handle used
      · cases returned : out.ok
        · simp [created,returned,observed]
        · have value := fresh _ returned created pos
          simp [handle,created,returned,value,issued,Handles.word,observed,bare]


variable {p : Checked} {q target : CheckedProc} {t : Thread} {w : Progress.World Thread}
  {f : Reference.Machine.Frame}

theorem enter_call (accepted : Progress.certify (network p q contracts) = .ok ())
    (history : Progress.History (network p q contracts) w) (picked : w.actors.lookup who = some (.run t))
    (tracks : Tracks env t f stack) (present : p.procedure f.proc.decl.name = .ok f.proc)
    (local_ : f.proc.decl.nativeLeaf.isSome = false)
    (site : f.proc.code[f.pc]? = some (.step (.call name ts args windows) y n))
    (prepared : Reference.prepareCall f.slots args windows = .ok (some (actual,parents)))
    (called : p.procedure name = .ok target) :
    let next := t.call target args (CallSlots.gather t.active.slots args) y n windows
    Progress.Step (network p q contracts) w (Progress.update w who (.run next)) ∧
      Tracks env next (Reference.Machine.frame target actual)
        (⟨{f with slots := Reference.moveArgs f.slots args},args,parents,y,n⟩::stack) := by
  have hit := classified accepted history picked
  rw [observed_at tracks.current present local_ site] at hit
  obtain ⟨_,found,taken⟩ := Result.bind_ok hit
  cases Except.ok.inj ((Thread.resolved found).symm.trans called)
  refine ⟨.localStep picked (Except.ok.inj taken).symm ?_,tracks.call prepared⟩
  split <;> simp

private theorem provider_head (found : p.procedure t.active.name = .ok target)
    (native : target.decl.nativeLeaf.isSome) :
    observe p t contracts = provider p target.decl t contracts := by
  cases h : provider p target.decl t contracts <;> simp [observe,found,native,h,bind,Except.bind,pure,Except.pure]

theorem callback_step (accepted : Progress.certify (network p q contracts) = .ok ())
    (history : Progress.History (network p q contracts) w) (pick : w.actors.lookup who = some (.run t))
    (found : p.procedure t.active.name = .ok target) (native : target.decl.nativeLeaf.isSome)
    (cb : target.decl.callback = some (name,types)) (entry : t.active.pc = 0) :
    ∃ callee, p.procedure name = .ok callee ∧
      Progress.Step (network p q contracts) w (Progress.update w who (.run (t.callback callee))) ∧
      Progress.Step (network p q contracts) w (Progress.update w who (.run (t.move 1))) := by
  have taken := classified accepted history pick
  rw [provider_head found native] at taken
  cases c : contracts target.decl with
  | none => simp [provider,c] at taken
  | some contract =>
    simp only [provider,c,entry,cb] at taken
    split at taken
    · simp only [bind,Except.bind,pure,Except.pure] at taken
      split at taken
      · contradiction
      · rename_i callee ok
        have head := (Except.ok.inj taken).symm
        exact ⟨callee,Thread.resolved ok,.localStep pick head List.mem_cons_self,
          .localStep pick head (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    · contradiction

/-- The provider may choose arbitrary additional arguments. The callback
    can replace its first argument, observed by the next invocation. -/
theorem Tracks.callback {stack : List Reference.Machine.Continuation} (h : Tracks env t f stack)
    (arity : others.size + 1 = cb.decl.args.length) :
    Tracks env (t.callback cb) (Reference.Machine.frame cb (#[f.slots[0]!] ++ others))
      (⟨{f with slots := Reference.moveArgs f.slots [0]},[0],[],0,0⟩::stack) := by
  have inputs : Matches env (Array.replicate cb.decl.args.length Name.opaque)
      (#[f.slots[0]!] ++ others) := by
    refine ⟨by simp [←arity,Nat.add_comm],?_⟩
    intro j
    by_cases ok : j < cb.decl.args.length
    · rw [getElem!_pos _ _ (by simpa using ok),Array.getElem_replicate]
      exact Known.opaque _ _
    · rw [getElem!_neg _ _ (by simpa using ok)]
      exact Known.opaque _ _
  have first := inputs.set 0 (h.current.slots.slot 0)
  have same : (#[f.slots[0]!] ++ others).set! 0 f.slots[0]! = #[f.slots[0]!] ++ others := by
    simp [Array.set!_eq_setIfInBounds]
  rw [same] at first
  refine ⟨Tracks.enter first cb,?_⟩
  simp only [Thread.callback,Thread.call,List.map_nil,List.reverse_nil]
  exact Saved.push (parents := []) ⟨h.current.name,h.current.pc,h.current.slots.clear [0]⟩ h.stack


/-- A host honors the declared blocking and enabling behavior. This is
    about its own interaction. A callback runs as a separate Core cursor. -/
def Honors (d : Proc) (c : Provider) (who : Progress.Actor) (before after : Progress.Resources)
    (t : Thread) (ok : Bool) : Prop :=
  if c.wait == .immediate then before = after
  else ∃ e ys, interaction d c t = some e ∧ e.resource ≠ .unknown ∧ e.mode ≠ .unknown ∧ Progress.event before who e = .ok ys ∧ (ok,after) ∈ ys

theorem provider_observed (found : p.procedure t.active.name = .ok target) (native : target.decl.nativeLeaf.isSome)
    (contract : contracts target.decl = some c)
    (ready : t.active.pc = 1 ∨ (t.active.pc = 0 ∧ target.decl.callback = none)) :
    observe p t contracts = issue target.decl c t contracts := by
  rw [provider_head found native]
  rcases ready with one | ⟨zero,cb⟩
  · simp [provider,contract,one]
  · simp [provider,contract,zero,cb]

theorem recognizes {cert : Certificate p name contracts} (before : Progress.History (network p cert.proc contracts) w)
    (pick : w.actors.lookup who = some (.run t))
    (found : p.procedure t.active.name = .ok target) (native : target.decl.nativeLeaf.isSome)
    (contract : contracts target.decl = some c)
    (ready : t.active.pc = 1 ∨ (t.active.pc = 0 ∧ target.decl.callback = none)) :
    contracts.outgoing target.decl c t := by
  have action := classified cert.closed before pick
  rw [provider_observed found native contract ready,issue] at action
  by_cases pass : contracts.outgoing target.decl c t
  · exact pass
  simp [pass,bind,Except.bind] at action

theorem recognizes_entry {cert : Certificate p name contracts} (before : Progress.History (network p cert.proc contracts) w)
    (pick : w.actors.lookup who = some (.run t))
    (found : p.procedure t.active.name = .ok target) (native : target.decl.nativeLeaf.isSome)
    (contract : contracts target.decl = some c) (zero : t.active.pc = 0) : contracts.outgoing target.decl c t := by
  by_cases sending : c.wait = .send
  · cases cb : target.decl.callback with
    | none => exact recognizes before pick found native contract (.inr ⟨zero,cb⟩)
    | some data =>
      have good := classified cert.closed before pick
      rw [provider_head found native] at good
      simp [provider,zero,cb,contract,sending,bind,Except.bind] at good
  · simp [Contracts.outgoing,sending]

theorem provider_step (picked : w.actors.lookup who = some (.run t))
    (found : p.procedure t.active.name = .ok target) (native : target.decl.nativeLeaf.isSome)
    (contract : contracts target.decl = some c)
    (ready : t.active.pc = 1 ∨ (t.active.pc = 0 ∧ target.decl.callback = none))
    (agrees : Honors target.decl c who w.resources after t ok)
    (port : contracts.outgoing target.decl c t := by rfl) :
    Progress.Step (network p q contracts) w (Progress.update {w with resources := after}
      who (.run (response target.decl c t ok contracts))) := by
  have action := provider_observed found native contract ready
  by_cases immediate : c.wait == .immediate
  · simp only [Honors,immediate,↓reduceIte] at agrees
    subst after
    have head : (network p q contracts).head t =
        .silent [response target.decl c t true contracts,response target.decl c t false contracts] := by
      simp [network,action,issue,port,bind,Except.bind,immediate,pure,Except.pure]
    exact .localStep picked head (by cases ok <;> simp)
  · simp only [Honors,immediate,↓reduceIte] at agrees
    obtain ⟨e,ys,signal,known,mode,replies,taken⟩ := agrees
    have head : (network p q contracts).head t =
        .act e (response target.decl c t true contracts) (response target.decl c t false contracts) := by
      simp [network,action,issue,port,bind,Except.bind,immediate,signal,known,mode,bind,Except.bind,pure,Except.pure]
    have ran := Progress.Step.act picked head replies taken
    cases ok <;> exact ran

theorem provider_exit (picked : w.actors.lookup who = some (.run t))
    (found : p.procedure t.active.name = .ok target) (native : target.decl.nativeLeaf.isSome)
    (contract : contracts target.decl = some c) (pc : t.active.pc = if ok then 2 else 3)
    (h : Tracks env t f stack) (mem) :
    Represented (network p q contracts) w who t env (match stack with
      | [] => .stop (.returned ok f.slots) mem
      | k::ks => .next {k.caller with pc := if ok then k.yes else k.no
                                      slots := Reference.restoreArgs k.caller.slots k.args
                                        (Reference.restoreParents k.parents f.slots)} ks mem) := by
  apply represented picked
  have same : (network p q contracts).head t = t.returned ok := by
    cases ok <;> simp [network,provider_head found native,provider,pc,contract,pure,Except.pure]
  rw [same]
  exact h.returned ok mem

end Vive.Core.Effects.Control
