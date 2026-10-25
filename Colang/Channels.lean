import Colang.ChannelsPartition
import Colang.ChannelsHistory

namespace Colang.Channels

open Channel (Rights Side Queue)
open Language (Effect pick)

private def Safe (capacity origin : Nat) (d : Domain) (p : Pool) (outs : Arms)
    (eff : Option (Effect Local Pool)) : Prop :=
  eff = some .wait ∨ ∃ b y q u, eff = some (.next b y q) ∧ pick outs b = some u ∧
    Fits d u y q ∧ (model capacity origin).world q ∧ Acts d p q

private theorem onEnds (h : Channel.Fits .word d t x a) (eq : b.ends = a.ends) :
    Channel.Fits .word d t x b :=
  ⟨h.shape, h.subset, fun s member => eq ▸ h.link s member, h.payload⟩

private theorem sameEnds (h : Fits d t x p) (a : y.channel = x.channel) (eq : q.ends = p.ends) :
    Fits d t y q := by
  obtain ⟨mode, fit⟩ := h
  exact ⟨mode, a ▸ onEnds fit eq⟩

private theorem unchanged (eq : q.ends = p.ends) : Acts d p q :=
  fun side _ => (congrArg (·.has side) eq).symm

private theorem finished (h : Fits d t x p) (y : Local) (ch : y.channel = x.channel)
    (eq : q.ends = p.ends) (world : (model capacity origin).world q)
    (out : pick arms b = some t) :
    Safe capacity origin d p arms (some (.next b y q)) :=
  Or.inr ⟨_,_,_,_, rfl, out, sameEnds h ch eq, world, unchanged eq⟩

private theorem selected_member {x : Local} {p : Pool} (atSlot : selected x p = some (i,q)) :
    q ∈ p.queues := by
  cases key : x.key with
  | none => simp [selected, key] at atSlot
  | some k =>
    cases resolved : p.resolve k with
    | none => simp [selected, key, resolved] at atSlot
    | some j =>
      cases found : p.queues[j]? with
      | none => simp [selected, key, resolved, found] at atSlot
      | some r =>
        obtain ⟨rfl,rfl⟩ := (show j=i ∧ r=q from by simpa [selected, key, resolved, found] using atSlot)
        exact Array.mem_of_getElem? found

private theorem data_safe (fit : Fits d t x p) (world : (model cap origin).world p)
    (e : Event) (op : Channel.Op)
    (typed : (Channel.rules .word).prim op t.rights = some (some t.rights,some t.rights))
    (noClose : ∀ {q b y h}, Channel.raw cap op x.channel q e.ioOK = some (.next b y h) →
      h.ends = q.ends) :
    Safe cap origin d p (some t,some t) (atQueue cap op x p e) := by
  cases atSlot : selected x p with
  | none =>
    simpa [atQueue, atSlot] using finished fit {x with absent := true} rfl rfl world
      (show pick (some t,some t) false = some t from rfl)
  | some pair =>
    obtain ⟨i,q⟩ := pair
    obtain ⟨valid, ends⟩ := world.1.current q (selected_member atSlot)
    have ch := onEnds fit.2 (b := q) ends
    rcases (Channel.laws .word cap).primitive (e := e.ioOK) typed ch valid with
      wait | ⟨b,z,h,u,raw,arm,rep,wf,_⟩
    · change Channel.raw cap op x.channel q e.ioOK = some .wait at wait
      exact .inl (by simp [atQueue, atSlot, wait])
    · have ueq : t.rights = u := by cases b <;> simpa [pick] using arm
      subst u
      have unchangedEnds := (noClose raw).trans ends
      have apply := raw
      change Channel.raw cap op x.channel q e.ioOK = _ at apply
      exact .inr ⟨b, {x with channel := z, absent := false}, p.install i h, t,
        by simp [atQueue, atSlot, apply], by cases b <;> rfl,
        ⟨fit.1, onEnds rep unchangedEnds.symm⟩,
        ⟨install_valid world.1 i wf unchangedEnds, world.2⟩, unchanged rfl⟩

private theorem close_safe {r : Rights} (side : Side) (own : r.has side = true)
    (fit : Fits d (.owned r) x p) (world : (model cap origin).world p) (e : Event) :
    Safe cap origin d p (some (.owned (r.drop side)), none) (raw cap (.close side) x p e) := by
  have localOpen : x.channel.owned.has side = true := fit.2.shape ▸ own
  have globalOpen : p.ends.has side = true := (fit.2.link side (fit.2.subset side own)).trans own
  let y : Local := {x with channel := {x.channel with owned := x.channel.owned.drop side, status := .ok}}
  refine .inr ⟨true, y, p.close side, .owned (r.drop side), by simp [raw, localOpen, globalOpen,y], rfl, ?_,
    ⟨close_valid world.1 side, world.2⟩, ?_⟩
  · refine ⟨fit.1, ?_, ?_, ?_, fit.2.payload⟩
    · exact congrArg (fun v : Rights => v.drop side) fit.2.shape
    · intro s h
      by_cases eq : side = s
      · simp [Ty.rights, eq] at h
      · exact fit.2.subset s (by simpa [Ty.rights, eq] using h)
    · intro s h
      change (p.ends.drop side).has s = (r.drop side).has s
      simp [show p.ends.has s = r.has s from fit.2.link s h]
  · intro s outside
    have comp : d.borrowed = false := fit.1
    have off : d.rights.has s = false := by simpa [closeRights, comp] using outside
    have ne : side ≠ s := by
      intro eq
      exact Bool.noConfusion (off.symm.trans (eq ▸ fit.2.subset side own))
    change p.ends.has s = (p.ends.drop side).has s
    simp [ne]

theorem primitive_safe (cap origin : Nat) : PrimitiveLaw cap origin := by
  intro op t outs d x p e typed fit world
  change checkOp op t = some outs at typed
  change Safe cap origin d p outs (raw cap op x p e)
  cases op with
  | grow =>
    simp [checkOp, yes] at typed
    obtain ⟨rfl,rfl⟩ := typed
    have same : (p.grow e.count).origin = origin := by
      unfold Pool.grow; split <;> exact world.2
    exact finished fit x rfl (grow_ends ..) ⟨grow_valid world.1 _,same⟩ rfl
  | renew =>
    simp [checkOp, yes] at typed
    obtain ⟨rfl,rfl⟩ := typed
    have same : (p.renew e.count).origin = origin := by
      unfold Pool.renew; split <;> exact world.2
    exact finished fit x rfl (renew_ends ..) ⟨renew_valid world.1 _,same⟩ rfl
  | select slot =>
    obtain rfl := (show (some t,none) = outs from Option.some.inj typed)
    exact finished fit _ rfl rfl world rfl
  | use key =>
    obtain rfl := (show (some t,none) = outs from Option.some.inj typed)
    exact finished fit _ rfl rfl world rfl
  | inputWord =>
    obtain rfl := (show (some t,none) = outs from Option.some.inj typed)
    exact finished fit _ rfl rfl world rfl
  | missing =>
    obtain rfl := (show (some t,some t) = outs from Option.some.inj typed)
    exact finished fit x rfl rfl world (by cases x.absent <;> rfl)
  | send block =>
    simp [checkOp, either] at typed
    obtain ⟨tx,rfl⟩ := typed
    apply data_safe fit world e (.send block (.word x.word))
    · simp [Channel.rules, tx, Protocol.Value.kind]; rfl
    · exact fun ran => Channel.send_ends (cap := cap) ran
  | recv block =>
    simp [checkOp, either] at typed
    obtain ⟨rx,rfl⟩ := typed
    apply data_safe fit world e (.recv block .word)
    · simp [Channel.rules, rx]; rfl
    · exact fun ran => Channel.recv_ends (cap := cap) ran
  | close side =>
    cases t with
    | borrowedTx => cases typed
    | owned r =>
      simp [checkOp, yes] at typed
      obtain ⟨own,rfl⟩ := typed
      exact close_safe side own fit world e

theorem laws (cap origin : Nat) : Language.Laws rules (runtime cap) (model cap origin) :=
  structural cap origin (primitive_safe cap origin)

/-- Every accepted source run preserves FIFO validity and separate key identities
    across every current and retired queue, for arbitrary counts and schedules.
    A closed signature drains each live queue. Retired keys cannot resolve. -/
theorem checked_pool (p : Language.Program Ty Op Cut) (cap origin : Nat)
    (checked : Language.check rules p = true) (found : p[f]? = some proc)
    (entry : proc.entry = .owned .both) (exits : proc.exits = (.owned {}, .owned {}))
    (schedule : List (Language.Turn Event)) :
    ∃ m g, Language.run (runtime cap) (Language.erase p) (.active f 0 start)
        (Pool.blank origin) schedule = some (m,g) ∧ Valid .word cap g ∧ g.origin = origin ∧
      (∀ e ∈ g.retired, g.resolve e.1 = none) ∧
      ∀ b x, m.result? = some (b,x) → g.ends = {} ∧
        ∀ q ∈ g.queues, q.ends = {} ∧ q.pending = [] ∧ q.sent = q.received ++ q.discarded := by
  let root : Domain := ⟨.both, false⟩
  have init : Fits root proc.entry start (Pool.blank origin) := by
    rw [entry]
    exact ⟨rfl,Channel.start_fits .word⟩
  obtain ⟨m,g,ran,_,world,ret⟩ := Language.checked_run (laws cap origin) checked found init
    (show (model cap origin).world (Pool.blank origin) from ⟨blank_valid ..,rfl⟩) schedule
  refine ⟨m,g,ran,world.1,world.2,fun e he => retired_unresolved world.1 he, ?_⟩
  intro b x done
  have fit : Fits root (.owned {}) x g := by simpa [exits,pick] using ret b x done
  have tx : g.ends.tx = false := fit.2.link .tx rfl
  have rx : g.ends.rx = false := fit.2.link .rx rfl
  have endsClosed : g.ends = {} := by cases h : g.ends; simp_all
  refine ⟨endsClosed, ?_⟩
  intro q mem
  obtain ⟨valid,align⟩ := world.1.current q mem
  have closed : q.ends = {} := align.trans endsClosed
  have drain := valid.drained (by rw [closed])
  exact ⟨closed,drain,by simpa [drain] using valid.ordered⟩

/-- The host can start independent pool instances without accepting arbitrary
    caller-supplied identities. Slots in this append-only origin registry are
    never reused. Generations handle recycling *within* an instance. -/
abbrev Registry := Array Pool

def Registry.named (roots : Registry) : Prop :=
  ∀ (i : Nat) (p : Pool), roots[i]? = some p → p.origin = i

def Registry.fresh (roots : Registry) : Registry := roots.push (Pool.blank roots.size)

def Registry.record (roots : Registry) (p : Pool) : Registry := roots.setIfInBounds p.origin p

theorem empty_registry : Registry.named #[] := by simp [Registry.named]

theorem fresh_named {roots : Registry} (h : roots.named) : roots.fresh.named := by
  intro i p got
  rw [Registry.fresh, Array.getElem?_push] at got
  split at got
  next eq => cases got; exact eq.symm
  next => exact h i p got

theorem record_named {roots : Registry} (h : roots.named) (p : Pool) : (roots.record p).named := by
  intro i q got
  simp only [Registry.record, Array.getElem?_setIfInBounds] at got
  split at got
  next same =>
    split at got <;> cases got
    exact same
  next => exact h i q got

theorem separate_origins {roots : Registry} {i j : Nat} {p q : Pool} (h : roots.named)
    (first : roots[i]? = some p) (second : roots[j]? = some q) (apart : i ≠ j) (slot : Nat) :
    q.resolve (p.key slot) = none :=
  resolve_wrong_origin _ (by simpa [Pool.key, h _ _ first, h _ _ second] using apart)

/-- Bulk cancellation stops the entire task tree. Only the host can unwind
    the collection this way; a borrower cannot invoke it on a live sibling. -/
private def Pool.closeOpen (p : Pool) (side : Side) : Pool :=
  if p.ends.has side then p.close side else p

def Pool.unwind (p : Pool) : Pool := (p.closeOpen .tx).closeOpen .rx

private theorem closeOpen_valid (valid : Valid k cap p) (side : Side) :
    Valid k cap (p.closeOpen side) := by
  unfold Pool.closeOpen
  split <;> first | exact close_valid valid _ | exact valid

theorem unwind_ends (p : Pool) : p.unwind.ends = {} := by
  obtain ⟨org,gen,⟨tx,rx⟩,qs,old⟩ := p
  cases tx <;> cases rx <;> rfl

theorem unwind_idempotent (p : Pool) : p.unwind.unwind = p.unwind := by
  change ((p.unwind.closeOpen .tx).closeOpen .rx) = p.unwind
  simp [Pool.closeOpen, unwind_ends, Rights.has]

private theorem closeOpen_history (p : Pool) (s : Side) : History p (p.closeOpen s) := by
  unfold Pool.closeOpen
  split <;> first | exact close_history p s | exact History.refl p

/-- Cancelling at any valid execution prefix closes every issued queue,
    preserves its packet history, and does nothing on a second cancellation. -/
theorem unwind_safe (valid : Valid k cap p) :
    Valid k cap p.unwind ∧ History p p.unwind ∧
      ∀ q ∈ p.unwind.queues, q.ends = {} ∧ q.pending = [] ∧ q.sent = q.received ++ q.discarded := by
  have good := closeOpen_valid (closeOpen_valid valid .tx) .rx
  refine ⟨good, (closeOpen_history p .tx).trans (closeOpen_history _ .rx), ?_⟩
  intro q member
  obtain ⟨ok, aligned⟩ := good.current q member
  have closed : q.ends = {} := aligned.trans (unwind_ends p)
  have drain := ok.drained (by rw [closed])
  exact ⟨closed, drain, by simpa [drain] using ok.ordered⟩

/-- A weak key retained by a client at an earlier prefix still identifies exactly
    one closed FIFO after the host unwinds a later prefix. -/
theorem cancel_from_prefix (suffix : Language.run (runtime cap) image s p turns = some (t,q))
    (valid : Valid .word cap q) (issued : Issued p key) :
    ∃ queue, AtKey q.unwind key queue ∧ (∀ r, AtKey q.unwind key r → r = queue) ∧
      queue.ends = {} ∧ queue.pending = [] ∧ queue.sent = queue.received ++ queue.discarded := by
  obtain ⟨good, closed, _⟩ := unwind_safe valid
  exact ((run_history suffix).trans closed).terminal good (unwind_ends q) issued

end Colang.Channels
