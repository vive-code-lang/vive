import Colang.ChannelsCore

/-! Every queue key that once resolved survives an arbitrary finite execution.
    Its sent and received histories extend in order until the queue closes.
    Once archived, the entire completed queue remains unchanged. -/

namespace Colang.Language

variable {rt : Runtime X Op Cut E G} {R : G → G → Prop}

private theorem dispatch_shared
    (same : ∀ g, R g g)
    (prim : ∀ {op x g e b y h}, rt.prim op x g e = some (.next b y h) → R g h)
    (ran : dispatch rt turn f pc x g i = some (t, h)) : R g h := by
  cases i with
  | prim op yes no =>
    obtain ⟨effect, called, out⟩ := Option.bind_eq_some.mp ran
    cases effect with
    | wait => cases out; exact same _
    | next b y h => cases out; exact prim called
  | jump | branch | ret | tail => cases ran; exact same _
  | call | fork =>
    obtain ⟨⟨_, _⟩, _, out⟩ := Option.bind_eq_some.mp ran
    cases out
    exact same _

theorem step_shared
    (same : ∀ g, R g g)
    (prim : ∀ {op x g e b y h}, rt.prim op x g e = some (.next b y h) → R g h)
    (ran : step rt p turn s g = some (t, h)) : R g h := by
  induction s generalizing turn t h with
  | active =>
    obtain ⟨_, _, dispatched⟩ := Option.bind_eq_some.mp ran
    exact dispatch_shared same prim dispatched
  | returned => cases ran; exact same _
  | calling f yes no k frame child ih =>
    rw [step] at ran
    split at ran
    · obtain ⟨_, _, out⟩ := Option.bind_eq_some.mp ran
      cases out
      exact same _
    · obtain ⟨⟨_, _⟩, one, out⟩ := Option.bind_eq_some.mp ran
      cases out
      exact ih one
  | joining f yes no k l r ihl ihr =>
    rw [step] at ran
    split at ran
    · obtain ⟨_, _, out⟩ := Option.bind_eq_some.mp ran
      cases out
      exact same _
    · split at ran <;> obtain ⟨⟨_, _⟩, one, out⟩ := Option.bind_eq_some.mp ran <;> cases out
      · exact ihr one
      · exact ihl one

theorem run_shared
    (same : ∀ g, R g g)
    (trans : ∀ {g h j}, R g h → R h j → R g j)
    (prim : ∀ {op x g e b y h}, rt.prim op x g e = some (.next b y h) → R g h)
    (ran : run rt p s g turns = some (t, h)) : R g h := by
  induction turns generalizing s g with
  | nil => cases ran; exact same _
  | cons turn turns ih =>
    obtain ⟨⟨_, _⟩, one, rest⟩ := Option.bind_eq_some.mp ran
    exact trans (step_shared same prim one) (ih rest)

end Colang.Language

namespace Colang.Channels

open Channel (Queue Side)

def PacketHistory (q r : Queue) : Prop :=
  q.sent <+: r.sent ∧ q.received <+: r.received ∧ q.discarded <:+ r.discarded

theorem packet_refl (q : Queue) : PacketHistory q q := by simp [PacketHistory]

theorem packet_trans {q r t : Queue} (qr : PacketHistory q r) (rt : PacketHistory r t) :
    PacketHistory q t :=
  ⟨qr.1.trans rt.1, qr.2.1.trans rt.2.1, qr.2.2.trans rt.2.2⟩

theorem packet_close (q : Queue) (side : Channel.Side) : PacketHistory q (q.close side) := by
  cases side <;> simp [PacketHistory, Queue.close]

theorem packet_raw {cap op x q e b y r}
    (ran : Channel.raw cap op x q e = some (.next b y r)) : PacketHistory q r := by
  cases op with
  | send blocking _ | recv blocking _ =>
    cases blocking <;> simp only [Channel.raw] at ran <;> repeat' split at ran
    all_goals cases ran <;> simp [PacketHistory, Queue.push, Queue.pop]
  | close side =>
    simp only [Channel.raw] at ran
    split at ran <;> cases ran
    exact packet_close q side
  | «matches» _ | wasClosed => cases ran; exact packet_refl q

/-- Either the original slot still serves this key, or the complete, closed queue
    is archived under this key. Send and receive observations survive both cases. -/
structure History (p q : Pool) : Prop where
  archive : p.retired <+: q.retired
  current : ∀ {key i prior}, p.resolve key = some i → p.queues[i]? = some prior →
    (q.resolve key = some i ∧ ∃ live, q.queues[i]? = some live ∧ PacketHistory prior live) ∨
    ∃ done, (key, done) ∈ q.retired ∧ done.ends = {} ∧ done.pending = [] ∧ PacketHistory prior done

protected theorem History.refl (p : Pool) : History p p :=
  ⟨List.prefix_rfl, fun {_ _ prior} found present => .inl ⟨found, prior, present, packet_refl _⟩⟩

protected theorem History.trans (left : History p q) (right : History q r) : History p r := by
  refine ⟨left.archive.trans right.archive, ?_⟩
  intro key i old hit before
  rcases left.current hit before with ⟨still, mid, entry, prior⟩ | ⟨done, mem, closed, empty, prior⟩
  · rcases right.current still entry with ⟨there, now, last, later⟩ | ⟨done, mem, closed, empty, later⟩
    · exact .inl ⟨there, now, last, packet_trans prior later⟩
    · exact .inr ⟨done, mem, closed, empty, packet_trans prior later⟩
  · exact .inr ⟨done, right.archive.subset mem, closed, empty, prior⟩

def Issued (p : Pool) (k : Key) : Prop :=
  (∃ i, p.resolve k = some i) ∨ ∃ q, (k,q) ∈ p.retired

theorem History.issued (h : History p q) (issued : Issued p k) : Issued q k := by
  rcases issued with ⟨i, found⟩ | ⟨old, mem⟩
  · rcases h.current found (Array.getElem?_eq_getElem (resolve_some_iff.mp found).2) with
      ⟨live, _⟩ | ⟨done, archived, _⟩
    · exact .inl ⟨i, live⟩
    · exact .inr ⟨done, archived⟩
  · exact .inr ⟨old, h.archive.subset mem⟩

private theorem grow_history (p : Pool) (n : Nat) : History p (p.grow n) := by
  constructor
  · unfold Pool.grow; split <;> exact List.prefix_rfl
  · intro key i old hit before
    exact .inl ⟨grow_resolves _ _ hit, old,
      (grow_preserves_queue _ _ (resolve_some_iff.mp hit).2).trans before, packet_refl old⟩

private theorem renew_history (p : Pool) (n : Nat) : History p (p.renew n) := by
  by_cases both : p.ends = .both
  · refine ⟨by simp [Pool.renew, both], ?_⟩
    intro key i old hit before
    obtain ⟨rfl, hi⟩ := resolve_some_iff.mp hit
    obtain rfl : p.queues[i] = old := Option.some.inj ((Array.getElem?_eq_getElem hi).symm.trans before)
    exact .inr ⟨_, renew_archives p both n hi, rfl, rfl,
      packet_trans (packet_close _ .tx) (packet_close _ .rx)⟩
  · simpa [Pool.renew, both] using History.refl p

theorem close_history (p : Pool) (s : Side) : History p (p.close s) := by
  refine ⟨List.prefix_rfl, ?_⟩
  intro key i old hit before
  exact .inl ⟨(close_resolves ..).trans hit, old.close s,
    by simp [Pool.close, Array.getElem?_map, before], packet_close old s⟩

private theorem install_history (p : Pool) (slot : Nat) (prior : p.queues[slot]? = some before)
    (logs : PacketHistory before after) : History p (p.install slot after) := by
  refine ⟨List.prefix_rfl, ?_⟩
  intro key i old hit atSlot
  have hi := (resolve_some_iff.mp hit).2
  refine .inl ⟨(install_resolves ..).trans hit, ?_⟩
  by_cases same : slot = i
  · subst slot
    obtain rfl : before = old := Option.some.inj (prior.symm.trans atSlot)
    exact ⟨_, by simp [Pool.install, Array.getElem?_setIfInBounds, hi], logs⟩
  · exact ⟨_, by simp [Pool.install, Array.getElem?_setIfInBounds, same, atSlot], packet_refl old⟩

private theorem selected_queue (hit : selected x p = some (i,q)) : p.queues[i]? = some q := by
  obtain ⟨key, _, rest⟩ := Option.bind_eq_some.mp hit
  obtain ⟨slot, _, rest⟩ := Option.bind_eq_some.mp rest
  obtain ⟨entry, got, eq⟩ := Option.bind_eq_some.mp rest
  cases eq
  exact got

private theorem atQueue_history (ran : atQueue cap op x p e = some (.next b y q)) : History p q := by
  cases pick : selected x p with
  | none => simp [atQueue, pick] at ran; obtain ⟨_, _, rfl⟩ := ran; exact History.refl p
  | some slot =>
    obtain ⟨i, before⟩ := slot
    have atSlot := selected_queue pick
    cases ch : Channel.raw cap op x.channel before e.ioOK with
    | none => simp [atQueue, pick, ch] at ran
    | some eff =>
      cases eff with
      | wait => simp [atQueue, pick, ch] at ran
      | next arm chan after =>
        simp [atQueue, pick, ch] at ran
        obtain ⟨_, _, rfl⟩ := ran
        exact install_history p i atSlot (packet_raw ch)

/-- The raw interpreter preserves queue history, even on instructions the type
    checker would reject, whenever the instruction returns a successor. -/
theorem raw_history (ran : raw cap op x p e = some (.next b y q)) : History p q := by
  cases op with
  | grow => cases ran; exact grow_history p _
  | renew => cases ran; exact renew_history p _
  | select | use | inputWord | missing => cases ran; exact History.refl p
  | send | recv => exact atQueue_history ran
  | close s =>
    simp only [raw] at ran; split at ran <;> cases ran
    exact close_history p s

theorem step_history (ran : Language.step (runtime cap) image turn s p = some (t,q)) : History p q :=
  Language.step_shared History.refl (fun ran => raw_history ran) ran

/-- Any successful schedule preserves every original key and the corresponding
    history. The quantified initial state can itself be a prefix of a larger run. -/
theorem run_history (ran : Language.run (runtime cap) image s p turns = some (t,q)) : History p q :=
  Language.run_shared History.refl History.trans (fun ran => raw_history ran) ran

/-- A key identifies one queue, current or archived. Resolving a key grants no
    endpoint rights. -/
def AtKey (p : Pool) (key : Key) (q : Queue) : Prop :=
  (∃ i, p.resolve key = some i ∧ p.queues[i]? = some q) ∨ (key,q) ∈ p.retired

private theorem value_eq_of_mem {rows : List (α × β)} {key : α} {x y : β}
    (distinct : (rows.map Prod.fst).Nodup) (hx : (key, x) ∈ rows) (hy : (key, y) ∈ rows) : x = y := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hy
  have bound := (List.getElem?_eq_some_iff.mp hi).choose
  obtain rfl : i = j := List.getElem?_inj (by simpa using bound) distinct (by simp [hi, hj])
  exact congrArg Prod.snd (Option.some.inj (hi.symm.trans hj))

private theorem Valid.unique_at (valid : Valid k cap p) (x : AtKey p key first) (y : AtKey p key second) :
    first = second := by
  rcases x with ⟨i, now, h⟩ | past <;> rcases y with ⟨j, now', h'⟩ | past'
  · obtain rfl : i = j := Option.some.inj (now.symm.trans now')
    exact Option.some.inj (h.symm.trans h')
  · rw [retired_unresolved valid past'] at now
    contradiction
  · rw [retired_unresolved valid past] at now'
    contradiction
  · exact value_eq_of_mem valid.distinct past past'

private theorem Issued.atKey (history : Issued p key) : ∃ q, AtKey p key q := by
  rcases history with ⟨i, hit⟩ | ⟨done, mem⟩
  · exact ⟨_, .inl ⟨i, hit, Array.getElem?_eq_getElem (resolve_some_iff.mp hit).2⟩⟩
  · exact ⟨done, .inr mem⟩

/-- Every previously issued key identifies exactly one completed packet history
    when a valid pool closes. This includes keys issued before any renewal. -/
theorem History.terminal (history : History fromPool toPool) (valid : Valid k cap toPool)
    (closed : toPool.ends = {}) (issued : Issued fromPool key) :
    ∃ q, AtKey toPool key q ∧ (∀ r, AtKey toPool key r → r = q) ∧
      q.ends = {} ∧ q.pending = [] ∧ q.sent = q.received ++ q.discarded := by
  obtain ⟨q, found⟩ := (history.issued issued).atKey
  have good : Channel.Valid k cap q ∧ q.ends = {} := by
    rcases found with ⟨i, _, slot⟩ | mem
    · obtain ⟨v, aligned⟩ := valid.current q (Array.mem_iff_getElem?.mpr ⟨i, slot⟩)
      exact ⟨v, aligned.trans closed⟩
    · exact valid.archive _ mem
  have empty := good.1.drained (by rw [good.2])
  exact ⟨q, found, fun _ other => valid.unique_at other found, good.2, empty,
    by simpa [empty] using good.1.ordered⟩

end Colang.Channels
