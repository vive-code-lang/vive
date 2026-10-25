import Colang.Channel

/-! A pool owns any finite number of homogeneous bounded FIFOs. Growth preserves the
    current generation. Renewal retires every FIFO under its original key before
    recycling slot numbers. The retired queues record observable packet histories. -/
namespace Colang.Channels

open Channel (Queue Rights Side)
open Protocol (Kind)

structure Key where
  origin : Nat
  epoch : Nat
  slot : Nat
  deriving Repr, DecidableEq

structure Pool where
  origin : Nat
  epoch : Nat
  ends : Rights
  queues : Array Queue
  retired : List (Key × Queue) := []
  deriving Repr, DecidableEq

def Pool.blank (origin : Nat) : Pool := ⟨origin, 0, .both, #[], []⟩

def Pool.key (p : Pool) (i : Nat) : Key := ⟨p.origin, p.epoch, i⟩

def Pool.resolve (p : Pool) (k : Key) : Option Nat :=
  if k.origin = p.origin ∧ k.epoch = p.epoch ∧ k.slot < p.queues.size then some k.slot else none

def Pool.grow (p : Pool) (count : Nat) : Pool :=
  if p.ends = .both then {p with queues := p.queues ++ Array.replicate count {}} else p

def Pool.retiring (p : Pool) : List (Key × Queue) :=
  p.queues.toList.mapIdx fun i q => (p.key i, (q.close .tx).close .rx)

def Pool.renew (p : Pool) (count : Nat) : Pool :=
  if p.ends = .both then
    {p with epoch := p.epoch + 1, queues := Array.replicate count {}, retired := p.retired ++ p.retiring}
  else p

def Pool.close (p : Pool) (s : Side) : Pool :=
  {p with ends := p.ends.drop s, queues := p.queues.map (·.close s)}

def Pool.install (p : Pool) (i : Nat) (q : Queue) : Pool :=
  {p with queues := p.queues.setIfInBounds i q}

structure Valid (kind : Kind) (capacity : Nat) (p : Pool) : Prop where
  current : ∀ q ∈ p.queues, Channel.Valid kind capacity q ∧ q.ends = p.ends
  archive : ∀ e ∈ p.retired, Channel.Valid kind capacity e.2 ∧ e.2.ends = {}
  past : ∀ e ∈ p.retired, e.1.origin = p.origin ∧ e.1.epoch < p.epoch
  distinct : (p.retired.map Prod.fst).Nodup

theorem resolve_some_iff {p : Pool} {k : Key} {i : Nat} :
    p.resolve k = some i ↔ k = p.key i ∧ i < p.queues.size := by
  cases k
  simp [Pool.resolve, Pool.key]
  omega

theorem resolve_wrong_origin {p : Pool} (k : Key) (h : k.origin ≠ p.origin) :
    p.resolve k = none := by simp [Pool.resolve, h]

theorem resolve_wrong_epoch {p : Pool} (k : Key) (h : k.epoch ≠ p.epoch) :
    p.resolve k = none := by simp [Pool.resolve, h]

theorem resolve_out_of_range {p : Pool} (k : Key) (h : p.queues.size ≤ k.slot) :
    p.resolve k = none := by simp [Pool.resolve, Nat.not_lt.mpr h]

@[simp] theorem grow_ends (p : Pool) (n : Nat) : (p.grow n).ends = p.ends := by
  unfold Pool.grow; split <;> rfl

@[simp] theorem renew_ends (p : Pool) (n : Nat) : (p.renew n).ends = p.ends := by
  unfold Pool.renew; split <;> rfl

theorem grow_resolves (p : Pool) (n : Nat) (found : p.resolve k = some i) :
    (p.grow n).resolve k = some i := by
  obtain ⟨rfl, hi⟩ := resolve_some_iff.mp found
  apply resolve_some_iff.mpr
  unfold Pool.grow; split
  · exact ⟨rfl, by simp; omega⟩
  · exact ⟨rfl, hi⟩

theorem grow_preserves_queue (p : Pool) (n : Nat) (hi : i < p.queues.size) :
    (p.grow n).queues[i]? = p.queues[i]? := by
  unfold Pool.grow; split
  · exact Array.getElem?_append_left hi
  · rfl

theorem grow_new (p : Pool) (both : p.ends = .both) (hi : j < n) :
    (p.grow n).resolve (p.key (p.queues.size + j)) = some (p.queues.size + j) ∧
      (p.grow n).queues[p.queues.size + j]? = some {} := by
  constructor
  · apply resolve_some_iff.mpr
    exact ⟨by simp [Pool.grow, both, Pool.key], by simp [Pool.grow, both, hi]⟩
  · simp [Pool.grow, both, Array.getElem?_append_right (Nat.le_add_right _ _),
      Array.getElem?_replicate, Nat.add_sub_cancel_left, hi]

theorem renew_revokes (p : Pool) (both : p.ends = .both) (n : Nat)
    (issued : k.epoch = p.epoch) : (p.renew n).resolve k = none := by
  apply resolve_wrong_epoch
  simp [Pool.renew, both, issued]

theorem renew_fresh (p : Pool) (both : p.ends = .both) (hi : i < n) :
    (p.renew n).resolve ((p.renew n).key i) = some i ∧ (p.renew n).queues[i]? = some {} := by
  constructor
  · exact resolve_some_iff.mpr ⟨rfl, by simpa [Pool.renew, both] using hi⟩
  · simp [Pool.renew, both, Array.getElem?_replicate, hi]

theorem retiring_mem {p : Pool} {entry : Key × Queue} :
    entry ∈ p.retiring ↔ ∃ (i : Nat) (_ : i < p.queues.size),
      (p.key i, (p.queues[i].close .tx).close .rx) = entry := by
  simp [Pool.retiring]

/-- Every retiring FIFO contributes its own observed sequence under its original
    key, including the suffix discarded by receiver close. -/
theorem renew_archives (p : Pool) (both : p.ends = .both) (n : Nat) (hi : i < p.queues.size) :
    (p.key i, (p.queues[i].close .tx).close .rx) ∈ (p.renew n).retired := by
  simp only [Pool.renew, both, ↓reduceIte, List.mem_append]
  exact .inr (retiring_mem.mpr ⟨i, hi, rfl⟩)

/-- In a valid archive the key determines the exact completed FIFO, even if its
    slot was reused across several previous generations. -/
theorem renew_archive_iff (h : Valid k cap p) (both : p.ends = .both) (n : Nat)
    (hi : i < p.queues.size) (q : Queue) : (p.key i, q) ∈ (p.renew n).retired ↔
      q = (p.queues[i].close .tx).close .rx := by
  constructor
  · simp only [Pool.renew, both, ↓reduceIte, List.mem_append]
    rintro (old | retired)
    · exact (Nat.lt_irrefl p.epoch (h.past _ old).2).elim
    · obtain ⟨j, hj, eq⟩ := retiring_mem.mp retired
      have slots : j = i := congrArg (fun e : Key × Queue => e.1.slot) eq
      subst j
      exact (congrArg Prod.snd eq).symm
  · rintro rfl
    exact renew_archives p both n hi

theorem install_resolves (p : Pool) (i : Nat) (q : Queue) (k : Key) :
    (p.install i q).resolve k = p.resolve k := by simp [Pool.resolve, Pool.install]

theorem close_resolves (p : Pool) (s : Side) (k : Key) :
    (p.close s).resolve k = p.resolve k := by simp [Pool.resolve, Pool.close]

theorem blank_valid (kind : Kind) (cap origin : Nat) : Valid kind cap (Pool.blank origin) := by
  constructor <;> simp [Pool.blank]

theorem grow_valid (h : Valid k cap p) (n : Nat) : Valid k cap (p.grow n) := by
  unfold Pool.grow; split
  next both =>
    refine ⟨?_, h.archive, h.past, h.distinct⟩
    intro q mem
    rcases Array.mem_append.mp mem with old | fresh
    · exact h.current q old
    · obtain ⟨_, rfl⟩ := Array.mem_replicate.mp fresh
      exact ⟨Channel.initial_valid k cap, both.symm⟩
  next => exact h

theorem install_valid (h : Valid k cap p) (i : Nat) (valid : Channel.Valid k cap q)
    (ends : q.ends = p.ends) : Valid k cap (p.install i q) := by
  refine ⟨?_, h.archive, h.past, h.distinct⟩
  intro item mem
  rcases Array.mem_or_eq_of_mem_setIfInBounds mem with old | rfl
  · exact h.current item old
  · exact ⟨valid, ends⟩

theorem close_valid (h : Valid k cap p) (s : Side) : Valid k cap (p.close s) := by
  refine ⟨?_, h.archive, h.past, h.distinct⟩
  intro item mem
  change item ∈ p.queues.map (·.close s) at mem
  obtain ⟨q, old, rfl⟩ := Array.mem_map.mp mem
  obtain ⟨valid, ends⟩ := h.current q old
  exact ⟨Channel.close_valid valid s, by simp [Pool.close, ends]⟩

private theorem retiring_distinct (p : Pool) : (p.retiring.map Prod.fst).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j _ _ hij eq
  exact (Nat.ne_of_lt hij) (congrArg Key.slot (by simpa [Pool.retiring] using eq : p.key i = p.key j))

theorem renew_valid (h : Valid k cap p) (n : Nat) : Valid k cap (p.renew n) := by
  unfold Pool.renew; split
  next both =>
    constructor
    · intro q mem
      obtain ⟨_, rfl⟩ := Array.mem_replicate.mp mem
      exact ⟨Channel.initial_valid k cap, both.symm⟩
    · intro e mem
      rcases List.mem_append.mp mem with old | new
      · exact h.archive e old
      · obtain ⟨i, hi, rfl⟩ := retiring_mem.mp new
        obtain ⟨valid, _⟩ := h.current _ (Array.getElem_mem hi)
        exact ⟨Channel.close_valid (Channel.close_valid valid .tx) .rx, rfl⟩
    · intro e mem
      rcases List.mem_append.mp mem with old | new
      · obtain ⟨origin, earlier⟩ := h.past e old
        exact ⟨origin, Nat.lt_trans earlier (Nat.lt_succ_self _)⟩
      · obtain ⟨i, _, rfl⟩ := retiring_mem.mp new
        exact ⟨rfl, Nat.lt_succ_self _⟩
    · change ((p.retired ++ p.retiring).map Prod.fst).Nodup
      rw [List.map_append]
      apply List.pairwise_append.mpr
      refine ⟨h.distinct, retiring_distinct p, ?_⟩
      intro a old b new eq
      obtain ⟨e, mem, rfl⟩ := List.mem_map.mp old
      obtain ⟨f, mem', rfl⟩ := List.mem_map.mp new
      obtain ⟨i, _, rfl⟩ := retiring_mem.mp mem'
      exact (Nat.ne_of_lt (h.past e mem).2) (congrArg Key.epoch eq)
  next => exact h

/-- Growing after a retirement can never make an archived key valid again. -/
theorem retired_unresolved (h : Valid k cap p) (mem : (key, q) ∈ p.retired) :
    p.resolve key = none := resolve_wrong_epoch key (Nat.ne_of_lt (h.past _ mem).2)

private def recycle (first second : UInt64) : Pool :=
  let p := (Pool.blank 17).grow 2
  let p := p.install 0 (({} : Queue).push (.word first))
  let p := p.install 1 (({} : Queue).push (.word second))
  let p := p.renew 1
  let p := p.install 0 (({} : Queue).push (.word 42))
  p.renew 2

example (first second : UInt64) :
    (recycle first second).retired.map (fun e => (e.1, e.2.discarded)) =
      [(⟨17, 0, 0⟩, [.word first]), (⟨17, 0, 1⟩, [.word second]), (⟨17, 1, 0⟩, [.word 42])] := rfl

end Colang.Channels
