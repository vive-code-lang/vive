import Colang.MobileFrame

/-! A one-place owning channel in the common recursive language. The fork
    splits endpoint territories. The owner may cross that split through the
    shared queue. Loads and stores operate on the existing System bank; the
    source checker supplies their ownership and bounds evidence. -/
namespace Colang.Mobile

open Channel (Rights Side)
open System (Word)
open Language (Effect)

inductive Op where
  | send
  | recv
  | close (side : Side)
  | read (side : Side) (index : Nat)
  | write (side : Side) (index : Nat) (delta : Word)
  deriving Repr, DecidableEq

private def yes (t : Ctx) : Option (Option Ctx × Option Ctx) := some (some t, none)

def rules (n : Nat) : Language.Rules Ctx Op Rights where
  prim
    | .send, t => if t.ends.tx && t.owns.tx then some (some t.send, some t) else none
    | .recv, t => if t.ends.rx && !t.owns.rx then some (some t.recv, some t) else none
    | .close s, t => if t.ends.has s then yes (t.close s) else none
    | .read s i, t | .write s i _, t => if t.owns.has s && decide (i < n) then yes t else none
  split k t := some (t.left k, t.right k)
  join _ l r := some (l.union r)
  fits a b := decide (a = b)

/-- Failure is a pre-commit I/O error or peer closure. A failed send keeps the
    live handle. A failed receive doesn't take one. A pending, open receive
    stutters until either the sender moves the buffer or somebody closes. The
    raw memory operations dereference the bank without an owner test. -/
def raw (op : Op) (x : Word) (g : Store) (ioOK : Bool) : Option (Effect Word Store) :=
  match op with
  | .send =>
    if !g.ends.tx || g.place != .held .tx then none
    else if ioOK && g.ends.rx then some (.next true x g.send) else some (.next false x g)
  | .recv =>
    if !g.ends.rx then none else if !ioOK then some (.next false x g) else
    match g.place with
    | .queued => some (.next true x g.recv)
    | .held .tx => some .wait
    | _ => some (.next false x g)
  | .close s => if g.ends.has s then some (.next true x (g.close s)) else none
  | .read _ i => (g.row.read? i).map (.next true · g)
  | .write _ i delta => (g.row.write? i (x + delta)).map fun r => .next true x (g.replace r)

def runtime : Language.Runtime Word Op Rights Bool Store where
  prim := raw
  split _ x := some (x, x)
  join _ _ y := some y

def model (bank n : Nat) : Language.Model Rights Ctx Word Rights Store where
  rep d t _ g := Fits d t g
  world := Valid bank n
  family k d l r := l = d.left k ∧ r = d.right k
  acts := Acts
  tolerates := Tolerates

private def Safe (bank n : Nat) (d : Rights) (g : Store) (outs : Option Ctx × Option Ctx)
    (action : Option (Effect Word Store)) : Prop :=
  action = some .wait ∨ ∃ b y h u, action = some (.next b y h) ∧
    Language.pick outs b = some u ∧ Fits d u h ∧ Valid bank n h ∧ Acts d g h

private theorem unchanged (fit : Fits d t g) (good : Valid bank n g) (x : Word) :
    Safe bank n d g (arm, some t) (some (.next false x g)) :=
  .inr ⟨false, x, g, t, rfl, rfl, fit, good, fun _ _ => rfl⟩

private theorem prim_safe (ok : (rules n).prim op t = some outs) (fit : Fits d t g)
    (good : Valid bank n g) (e : Bool) (x : Word) : Safe bank n d g outs (raw op x g e) := by
  cases op with
  | send =>
    obtain ⟨⟨endTx, own⟩, rfl⟩ : (t.ends.tx = true ∧ t.owns.tx = true) ∧
      (some t.send, some t) = outs := by simpa [rules] using ok
    have opened : g.ends.tx = true := (end_available (s := .tx) fit endTx).2
    have held := (own_available (s := .tx) fit own).2
    cases peer : g.ends.rx <;> cases e <;> simp [raw, held, opened, peer]
    all_goals first | exact unchanged fit good x | skip
    obtain ⟨post, change⟩ := send_frame fit own
    exact .inr ⟨true, x, g.send, _, rfl, rfl, post, send_valid good held peer, change⟩
  | recv =>
    obtain ⟨⟨endRx, _⟩, rfl⟩ : (t.ends.rx = true ∧ t.owns.rx = false) ∧
      (some t.recv, some t) = outs := by simpa [rules] using ok
    have opened : g.ends.rx = true := (end_available (s := .rx) fit endRx).2
    cases e with
    | false => simpa [raw, opened] using unchanged (arm := some t.recv) fit good x
    | true =>
      cases p : g.place with
      | queued =>
        obtain ⟨post, change⟩ := recv_frame fit endRx p
        exact .inr ⟨true, x, g.recv, _, by simp [raw, p, opened], rfl, post, recv_valid good p, change⟩
      | retired => simpa [raw, p, opened] using unchanged (arm := some t.recv) fit good x
      | held who =>
        cases who with
        | tx => exact .inl (by simp [raw, p, opened])
        | rx => simpa [raw, p, opened] using unchanged (arm := some t.recv) fit good x
  | close s =>
    obtain ⟨endpoint, rfl⟩ : t.ends.has s = true ∧ (some (t.close s), none) = outs := by
      simpa [rules, yes] using ok
    obtain ⟨rep, step⟩ := close_frame fit endpoint
    exact .inr ⟨true, x, g.close s, _, by simp [raw, (end_available fit endpoint).2],
      rfl, rep, close_valid good s, step⟩
  | read s i =>
    obtain ⟨⟨owned, hi⟩, rfl⟩ : (t.owns.has s = true ∧ i < n) ∧ (some t, none) = outs := by
      simpa [rules, yes] using ok
    obtain ⟨v, actual⟩ := read_total good (own_available fit owned).2 hi
    exact .inr ⟨true, v, g, t, by simp [raw, actual], rfl, fit, good, fun _ _ => rfl⟩
  | write s i delta =>
    obtain ⟨⟨owned, hi⟩, rfl⟩ : (t.owns.has s = true ∧ i < n) ∧ (some t, none) = outs := by
      simpa [rules, yes] using ok
    obtain ⟨r, actual, valid⟩ := write_total good (own_available fit owned).2 hi (x + delta)
    obtain ⟨rep, step⟩ := write_frame fit owned r
    exact .inr ⟨true, x, g.replace r, t, by simp [raw, actual], rfl, rep, valid, step⟩

private theorem left_parts {d k : Rights} {s : Side} (inside : (d.left k).has s = true) :
    d.has s = true ∧ k.has s = true := by simpa using inside

private theorem right_parts {d k : Rights} {s : Side} (inside : (d.right k).has s = true) :
    d.has s = true ∧ k.has s = false := by simpa using inside

theorem laws (bank n : Nat) : Language.Laws (rules n) runtime (model bank n) where
  widen := by
    intro d s t x g le fit
    obtain rfl : s = t := by simpa [rules] using le
    exact fit
  refl := fun _ _ _ _ => rfl
  stable := fun change fit => stable change fit
  descend := by
    intro k d l r g h family change
    obtain ⟨rfl, rfl⟩ := family
    exact ⟨fun s inside => change s (left_parts inside).1,
      fun s inside => change s (right_parts inside).1⟩
  left := by
    intro k d l r g h family change
    obtain ⟨rfl, rfl⟩ := family
    exact ⟨fun s outside => change s (by simp [outside]),
      fun s inside => change s (by simp [(right_parts inside).2])⟩
  right := by
    intro k d l r g h family change
    obtain ⟨rfl, rfl⟩ := family
    exact ⟨fun s outside => change s (by simp [outside]),
      fun s inside => change s (by simp [(left_parts inside).2])⟩
  primitive := fun ok fit valid => prim_safe ok fit valid _ _
  partition := by
    intro k d t l r x g cuts fit _
    obtain ⟨rfl, rfl⟩ : t.left k = l ∧ t.right k = r := by simpa [rules] using cuts
    exact ⟨x, x, _, _, rfl, ⟨rfl, rfl⟩, split_left fit _, split_right fit _⟩
  recombine := by
    intro k d a b l r t x y g join partition left right _
    obtain ⟨rfl, rfl⟩ := partition
    obtain rfl : l.union r = t := by simpa [rules] using join
    exact ⟨y, rfl, merge_fits left right⟩

/-- An arbitrarily long execution of an entire subtree outside the owner's
    territory preserves the holder and its complete bank. This includes
    recursive calls, nested forks, I/O errors, and waits in that subtree. -/
theorem sibling_steps_preserve_bank (checked : Language.check (rules n) p = true)
    (typed : Language.Typed (rules n) (model bank n) p d g outs s) (valid : Valid bank n g)
    (outside : d.has side = false) (held : g.place = .held side)
    (ran : Language.run runtime (Language.erase p) s g turns = some (t,h)) :
    h.place = .held side ∧ h.row = g.row := by
  induction turns generalizing s g with
  | nil =>
    cases ran
    exact ⟨held, rfl⟩
  | cons e rest ih =>
    cases step : Language.step runtime (Language.erase p) e s g with
    | none => simp [Language.run, step] at ran
    | some pair =>
      obtain ⟨s', g'⟩ := pair
      have act := Language.step_acts (laws bank n) checked typed valid step
      obtain ⟨nextHeld, sameRow⟩ := held_frame act outside held
      obtain ⟨t', h', one, certified, valid'⟩ := Language.prefixes (laws bank n) checked typed valid [e]
      obtain ⟨rfl, rfl⟩ : s' = t' ∧ g' = h' := by simpa [Language.run, step] using one
      obtain ⟨preserved, finalRow⟩ := ih certified valid' nextHeld (by simpa [Language.run, step] using ran)
      exact ⟨preserved, finalRow.trans sameRow⟩

/-- A successful transfer carries only the bank's identity and changes only its
    location. The complete row, including its array and ledger, is unchanged. -/
theorem send_moves_bank {x y : Word} {g h : Store} {e : Bool}
    (ran : raw .send x g e = some (.next true y h)) :
    g.place = .held .tx ∧ h = g.send ∧ h.row = g.row := by
  simp only [raw] at ran
  split at ran
  · cases ran
  next live =>
    split at ran
    · cases ran
      simp at live
      exact ⟨live.2, rfl, rfl⟩
    · cases ran

theorem recv_moves_bank {x y : Word} {g h : Store} {e : Bool}
    (ran : raw .recv x g e = some (.next true y h)) :
    g.place = .queued ∧ h = g.recv ∧ h.row = g.row := by
  cases openRx : g.ends.rx <;> cases e <;> simp [raw, openRx] at ran
  cases pos : g.place with
  | queued => obtain ⟨_, rfl⟩ := (show x = y ∧ g.recv = h from by simpa [pos] using ran); exact ⟨rfl, rfl, rfl⟩
  | retired => simp [pos] at ran
  | held s => cases s <;> simp [pos] at ran

/-- Even bypassing the type-state on the failure branch cannot lose a buffer:
    every failed raw send leaves the original backing and holder unchanged. -/
theorem failed_send_keeps_owner {x y : Word} {g h : Store} {e : Bool}
    (ran : raw .send x g e = some (.next false y h)) : g.place = .held .tx ∧ h = g := by
  simp only [raw] at ran
  split at ran
  · cases ran
  next live =>
    split at ran
    · cases ran
    · cases ran
      simp at live
      exact ⟨live.2, rfl⟩

theorem closed_store (fit : Fits .both {} g) (valid : Valid bank n g) :
    g.ends = {} ∧ g.place = .retired ∧ g.row.receipts = [0] := by
  have t := congrArg (fun t => t.ends.tx) fit
  have r := congrArg (fun t => t.ends.rx) fit
  have tx : g.ends.tx = false := by simpa [projected, Channel.Rights.left, Channel.Rights.both] using t.symm
  have rx : g.ends.rx = false := by simpa [projected, Channel.Rights.left, Channel.Rights.both] using r.symm
  have closed : g.ends = {} := by cases h : g.ends; simp_all
  have retired : g.place = .retired := by
    cases pos : g.place with
    | retired => rfl
    | queued => have impossible := valid.attached; simp [pos, rx] at impossible
    | held s => cases s <;> have impossible := valid.attached <;>
        simp [pos, Channel.Rights.has, rx, tx] at impossible
  exact ⟨closed, retired, retired_exactly_once valid retired⟩

/-- Start with an existing live System row. Every scheduler prefix retains
    the typed machine and exact allocation ledger. At either declared empty
    exit both workers have closed their endpoints and there is one receipt. -/
theorem checked_from_row (p : Language.Program Ctx Op Rights) (r : System.Row)
    (cells : Array Word) (x : Word) (live : r.val = .owner 0 cells)
    (accounted : System.Accounted r) (next : r.next = 1)
    (checked : Language.check (rules cells.size) p = true) (found : p[f]? = some proc)
    (entry : proc.entry = ⟨.both, .sender⟩) (exits : proc.exits = ({}, {}))
    (turns : List (Language.Turn Bool)) :
    ∃ m g, Language.run runtime (Language.erase p) (.active f 0 x) (fromRow r) turns =
        some (m, g) ∧ Language.Typed (rules cells.size) (model r.bank cells.size) p .both g proc.exits m ∧
      Valid r.bank cells.size g ∧ ∀ b y, m.result? = some (b,y) →
        g.ends = {} ∧ g.place = .retired ∧ g.row.receipts = [0] := by
  have fit : Fits .both proc.entry (fromRow r) := by rw [entry]; rfl
  obtain ⟨m, g, ran, typed, valid, result⟩ := Language.checked_run (laws r.bank cells.size)
    checked found (x := x) fit (fromRow_valid r accounted next live) turns
  refine ⟨m, g, ran, typed, valid, ?_⟩
  intro b y done
  have empty : Fits .both {} g := by simpa [exits, Language.pick, model] using result b y done
  exact closed_store empty valid

theorem checked_mobile (p : Language.Program Ctx Op Rights) (bank : Nat)
    (cells : Array Word) (x : Word) (checked : Language.check (rules cells.size) p = true)
    (found : p[f]? = some proc) (entry : proc.entry = ⟨.both, .sender⟩)
    (exits : proc.exits = ({}, {})) (turns : List (Language.Turn Bool)) :
    ∃ m g, Language.run runtime (Language.erase p) (.active f 0 x) (initial bank cells) turns =
        some (m, g) ∧ Language.Typed (rules cells.size) (model bank cells.size) p .both g proc.exits m ∧
      Valid bank cells.size g ∧ ∀ b y, m.result? = some (b,y) →
        g.ends = {} ∧ g.place = .retired ∧ g.row.receipts = [0] :=
  checked_from_row p (initial bank cells).row cells x rfl (initial_valid bank cells).accounted
    rfl checked found entry exits turns

end Colang.Mobile
