import Colang.Channel
import Colang.SystemBank

/-! An owning, one-place channel. A mobile bank is a single System row.
    Moving the owner changes only its location. Retiring it uses the same
    ledger operation as ordinary System scope cleanup. -/
namespace Colang.Mobile

open Channel (Side Rights)
open System (Word Row)

inductive Place where
  | held (s : Side)
  | queued
  | retired
  deriving Repr, DecidableEq

structure Store where
  ends : Rights
  place : Place
  row : Row
  deriving Repr, DecidableEq

/-- An endpoint can observe the exact backing row only while it owns the buffer. -/
def Store.view (g : Store) (s : Side) : Bool × Option Row :=
  (g.ends.has s, if g.place = .held s then some g.row else none)

def Store.send (g : Store) : Store := {g with place := .queued}
def Store.recv (g : Store) : Store := {g with place := .held .rx}
def Store.replace (g : Store) (r : Row) : Store := {g with row := r}

def Store.close (g : Store) (s : Side) : Store :=
  if g.place = .held s ∨ (s = .rx ∧ g.place = .queued) then
    {ends := g.ends.drop s, place := .retired, row := g.row.kill}
  else {g with ends := g.ends.drop s}

structure Valid (bank n : Nat) (g : Store) : Prop where
  accounted : System.Accounted g.row
  bankId : g.row.bank = bank
  nextId : g.row.next = 1
  storage : match g.place with
    | .retired => g.row.val = .vacant
    | _ => ∃ cells, g.row.val = .owner 0 cells ∧ cells.size = n
  attached : match g.place with
    | .held s => g.ends.has s = true
    | .queued => g.ends.rx = true
    | .retired => True

def initial (bank : Nat) (cells : Array Word) : Store :=
  ⟨.both, .held .tx, ⟨bank, 1, .owner 0 cells, [], []⟩⟩

/-- An already allocated first-generation System bank can enter the channel.
    Its identity, cells, saved registers and release history cross intact. -/
def fromRow (row : Row) : Store := ⟨.both, .held .tx, row⟩

theorem fromRow_valid (r : Row) (accounted : System.Accounted r) (next : r.next = 1)
    (owner : r.val = .owner 0 cells) : Valid r.bank cells.size (fromRow r) :=
  ⟨accounted, rfl, next, ⟨cells, owner, rfl⟩, rfl⟩

theorem initial_valid (bank : Nat) (cells : Array Word) :
    Valid bank cells.size (initial bank cells) :=
  ⟨List.Perm.refl _, rfl, rfl, ⟨cells, rfl, rfl⟩, rfl⟩

theorem send_valid (h : Valid bank n g) (held : g.place = .held .tx)
    (openRx : g.ends.rx = true) : Valid bank n g.send :=
  ⟨h.accounted, h.bankId, h.nextId, by simpa [held] using h.storage, openRx⟩

theorem recv_valid (h : Valid bank n g) (queued : g.place = .queued) :
    Valid bank n g.recv :=
  ⟨h.accounted, h.bankId, h.nextId, by simpa [queued] using h.storage,
    by simpa [queued] using h.attached⟩

theorem close_valid (h : Valid bank n g) (s : Side) : Valid bank n (g.close s) := by
  unfold Store.close
  split
  next =>
    exact ⟨System.kill_accounted h.accounted, h.bankId, h.nextId, rfl, trivial⟩
  next keep =>
    refine ⟨h.accounted, h.bankId, h.nextId, h.storage, ?_⟩
    change match g.place with
      | .held j => (g.ends.drop s).has j = true
      | .queued => (g.ends.drop s).rx = true
      | .retired => True
    cases hp : g.place with
    | retired => trivial
    | held j =>
      have ne : s ≠ j := by rintro rfl; exact keep (.inl hp)
      simpa [Channel.Rights.has_drop, ne, hp] using h.attached
    | queued =>
      have ne : s ≠ .rx := fun e => keep (.inr ⟨e, hp⟩)
      change (g.ends.drop s).has .rx = true
      simpa [Channel.Rights.has_drop, ne, hp] using h.attached

theorem read_total (h : Valid bank n g) (held : g.place = .held s) (hi : i < n) :
    ∃ w, g.row.read? i = some w := by
  obtain ⟨cells, val, size⟩ := (show ∃ cells, g.row.val = .owner 0 cells ∧ cells.size = n
    from by simpa [held] using h.storage)
  have bound : i < cells.size := size ▸ hi
  exact ⟨cells[i], by simp [System.Row.read?, val, bound]⟩

theorem write_total (h : Valid bank n g) (held : g.place = .held s)
    (hi : i < n) (v : Word) :
    ∃ r, g.row.write? i v = some r ∧ Valid bank n (g.replace r) := by
  obtain ⟨cells, val, size⟩ := (show ∃ cells, g.row.val = .owner 0 cells ∧ cells.size = n
    from by simpa [held] using h.storage)
  have bound : i < cells.size := size ▸ hi
  let cells' := cells.setIfInBounds i v
  let r : Row := {g.row with val := .owner 0 cells'}
  have write : g.row.write? i v = some r := by simp [System.Row.write?, val, bound, r, cells']
  refine ⟨r, write, System.write_accounted h.accounted write, h.bankId, h.nextId, ?_, h.attached⟩
  have sz : cells'.size = n := by simpa [cells'] using size
  simpa [Store.replace, held] using (show ∃ c, r.val = .owner 0 c ∧ c.size = n from ⟨_, rfl, sz⟩)

/-- A received row observes the sender's last write at its index and the
    sender's original data at every other index, including out-of-bounds reads. -/
theorem read_after_handoff (g : Store) {r : Row} (write : g.row.write? i v = some r) (j : Nat) :
    (g.replace r).send.recv.row.read? j = if i = j then some v else g.row.read? j := by
  cases storage : g.row.val <;> simp [System.Row.write?, storage] at write
  obtain ⟨bound, rfl⟩ := write
  change ({g.row with val := .owner _ _} : Row).read? j = _
  simp [System.Row.read?, storage, Array.getElem?_setIfInBounds, bound]

theorem retired_exactly_once (h : Valid bank n g) (retired : g.place = .retired) :
    g.row.receipts = [0] := by
  have vacant : g.row.val = .vacant := by simpa [retired] using h.storage
  have perm : g.row.receipts.Perm [0] := by
    simpa [System.Accounted, vacant, System.Val.liveEpochs, h.nextId, List.range_succ] using h.accounted
  simpa using perm

end Colang.Mobile
