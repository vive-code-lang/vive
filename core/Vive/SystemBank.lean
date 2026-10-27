import Std

/-! A bank follows its payload through moves. Its allocation identities are
    pairs of a bank name and a local epoch. Only the local component is stored
    below. The ledger is ghost state used to observe leaks and repeated closes. -/

namespace Vive.System

abbrev Word := UInt64

inductive Val where
  | vacant
  | word (v : Word)
  | owner (epoch : Nat) (cells : Array Word)
  deriving DecidableEq, Repr

inductive Kind where | vacant | word | owner
  deriving DecidableEq, Repr

def Val.kind : Val → Kind
  | .vacant => .vacant
  | .word _ => .word
  | .owner .. => .owner

def Val.liveEpochs : Val → List Nat
  | .owner e _ => [e]
  | _ => []

structure Row where
  bank : Nat
  next : Nat
  val : Val
  receipts : List Nat
  saved : List Word := []
  deriving DecidableEq, Repr

def Row.empty (bank : Nat) : Row := ⟨bank, 0, .vacant, [], []⟩

def Accounted (r : Row) : Prop :=
  (r.val.liveEpochs ++ r.receipts).Perm (List.range r.next)

/-- Raw allocation overwrites the destination. A source check must rule out
    losing a previous owner. Allocation success is the only outcome here. -/
def Row.alloc? (r : Row) (n : Nat) : Option Row :=
  some { r with next := r.next + 1, val := .owner r.next (Array.replicate n 0) }

def Row.kill (r : Row) : Row :=
  { r with val := .vacant, receipts := r.val.liveEpochs ++ r.receipts, saved := [] }

def Row.close? (r : Row) : Option Row :=
  match r.val with
  | .owner .. => some {r.kill with saved := r.saved}
  | _ => none

/-- Save a scalar for a recursive call. The stack contains no owners. -/
def Row.save (r : Row) (value : Word) : Row := { r with saved := value :: r.saved }

def Row.restore? (r : Row) : Option (Word × Row) :=
  match r.saved with
  | [] => none
  | w :: tail => some (w, {r with saved := tail})

private theorem restore_inv {r out : Row} (h : r.restore? = some (w, out)) :
    ∃ tail, r.saved = w :: tail ∧ out = {r with saved := tail} := by
  cases hs : r.saved with
  | nil => simp [Row.restore?, hs] at h
  | cons x tail =>
    obtain ⟨rfl, rfl⟩ := (show x = w ∧ {r with saved := tail} = out from
      by simpa [Row.restore?, hs] using h)
    exact ⟨tail, rfl, rfl⟩

@[simp] theorem restore_save (r : Row) (w : Word) : (r.save w).restore? = some (w, r) := by
  cases r
  rfl

@[simp] theorem save_accounted (hr : Accounted r) (value : Word) : Accounted (r.save value) := hr
@[simp] theorem save_val (r : Row) (w : Word) : (r.save w).val = r.val := rfl
@[simp] theorem save_bank (r : Row) (w : Word) : (r.save w).bank = r.bank := rfl

theorem restore_accounted (hr : Accounted r) (h : r.restore? = some (w, out)) :
    Accounted out := by
  obtain ⟨_, _, rfl⟩ := restore_inv h
  exact hr

theorem restore_val {r out : Row} (h : r.restore? = some (w, out)) : out.val = r.val := by
  obtain ⟨_, _, rfl⟩ := restore_inv h
  rfl

theorem restore_bank {r out : Row} (h : r.restore? = some (w, out)) : out.bank = r.bank := by
  obtain ⟨_, _, rfl⟩ := restore_inv h
  rfl

def Row.read? (r : Row) (i : Nat) : Option Word :=
  match r.val with
  | .owner _ cells => cells[i]?
  | _ => none

def Row.write? (r : Row) (i : Nat) (w : Word) : Option Row :=
  match r.val with
  | .owner e cells =>
    if i < cells.size then some { r with val := .owner e (cells.setIfInBounds i w) }
    else none
  | _ => none

/-- Extend one owned region with zero words. Its bank, epoch and existing prefix are unchanged. -/
def Row.grow? (r : Row) (n : Nat) : Option Row :=
  match r.val with
  | .owner e cells => some {r with val := .owner e (cells ++ Array.replicate (n - cells.size) 0)}
  | _ => none

/-- Snapshot the source before writing, including when both slots denote the same owner. -/
def Row.copy? (dst src : Row) (d s n : Nat) : Option Row :=
  match dst.val, src.val with
  | .owner e a, .owner _ b =>
    if d + n ≤ a.size ∧ s + n ≤ b.size then
      some {dst with val := .owner e (a.extract 0 d ++ b.extract s (s+n) ++ a.extract (d+n) a.size)}
    else none
  | _, _ => none

theorem copy_owner {dst src out : Row} (h : dst.copy? src d s n = some out) :
    ∃ e a b, dst.val = .owner e a ∧ out = {dst with val := .owner e b} := by
  cases hd : dst.val <;> cases hs : src.val <;> simp [Row.copy?, hd, hs] at h
  obtain ⟨_, _, rfl⟩ := h
  exact ⟨_, _, _, rfl, rfl⟩

@[simp] theorem empty_accounted (bank : Nat) : Accounted (Row.empty bank) := by
  simp [Accounted, Row.empty, Val.liveEpochs]

theorem accounted_nodup (hr : Accounted r) : (r.val.liveEpochs ++ r.receipts).Nodup :=
  hr.nodup_iff.mpr List.nodup_range

theorem epoch_fresh (hr : Accounted r) : r.next ∉ r.val.liveEpochs ++ r.receipts := by
  intro hm
  exact (Nat.lt_irrefl r.next) (List.mem_range.mp (hr.mem_iff.mp hm))

theorem alloc_accounted (hr : Accounted r) (hv : r.val = .vacant)
    (h : r.alloc? n = some r') : Accounted r' := by
  obtain rfl := Option.some.inj h
  have hp : r.receipts.Perm (List.range r.next) := by
    simpa [Accounted, hv, Val.liveEpochs] using hr
  simpa [Accounted, Val.liveEpochs, List.range_succ] using
    (hp.cons r.next).trans (List.perm_append_singleton _ _).symm

@[simp] theorem kill_accounted (hr : Accounted r) : Accounted r.kill := by
  simpa [Accounted, Row.kill, Val.liveEpochs] using hr

theorem close_accounted (hr : Accounted r) (h : r.close? = some r') : Accounted r' := by
  cases hv : r.val <;> simp [Row.close?, hv] at h
  subst r'
  exact kill_accounted hr

theorem replaceCells_accounted (hr : Accounted r) (hv : r.val = .owner e old)
    (cells : Array Word) : Accounted {r with val := .owner e cells} := by
  simpa [Accounted, hv, Val.liveEpochs] using hr

theorem write_accounted (hr : Accounted r) (h : r.write? i w = some r') : Accounted r' := by
  cases hv : r.val <;> simp [Row.write?, hv] at h
  obtain ⟨_, rfl⟩ := h
  exact replaceCells_accounted hr hv _

theorem alloc_bank {r r' : Row} (h : r.alloc? n = some r') : r'.bank = r.bank := by
  obtain rfl := Option.some.inj h
  rfl

@[simp] theorem kill_bank (r : Row) : r.kill.bank = r.bank := rfl

theorem close_bank {r r' : Row} (h : r.close? = some r') : r'.bank = r.bank := by
  cases hv : r.val <;> simp [Row.close?, hv] at h
  subst r'
  rfl

theorem write_bank {r r' : Row} (h : r.write? i w = some r') : r'.bank = r.bank := by
  cases hv : r.val <;> simp [Row.write?, hv] at h
  obtain ⟨_, rfl⟩ := h
  rfl

/-- Every acquired epoch has exactly one receipt on exit. -/
theorem kill_receipts (hr : Accounted r) :
    r.kill.receipts.Perm (List.range r.next) ∧ r.kill.receipts.Nodup :=
  ⟨hr, accounted_nodup hr⟩

def Row.acquired (r : Row) : List (Nat × Nat) :=
  (List.range r.next).map (Prod.mk r.bank)

def Row.tracked (r : Row) : List (Nat × Nat) :=
  (r.val.liveEpochs ++ r.receipts).map (Prod.mk r.bank)

def Row.terminalIds (r : Row) : List (Nat × Nat) :=
  r.receipts.map (Prod.mk r.bank)

theorem global_accounted {rows : List Row} (good : ∀ r ∈ rows, Accounted r) :
    (rows.flatMap Row.tracked).Perm (rows.flatMap Row.acquired) := by
  induction rows with
  | nil => exact .nil
  | cons head tail ih =>
    exact ((good head (.head _)).map _).append (ih (fun r hr => good r (.tail _ hr)))

theorem acquired_nodup {rows : List Row} (names : (rows.map Row.bank).Nodup) :
    (rows.flatMap Row.acquired).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro r _
    exact (List.nodup_range (n := r.next)).map (Prod.mk r.bank)
      (fun _ _ h eq => h (congrArg Prod.snd eq))
  · apply (List.pairwise_map.mp names).imp
    intro a b h x hx y hy eq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact h (congrArg Prod.fst eq)

theorem global_nodup {rows : List Row} (good : ∀ r ∈ rows, Accounted r)
    (names : (rows.map Row.bank).Nodup) :
    (rows.flatMap Row.tracked).Nodup :=
  (global_accounted good).nodup_iff.mpr (acquired_nodup names)

/-- Each acquired identity has a single terminal receipt after whole-store cleanup.
    Each bank may reuse the same local epoch numbers as every other bank. -/
theorem cleanup_global {rows : List Row} (good : ∀ r ∈ rows, Accounted r)
    (names : (rows.map Row.bank).Nodup) :
    ((rows.map Row.kill).flatMap Row.terminalIds).Perm (rows.flatMap Row.acquired) ∧
    ((rows.map Row.kill).flatMap Row.terminalIds).Nodup := by
  have same : (rows.map Row.kill).flatMap Row.terminalIds = rows.flatMap Row.tracked := by
    rw [List.flatMap_map]
    rfl
  exact same ▸ ⟨global_accounted good, global_nodup good names⟩

/-- Two raw allocations into the same occupied slot lose the first epoch.
    Cleanup then restores only the second. -/
example : (((Row.empty 4).alloc? 3 >>= (·.alloc? 2)).map
    (fun r => (r.kill.receipts, r.kill.next))) = some ([1], 2) := by decide

end Vive.System
