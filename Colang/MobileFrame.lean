import Colang.MobileBank

namespace Colang.Mobile

open Channel (Rights Side)

structure Ctx where
  ends : Rights := {}
  owns : Rights := {}
  deriving Repr, DecidableEq

namespace Ctx

def left (t : Ctx) (mask : Rights) : Ctx := ⟨t.ends.left mask, t.owns.left mask⟩
def right (t : Ctx) (mask : Rights) : Ctx := ⟨t.ends.right mask, t.owns.right mask⟩
def union (l r : Ctx) : Ctx := ⟨l.ends.union r.ends, l.owns.union r.owns⟩
def send (t : Ctx) : Ctx := {t with owns := t.owns.drop .tx}
def recv (t : Ctx) : Ctx := {t with owns := {t.owns with rx := true}}
def close (t : Ctx) (s : Side) : Ctx := ⟨t.ends.drop s, t.owns.drop s⟩

end Ctx

private def custody : Place → Rights
  | .held .tx => .sender
  | .held .rx => .receiver
  | .queued | .retired => {}

@[simp] private theorem has_custody (p : Place) (s : Side) :
    (custody p).has s = decide (p = .held s) := by
  cases p <;> (try rename_i j; cases j) <;> cases s <;> rfl

/-- Each territory sees exactly the open endpoints and mobile owners in it.
    A task holds a word register locally; its register value has no bearing
    on ownership. The territory never moves, while the buffer's custody does. -/
def projected (g : Store) (d : Rights) : Ctx := ⟨g.ends.left d, (custody g.place).left d⟩

def Fits (d : Rights) (t : Ctx) (g : Store) : Prop := t = projected g d

def Acts (d : Rights) (g h : Store) : Prop :=
  ∀ s, d.has s = false → g.view s = h.view s

def Tolerates (d : Rights) (g h : Store) : Prop :=
  ∀ s, d.has s = true → g.view s = h.view s

private theorem pairEq (f : α → β → γ) {a b : α} {c d : β} (h : a=b) (k : c=d) : f a c = f b d := by cases h; cases k; rfl

private theorem rights_ext {a b : Rights} (h : ∀ s, a.has s = b.has s) : a = b := by
  obtain ⟨tx, rx⟩ := a
  obtain ⟨tx', rx'⟩ := b
  exact pairEq Rights.mk (h .tx) (h .rx)

theorem own_available (fit : Fits d t g) (own : t.owns.has s = true) :
    d.has s = true ∧ g.place = .held s := by
  rw [fit] at own
  simp [projected] at own
  exact ⟨own.2, own.1⟩

theorem end_available (fit : Fits d t g) (own : t.ends.has s = true) :
    d.has s = true ∧ g.ends.has s = true := by
  rw [fit] at own
  simp [projected] at own
  exact ⟨own.2, own.1⟩

theorem stable (respect : Tolerates d g h) (fit : Fits d t g) : Fits d t h := by
  rw [Fits, fit]
  apply pairEq Ctx.mk <;> apply rights_ext <;> intro s
  · cases inside : d.has s with
    | false => simp [inside]
    | true => simpa [inside] using congrArg Prod.fst (respect s inside)
  · cases inside : d.has s with
    | false => simp [inside]
    | true =>
      have v := congrArg (fun p => p.2.isSome) (respect s inside)
      simpa [Store.view, inside, apply_ite Option.isSome] using v

theorem split_left (fit : Fits d t g) (mask : Rights) :
    Fits (d.left mask) (t.left mask) g := by
  rw [Fits, fit]
  apply pairEq Ctx.mk <;> apply rights_ext <;> intro s <;> simp [projected, Bool.and_assoc]

theorem split_right (fit : Fits d t g) (mask : Rights) :
    Fits (d.right mask) (t.right mask) g := by
  rw [Fits, fit]
  apply pairEq Ctx.mk <;> apply rights_ext <;> intro s <;> simp [projected, Bool.and_assoc]

theorem merge_fits (lfit : Fits (d.left mask) l g) (rfit : Fits (d.right mask) r g) :
    Fits d (l.union r) g := by
  rw [Fits, lfit, rfit]
  apply pairEq Ctx.mk <;> apply rights_ext <;> intro s <;>
    cases h : mask.has s <;> simp [projected, h]

theorem send_frame (fit : Fits d t g) (own : t.owns.tx = true) :
    Fits d t.send g.send ∧ Acts d g g.send := by
  obtain ⟨inside, place⟩ := own_available (s := .tx) fit own
  change d.tx = true at inside
  constructor
  · rw [Fits, fit]
    simp [Ctx.send, projected, Store.send, place, custody, Rights.sender, Rights.drop,
      Rights.left]
  · intro side outside
    cases side with
    | tx => simp_all [Rights.has]
    | rx => simp [Store.view, Store.send, place]

theorem recv_frame (fit : Fits d t g) (own : t.ends.rx = true) (queued : g.place = .queued) :
    Fits d t.recv g.recv ∧ Acts d g g.recv := by
  obtain ⟨inside, _⟩ := end_available (s := .rx) fit own
  change d.rx = true at inside
  constructor
  · rw [Fits, fit]
    simp [Ctx.recv, projected, Store.recv, queued, custody, Rights.receiver, Rights.left, inside]
  · intro side outside
    cases side with
    | tx => simp [Store.view, Store.recv, queued]
    | rx => simp_all [Rights.has]

theorem write_frame (fit : Fits d t g) (own : t.owns.has s = true) (r : System.Row) :
    Fits d t (g.replace r) ∧ Acts d g (g.replace r) := by
  obtain ⟨inside, place⟩ := own_available fit own
  refine ⟨fit, ?_⟩
  intro side outside
  have other : s ≠ side := by intro eq; subst side; simp_all
  simp [Store.view, Store.replace, place, other]

@[simp] private theorem close_ends (g : Store) (s : Side) :
    (g.close s).ends = g.ends.drop s := by
  cases p : g.place <;> (try rename_i j; cases j) <;> cases s <;> simp [Store.close, p]

private theorem close_custody (g : Store) (s : Side) :
    custody (g.close s).place = (custody g.place).drop s := by
  cases p : g.place <;> (try rename_i j; cases j) <;> cases s <;> simp [Store.close, p, custody, Rights.drop,
    Rights.receiver, Rights.sender]

private theorem close_other {g : Store} (ne : s ≠ j) : g.view j = (g.close s).view j := by
  cases s <;> cases j <;> cases p : g.place <;> (try rename_i side; cases side) <;>
    simp_all [Store.view, Store.close, Rights.drop, Rights.has]

theorem close_frame (fit : Fits d t g) (own : t.ends.has s = true) :
    Fits d (t.close s) (g.close s) ∧ Acts d g (g.close s) := by
  obtain ⟨inside, _⟩ := end_available fit own
  constructor
  · rw [Fits, fit]
    change Ctx.mk _ _ = Ctx.mk _ _
    simp only [close_ends, close_custody]
    apply pairEq Ctx.mk <;> apply rights_ext <;> intro j <;>
      by_cases eq : s = j <;> simp [projected, eq]
  · intro j outside
    apply close_other
    intro eq
    subst j
    simp_all

theorem start_fits (bank : Nat) (cells : Array System.Word) :
    Fits .both ⟨.both, .sender⟩ (initial bank cells) := rfl

/-- Two well-typed sibling contexts cannot both authorize a load or store,
    including when either worker names a different endpoint. -/
theorem fork_exclusive {d mask : Rights} (left : Fits (d.left mask) l g) (right : Fits (d.right mask) r g)
    (lo : l.owns.has s = true) (ro : r.owns.has j = true) : False := by
  obtain ⟨a, here⟩ := own_available left lo
  obtain ⟨b, there⟩ := own_available right ro
  obtain rfl : s = j := Place.held.inj (here.symm.trans there)
  simp at a b
  simp_all

/-- A step performed outside a holder's territory leaves the complete bank
    record unchanged, including all words and its allocation identity. -/
theorem held_frame (acts : Acts d g h) (outside : d.has s = false) (held : g.place = .held s) :
    h.place = .held s ∧ h.row = g.row := by
  have v := congrArg Prod.snd (acts s outside)
  by_cases still : h.place = .held s
  · exact ⟨still, by simpa [Store.view, held, still] using v.symm⟩
  · simp [Store.view, held, still] at v

end Colang.Mobile
