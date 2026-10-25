import Colang.Language
import Colang.Publish

/-! One writer appends immutable payloads to a publication history. A reader
    polls a ticket and obtains a read permission only after an acquire load
    observes its release. The schedule supplies the modification index. -/
namespace Colang.AtomicLibrary

open Publish (Raw Reader Ticket)

inductive Ty where
  | root | writer | reader | granted | observed
  deriving DecidableEq, Repr

inductive Op where
  | publish (value : Nat)
  | poll
  | read
  deriving Repr

structure Local where
  cursor : Reader := {}
  value : Nat := 0
  deriving Repr

def rules : Language.Rules Ty Op Unit where
  prim op t := match op, t with
    | .publish _, .writer => some (some .writer, some .writer)
    | .poll, .reader => some (some .granted, some .reader)
    | .read, .granted => some (some .observed, none)
    | _, _ => none
  split _ t := if t = .root then some (.writer, .reader) else none
  join _ l r := if l = .writer ∧ r = .observed then some .observed else none
  fits s t := decide (s = t)

/-- An unavailable or incoherent reads-from choice stutters. Observing an
    older, coherent store updates the cursor and takes the negative edge.
    A payload access still executes the independent raw race check. -/
def runtime (ticket : Ticket bits) : Language.Runtime Local Op Unit Nat (Raw bits) where
  prim op x g rf := match op with
    | .publish v => match Publish.publish? g v with
      | none => some (.next false x g)
      | some (_, h) => some (.next true x h)
    | .poll => match Publish.poll g x.cursor ticket rf with
      | none => some .wait
      | some (r, loan) => some (.next loan.isSome {x with cursor := r} g)
    | .read => match g.plainRead x.cursor ticket.slot with
      | .error _ => none
      | .ok v => some (.next true {x with value := v} g)
  split _ _ := some ({}, {})
  join _ _ y := some y

private def Preserves (xs ys : Array α) : Prop := ∀ (i : Nat) x, xs[i]? = some x → ys[i]? = some x

structure Extends (g h : Raw bits) : Prop where
  payloads : Preserves g.payloads h.payloads
  flag : Preserves g.flag h.flag

protected theorem Extends.refl (g : Raw bits) : Extends g g := ⟨fun _ _ h => h, fun _ _ h => h⟩

private theorem push_preserves (a : Array α) (v : α) : Preserves a (a.push v) := by
  intro i x old
  have live : i < a.size := by
    apply Nat.lt_of_not_ge
    intro far
    rw [getElem?_neg _ _ (by omega)] at old
    contradiction
  simpa [Array.getElem?_push, Nat.ne_of_lt live] using old

private theorem publish_extends {g h : Raw bits} (pub : Publish.publish? g v = some (t,h)) :
    Extends g h := by
  unfold Publish.publish? at pub
  split at pub
  · cases pub
    exact ⟨push_preserves _ _, push_preserves _ _⟩
  · contradiction

def Granted (t : Ticket bits) (x : Local) (g : Raw bits) : Prop :=
  ∃ prev rf, Publish.poll g prev t rf = some (x.cursor, some t.loan)

def Fits (ticket : Ticket bits) : Ty → Local → Raw bits → Prop
  | .granted, x, g => Granted ticket x g
  | .observed, x, g => Granted ticket x g ∧ g.plainRead x.cursor ticket.slot = .ok x.value
  | _, _, _ => True

private theorem grant_stable (ext : Extends g h) (granted : Granted t x g) : Granted t x h := by
  obtain ⟨prev, rf, poll⟩ := granted
  refine ⟨prev, rf, ?_⟩
  by_cases legal : prev.flagFront ≤ rf
  · cases evt : g.flag[rf]? with
    | none => simp [Publish.poll, Raw.load, legal, evt] at poll
    | some msg => simpa [Publish.poll, Raw.load, legal, evt, ext.flag _ _ evt] using poll
  · simp [Publish.poll, Raw.load, legal] at poll

private theorem read_stable (ext : Extends g h) (read : g.plainRead r i = .ok v) :
    h.plainRead r i = .ok v := by
  cases cell : g.payloads[i]? with
  | none => simp [Raw.plainRead, cell] at read
  | some val => simpa [Raw.plainRead, cell, ext.payloads _ _ cell] using read

def model (ticket : Ticket bits) : Language.Model Unit Ty Local Unit (Raw bits) where
  rep _ := Fits ticket
  world := Publish.Valid
  family _ _ _ _ := True
  acts _ := Extends
  tolerates _ := Extends

private theorem prim_safe (ticket : Ticket bits) (op : Op) (ty : Ty) (x : Local) (g : Raw bits)
    (rf : Nat) (ok : rules.prim op ty = some outs) (fit : Fits ticket ty x g) (valid : Publish.Valid g) :
    (runtime ticket).prim op x g rf = some .wait ∨
      ∃ b y h u, (runtime ticket).prim op x g rf = some (.next b y h) ∧
        Language.pick outs b = some u ∧ Fits ticket u y h ∧ Publish.Valid h ∧ Extends g h := by
  cases op with
  | publish v =>
    cases ty <;> simp [rules] at ok
    subst outs
    cases pub : Publish.publish? g v with
    | none => exact Or.inr ⟨false, x, g, .writer, by simp [runtime, pub], rfl, trivial, valid, .refl _⟩
    | some pair =>
      obtain ⟨t,h⟩ := pair
      exact Or.inr ⟨true, x, h, .writer, by simp [runtime, pub], rfl, trivial,
        (Publish.publish_valid valid pub).1, publish_extends pub⟩
  | poll =>
    cases ty <;> simp [rules] at ok
    subst outs
    cases poll : Publish.poll g x.cursor ticket rf with
    | none => exact Or.inl (by simp [runtime, poll])
    | some pair =>
      obtain ⟨r, loan⟩ := pair
      cases loan with
      | none =>
        exact Or.inr ⟨false, {x with cursor := r}, g, .reader, by simp [runtime, poll], rfl, trivial, valid, .refl _⟩
      | some l =>
        obtain ⟨_, _, rfl, _⟩ := Publish.poll_sound valid poll
        exact Or.inr ⟨true, {x with cursor := r}, g, .granted, by simp [runtime, poll],
          rfl, ⟨x.cursor, rf, poll⟩, valid, .refl _⟩
  | read =>
    cases ty <;> simp [rules] at ok
    subst outs
    obtain ⟨prev, rf', poll⟩ := fit
    obtain ⟨_, _, _, v, _, read⟩ := Publish.poll_sound valid poll
    exact Or.inr ⟨true, {x with value := v}, g, .observed, by simp [runtime, read], rfl,
      ⟨⟨prev, rf', poll⟩, read⟩, valid, .refl _⟩

theorem laws (ticket : Ticket bits) : Language.Laws rules (runtime ticket) (model ticket) where
  widen := by
    intro d s t x g accepts fit
    obtain rfl : s = t := by simpa [rules] using accepts
    exact fit
  refl := fun _ g => .refl g
  stable := by
    intro d t x g h ext fit
    cases t with
    | granted => exact grant_stable ext fit
    | observed => exact ⟨grant_stable ext fit.1, read_stable ext fit.2⟩
    | _ => trivial
  descend := fun _ ext => ⟨ext, ext⟩
  left := fun _ ext => ⟨ext, ext⟩
  right := fun _ ext => ⟨ext, ext⟩
  primitive := fun ok fit valid => prim_safe ticket _ _ _ _ _ ok fit valid
  partition := by
    intro cut d t l r x g split fit valid
    cases t <;> simp [rules] at split
    obtain ⟨rfl, rfl⟩ := split
    exact ⟨_, _, (), (), rfl, trivial, trivial, trivial⟩
  recombine := by
    intro cut d a b l r t x y g join family left right valid
    cases l <;> cases r <;> simp [rules] at join
    subst t
    exact ⟨y, rfl, right⟩

structure Observation (t : Ticket bits) (x : Local) (g : Raw bits) : Prop where
  acquired : ∃ prev, Publish.poll g prev t (t.slot + 1) = some (x.cursor, some t.loan)
  release : g.flag[t.slot + 1]? = some ⟨t.word, some (t.slot + 1)⟩
  cell : g.payloads[t.slot]? = some x.value
  ordered : g.plainRead x.cursor t.slot = .ok x.value

/-- Every schedule of a checked client is fault-free. A return typed as
    observed has a specific reads-from witness and the value of that cell in
    the final shared history, including any later publications. -/
theorem checked_publication (ticket : Ticket bits) (p : Language.Program Ty Op Unit)
    (checked : Language.check rules p = true) (found : p[f]? = some proc)
    (entry : proc.entry = .root) (exits : proc.exits = (.observed, .observed))
    (es : List (Language.Turn Nat)) :
    ∃ m h, Language.run (runtime ticket) (Language.erase p) (.active f 0 {}) (Raw.empty bits) es =
        some (m,h) ∧ Publish.Valid h ∧ ∀ b x, m.result? = some (b,x) → Observation ticket x h := by
  have initial : (model ticket).rep () proc.entry {} (Raw.empty bits) := by rw [entry]; trivial
  obtain ⟨m, h, run, _, well, result⟩ := Language.checked_run (laws ticket) checked found
    initial (Publish.empty_valid bits) es
  refine ⟨m, h, run, well, ?_⟩
  intro b x returned
  have fit : Fits ticket .observed x h := by
    simpa [model, exits, Language.pick] using result b x returned
  obtain ⟨⟨prev, rf, poll⟩, read⟩ := fit
  obtain ⟨rfl, release, _, v, cell, raw⟩ := Publish.poll_sound well poll
  have eq : v = x.value := Except.ok.inj (raw.symm.trans read)
  exact ⟨⟨prev, poll⟩, release, eq ▸ cell, read⟩

namespace Example

def ticket : Ticket 3 := ⟨1, by decide⟩

private def writer : Language.Proc Ty Op Unit where
  entry := .writer
  exits := (.writer, .writer)
  blocks := [
    (.writer, .prim (.publish 11) 1 4), (.writer, .prim (.publish 29) 2 4),
    (.writer, .prim (.publish 47) 3 4), (.writer, .ret true), (.writer, .ret false)]

private def reader : Language.Proc Ty Op Unit where
  entry := .reader
  exits := (.observed, .observed)
  blocks := [(.reader, .prim .poll 1 0), (.granted, .prim .read 2 2), (.observed, .ret true)]

private def parent : Language.Proc Ty Op Unit where
  entry := .root
  exits := (.observed, .observed)
  blocks := [(.root, .fork () 1 2 1 2), (.observed, .ret true), (.observed, .ret false)]

def program : Language.Program Ty Op Unit := [parent, writer, reader]

theorem fork_safe (es : List (Language.Turn Nat)) :
    ∃ m h, Language.run (runtime ticket) (Language.erase program) (.active 0 0 {}) (Raw.empty 3) es =
        some (m,h) ∧ Publish.Valid h ∧ ∀ b x, m.result? = some (b,x) → Observation ticket x h :=
  checked_publication ticket program rfl (proc := parent) rfl rfl rfl es

private def rootTurn : Language.Turn Nat := {env := 0}
private def writeTurn : Language.Turn Nat := {path := [true], env := 0}
private def readTurn (rf : Nat) : Language.Turn Nat := {path := [false], env := rf}

/-- The first poll waits for a store. The second sees the first ticket and
    retries. The third acquires the second release, and the writer appends
    a third cell before the reader gets its payload. -/
def interleaving := [rootTurn, readTurn 1, writeTurn, readTurn 1, writeTurn, readTurn 2,
    writeTurn, readTurn 2, readTurn 2, writeTurn, rootTurn, rootTurn]

theorem reads_middle_cell :
    (Language.run (runtime ticket) (Language.erase program) (.active 0 0 {}) (Raw.empty 3)
      interleaving).map (fun (m,h) =>
        (m.result?.map (fun (b,x) => (b, x.cursor.flagFront, x.value)), h.payloads)) =
      some (some (true, 2, 29), #[11, 29, 47]) := rfl

private def withoutAcquire : Language.Program Ty Op Unit :=
  [parent, writer, { reader with blocks := [(.reader, .prim .read 1 1), (.observed, .ret true)] }]

/-- Two completed releases still leave the read unordered if the reader skips acquire. -/
example : Language.check rules withoutAcquire = false ∧
    Language.run (runtime ticket) (Language.erase withoutAcquire) (.active 0 0 {}) (Raw.empty 3)
      [rootTurn, writeTurn, writeTurn, readTurn 2] = none := ⟨rfl, rfl⟩

end Example

end Colang.AtomicLibrary
