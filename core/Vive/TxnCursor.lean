import Vive.Protocol.Transaction

/-! A transaction-scoped cursor, specified by a library. The generic checker
only consumes `rules`; it has no transaction, cursor, or borrowed-row cases.
`runtime` is a reference adapter over an immutable snapshot, not a DefraDB FFI.
The settlement operations and their external assumptions are inherited from
`ProtocolLibrary`: an absent reply waits, and negative reconciliation must
exclude later application of the same attempt. -/
namespace Vive.TxnCursor

open Language (Effect)

inductive Ty where
  | transaction (state : ProtocolLibrary.Ty)
  | cursor
  | row
  deriving DecidableEq, Repr

def openTxn : Ty := .transaction (.live .fresh)
def pending : Ty := .transaction (.live .uncertain)
def settled : Ty := .transaction .settled
def empty : Ty := .transaction .empty

inductive Op where
  | openCursor | nextRow | readRow | releaseRow | closeCursor
  | protocol (op : ProtocolLibrary.Op)
  | poll
  deriving Repr

/-- These fields are runtime data. No abstract transaction phase or ownership
    token is carried into execution. `borrowed` models the currently exposed
    row; advancing a real FFI cursor may invalidate that row's storage. -/
structure Local where
  transaction : ProtocolLibrary.Local := none
  snapshot : List Nat := []
  remaining : Option (List Nat) := none
  borrowed : Option Nat := none
  read : List Nat := []
  deriving Repr, DecidableEq

abbrev Event := ProtocolLibrary.Event
abbrev Global := ProtocolLibrary.Global
abbrev Arms := Option Ty × Option Ty

private def liftArms (a : ProtocolLibrary.Arms) : Arms :=
  (a.1.map Ty.transaction, a.2.map Ty.transaction)

def primRule : Op → Ty → Option Arms
  | .openCursor, t => if t = openTxn then some (some .cursor, none) else none
  | .nextRow, t => if t = .cursor then some (some .row, some .cursor) else none
  | .readRow, t => if t = .row then some (some .row, none) else none
  | .releaseRow, t => if t = .row then some (some .cursor, none) else none
  | .closeCursor, t => if t = .cursor then some (some openTxn, none) else none
  | .protocol op, .transaction t => (ProtocolLibrary.primRule op t).map liftArms
  | .protocol _, _ => none
  | .poll, t => some (some t, some t)

/-- The whole transaction/cursor moves into the callee or left child. A row
    cannot be separated from its cursor or transferred to a concurrent peer. -/
def rules : Language.Rules Ty Op Unit where
  prim := primRule
  split _ t := some (t, empty)
  join _ l r := if r = empty then some l else none
  fits a b := decide (a = b)

def effect : Op → Local → Global → Event → Option (Effect Local Global)
  | .openCursor, x, g, _ =>
    some (.next true {x with remaining := some x.snapshot} g)
  | .nextRow, x, g, _ => do
    match ← x.remaining with
    | [] => return .next false x g
    | value :: rest => return .next true {x with remaining := some rest, borrowed := some value} g
  | .readRow, x, g, _ => do
    let value ← x.borrowed
    return .next true {x with read := x.read ++ [value]} g
  | .releaseRow, x, g, _ => some (.next true {x with borrowed := none} g)
  | .closeCursor, x, g, _ => some (.next true {x with remaining := none} g)
  | .protocol op, x, g, e =>
    (ProtocolLibrary.effect op x.transaction g e).map fun
      | .wait => .wait
      | .next b transaction h => .next b {x with transaction} h
  | .poll, x, g, e => some (.next (!e.cancel) x g)

def runtime : Language.Runtime Local Op Unit Event Global where
  prim := effect
  split _ x := some (x, {})
  join _ l r := if r.transaction.isNone then some l else none

private def base : Ty → ProtocolLibrary.Ty
  | .transaction t => t
  | .cursor | .row => .live .fresh

/-- A live cursor and its current row belong to one transaction. Closed
    transaction states have neither. The model tracks actual handles/data;
    the compiler checks the abstract states and erases them. -/
def CursorFits : Ty → Local → Prop
  | .transaction _, x => x.remaining = none ∧ x.borrowed = none
  | .cursor, x => x.remaining.isSome = true ∧ x.borrowed = none
  | .row, x => x.remaining.isSome = true ∧ x.borrowed.isSome = true

def Fits (id : Nat) (owns : Bool) (t : Ty) (x : Local) (g : Global) : Prop :=
  ProtocolLibrary.Fits id owns (base t) x.transaction g ∧ CursorFits t x

def model (id : Nat) : Language.Model Bool Ty Local Unit Global where
  rep := Fits id
  world := ProtocolLibrary.World id
  family := (ProtocolLibrary.model id).family
  acts := (ProtocolLibrary.model id).acts
  tolerates := (ProtocolLibrary.model id).tolerates

private theorem pick_lift (a : ProtocolLibrary.Arms) (b : Bool) :
    Language.pick (liftArms a) b = (Language.pick a b).map Ty.transaction := by
  cases b <;> rfl

private theorem primitive {id : Nat} {owns : Bool} {t : Ty} {x : Local} {g : Global}
    {op : Op} {out : Arms} (ok : primRule op t = some out)
    (fit : Fits id owns t x g) (world : ProtocolLibrary.World id g) (e : Event) :
    effect op x g e = some .wait ∨ ∃ b y h u, effect op x g e = some (.next b y h) ∧
      Language.pick out b = some u ∧ Fits id owns u y h ∧ ProtocolLibrary.World id h ∧
      (owns = false → g = h) := by
  cases op with
  | poll =>
    cases ok
    exact Or.inr ⟨!e.cancel, x, g, t, rfl, by cases e.cancel <;> rfl,
      fit, world, fun _ => rfl⟩
  | protocol op =>
    cases t with
    | cursor | row => contradiction
    | transaction state =>
      cases rule : ProtocolLibrary.primRule op state with
      | none => simp [primRule, rule] at ok
      | some arms =>
        have equal : out = liftArms arms := by simpa [primRule, rule, eq_comm] using ok
        subst out
        rcases (ProtocolLibrary.laws id).primitive rule fit.1 world (e := e) with wait | next
        · change ProtocolLibrary.effect op x.transaction g e = some .wait at wait
          exact Or.inl (by simp [effect, wait])
        · obtain ⟨b, y, h, u, step, branch, rep, valid, act⟩ := next
          change ProtocolLibrary.effect op x.transaction g e = some (.next b y h) at step
          exact Or.inr ⟨b, {x with transaction := y}, h, .transaction u,
            by simp [effect, step], by simp [pick_lift, branch],
            ⟨rep, fit.2⟩, valid, act⟩
  | openCursor =>
    have state : t = openTxn := by
      by_cases h : t = openTxn
      · exact h
      · simp [primRule, h] at ok
    subst t
    have equal : out = (some Ty.cursor, none) := by simpa [primRule, eq_comm] using ok
    subst out
    exact Or.inr ⟨true, {x with remaining := some x.snapshot}, g, .cursor, rfl, rfl,
      ⟨fit.1, by exact ⟨rfl, fit.2.2⟩⟩, world, fun _ => rfl⟩
  | nextRow =>
    have state : t = .cursor := by
      by_cases h : t = .cursor
      · exact h
      · simp [primRule, h] at ok
    subst t
    have equal : out = (some Ty.row, some Ty.cursor) := by simpa [primRule, eq_comm] using ok
    subst out
    cases remaining : x.remaining with
    | none => simp [Fits, CursorFits, remaining] at fit
    | some values =>
      cases values with
      | nil => exact Or.inr ⟨false, x, g, .cursor, by simp [effect, remaining], rfl,
          fit, world, fun _ => rfl⟩
      | cons value rest =>
        exact Or.inr ⟨true, {x with remaining := some rest, borrowed := some value}, g,
          .row, by simp [effect, remaining], rfl, ⟨fit.1, rfl, rfl⟩, world, fun _ => rfl⟩
  | readRow =>
    have state : t = .row := by
      by_cases h : t = .row
      · exact h
      · simp [primRule, h] at ok
    subst t
    have equal : out = (some Ty.row, none) := by simpa [primRule, eq_comm] using ok
    subst out
    cases borrowed : x.borrowed with
    | none => simp [Fits, CursorFits, borrowed] at fit
    | some value =>
      exact Or.inr ⟨true, {x with read := x.read ++ [value]}, g, .row,
        by simp [effect, borrowed], rfl, fit, world, fun _ => rfl⟩
  | releaseRow =>
    have state : t = .row := by
      by_cases h : t = .row
      · exact h
      · simp [primRule, h] at ok
    subst t
    have equal : out = (some Ty.cursor, none) := by simpa [primRule, eq_comm] using ok
    subst out
    exact Or.inr ⟨true, {x with borrowed := none}, g, .cursor, rfl, rfl,
      ⟨fit.1, fit.2.1, rfl⟩, world, fun _ => rfl⟩
  | closeCursor =>
    have state : t = .cursor := by
      by_cases h : t = .cursor
      · exact h
      · simp [primRule, h] at ok
    subst t
    have equal : out = (some openTxn, none) := by simpa [primRule, eq_comm] using ok
    subst out
    exact Or.inr ⟨true, {x with remaining := none}, g, openTxn, rfl, rfl,
      ⟨fit.1, rfl, fit.2.2⟩, world, fun _ => rfl⟩

/-- Cursor operations preserve the base transaction model. Generic call/fork
    checking retains its single owner, including while settlement waits. -/
theorem laws (id : Nat) : Language.Laws rules runtime (model id) where
  widen := by
    intro d s t x g equal fit
    have same : s = t := by simpa [rules] using equal
    exact same ▸ fit
  refl := (ProtocolLibrary.laws id).refl
  stable := by
    intro d t x g h tolerated fit
    exact ⟨(ProtocolLibrary.laws id).stable tolerated fit.1, fit.2⟩
  descend := by
    intro k d l r g h family tolerated
    exact (ProtocolLibrary.laws id).descend (k := k) family tolerated
  left := by
    intro k d l r g h family action
    exact (ProtocolLibrary.laws id).left (k := k) family action
  right := by
    intro k d l r g h family action
    exact (ProtocolLibrary.laws id).right (k := k) family action
  primitive := by
    intro op t out d x g e ok fit world
    exact primitive ok fit world e
  partition := by
    intro k d t l r x g split fit world
    have equal : (t, empty) = (l, r) := by simpa [rules] using split
    cases equal
    obtain ⟨y, z, a, b, raw, family, left, right⟩ :=
      (ProtocolLibrary.laws id).partition (t := base t) (k := k) rfl fit.1 world
    simp only [ProtocolLibrary.runtime, Option.some.injEq, Prod.mk.injEq] at raw
    obtain ⟨rfl, rfl⟩ := raw
    exact ⟨x, {}, a, b, rfl, family, ⟨left, fit.2⟩, ⟨right, rfl, rfl⟩⟩
  recombine := by
    intro k d a b l r t x y g join family left right world
    have rightEmpty : r = empty := by
      by_cases h : r = empty
      · exact h
      · simp [rules, h] at join
    subst r
    have equal : l = t := by simpa [rules] using join
    subst t
    obtain ⟨z, raw, fit⟩ := (ProtocolLibrary.laws id).recombine
      (l := base l) (v := .empty) (t := base l) (k := k) rfl family left.1 right.1 world
    have noTxn : y.transaction = none := right.1.2
    have same : x.transaction = z := by simpa [ProtocolLibrary.runtime, noTxn] using raw
    exact ⟨x, by simp [runtime, noTxn], by simpa [← same] using And.intro fit left.2⟩

/-- Transaction handles retained by running tasks, suspended calls, and
    completed children that have not yet rejoined their parent. -/
def handles : Language.Machine Local Unit → List Nat
  | .active _ _ x | .returned _ x => x.transaction.toList
  | .calling _ _ _ _ frame child => handles child ++ frame.transaction.toList
  | .joining _ _ _ _ left right => handles left ++ handles right

private def custody (id : Nat) (owns : Bool) (held : List Nat) (g : Global) : Prop :=
  if owns then held ++ g.receipts.map Resource.Receipt.id = [id] else held = []

private theorem local_custody {id : Nat} (fit : Fits id owns t x g) :
    custody id owns x.transaction.toList g := by
  have baseFit := fit.1
  cases state : base t with
  | empty =>
    rw [state] at baseFit
    obtain ⟨rfl, noTxn⟩ := baseFit
    simp [custody, noTxn]
  | live phase =>
    rw [state] at baseFit
    obtain ⟨rfl, txn, receipts, _⟩ := baseFit
    simp [custody, txn, receipts]
  | settled =>
    rw [state] at baseFit
    obtain ⟨rfl, noTxn, _, receipts, _⟩ := baseFit
    simp [custody, noTxn, receipts]

private theorem tree_custody {id : Nat}
    (typed : Language.Typed rules (model id) p owns g outs machine) :
    custody id owns (handles machine) g := by
  induction typed with
  | active _ _ fit | returned fit => exact local_custody fit
  | weaken _ _ ih => exact ih
  | calling _ family frame _ _ ih =>
    obtain ⟨rfl, rfl⟩ := family
    have noFrame : _ = [] := local_custody frame
    simpa only [handles, noFrame, List.append_nil] using ih
  | joining _ family _ _ _ left right =>
    obtain ⟨rfl, rfl⟩ := family
    have noRight : _ = [] := right
    simpa only [handles, noRight, List.append_nil] using left

/-- Every finite schedule retains exactly one transaction owner or its
    terminal receipt. A completed client has no open cursor or borrowed row,
    and its receipt agrees with the external application count. No progress
    or eventual response is assumed. -/
theorem checked_client (id : Nat) (rows : List Nat) (p : Language.Program Ty Op Unit)
    (typed : Language.check rules p = true) (found : p[f]? = some proc)
    (input : proc.entry = openTxn) (output : proc.exits = (settled, settled))
    (turns : List (Language.Turn Event)) :
    ∃ machine g, Language.run runtime (Language.erase p)
      (.active f 0 {transaction := some id, snapshot := rows}) {} turns = some (machine, g) ∧
      ProtocolLibrary.World id g ∧ handles machine ++ g.receipts.map Resource.Receipt.id = [id] ∧
      ∀ b x, machine.result? = some (b, x) → x.transaction = none ∧
        x.remaining = none ∧ x.borrowed = none ∧ ProtocolLibrary.Settled id g := by
  have start : Fits id true proc.entry {transaction := some id, snapshot := rows} {} := by
    rw [input]
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨machine, g, ran, tree, world, done⟩ := Language.checked_run (laws id) typed found start
    (by exact ⟨by decide, Or.inl rfl⟩) turns
  refine ⟨machine, g, ran, world, tree_custody tree, ?_⟩
  intro b x returned
  have fit : Fits id true settled x g := by
    simpa [output, Language.pick, model] using done b x returned
  exact ⟨fit.1.2.1, fit.2.1, fit.2.2, fit.1.2.2⟩

end Vive.TxnCursor
