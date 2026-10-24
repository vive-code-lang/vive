import Std

/-!
# Scoped responsibility

Slot zero is the innermost local. A scope can introduce a vacant destination or
atomically acquire a resource. The policy travels with the value. Moving a
value into an outer slot therefore moves responsibility to its new scope.

The checker tracks policies. The machine allocates fresh identities and keeps
receipts for terminal actions. In the raw machine a move can overwrite an
occupied destination and leak its original owner. The soundness theorem compares
the machine's receipts with *all* identities acquired, including lost ones.
-/

namespace Colang.Resource

inductive Policy where
  | auto
  | mustFinish
  deriving DecidableEq, Repr

inductive ExitKind where
  | normal
  | failure
  | cancel
  deriving DecidableEq, Repr

inductive Terminal where
  | finish
  | dispose
  | abort
  deriving DecidableEq, Repr

/-- These are atomic local terminal effects. A fallible remote commit needs
    an outcome and a policy of its own. -/
def fallback : Policy → ExitKind → Option Terminal
  | .auto, _ => some .dispose
  | .mustFinish, .normal => none
  | .mustFinish, _ => some .abort

inductive Op where
  | use (slot : Nat)
  | move (src dst : Nat)
  | finish (slot : Nat)
  deriving Repr

inductive Program where
  | skip
  | fail
  | act (op : Op)
  | seq (first second : Program)
  | branch (left right : Program)
  | scope (initial : Option Policy) (body : Program)
  deriving Repr

abbrev Slots (α : Type) := List (Option α)
abbrev Shape := Slots Policy
abbrev Post := ExitKind → Shape → Bool

def checkOp : Op → Slots α → Option (Slots α)
  | .use i, s =>
    match s[i]? with
    | some (some _) => some s
    | _ => none
  | .finish i, s =>
    match s[i]? with
    | some (some _) => some (s.set i none)
    | _ => none
  | .move src dst, s =>
    let cleared := s.set src none
    match s[src]?, cleared[dst]? with
    | some (some p), some none => some (cleared.set dst (some p))
    | _, _ => none

def checkPop (k : ExitKind) (s : Shape) (post : Post) : Bool :=
  match s with
  | [] => false
  | none :: tail => post k tail
  | some p :: tail => (fallback p k).isSome && post k tail

/-- A continuation supplies the checks still to be made on each exit. Cancellation
    can occur on entry to every node, including the new owner's first instruction. -/
def check (p : Program) (s : Shape) (post : Post) : Bool :=
  post .cancel s && match p with
  | .skip => post .normal s
  | .fail => post .failure s
  | .act op => (checkOp op s).any (post .normal)
  | .branch l r => check l s post && check r s post
  | .scope initial body => check body (initial :: s) (fun k t => checkPop k t post)
  | .seq a b => check a s fun k t =>
    match k with
    | .normal => check b t post
    | .failure => post .failure t
    | .cancel => post .cancel t

def accepts (p : Program) : Bool := check p [] (fun _ s => s.isEmpty)

structure Owner where
  id : Nat
  policy : Policy
  deriving DecidableEq, Repr

structure Receipt where
  id : Nat
  action : Terminal
  deriving DecidableEq, Repr

structure Machine where
  slots : Slots Owner := []
  nextId : Nat := 0
  receipts : List Receipt := []
  deriving Repr

def shape (s : Slots Owner) : Shape := s.map (Option.map Owner.policy)

def Machine.enter (m : Machine) : Option Policy → Machine
  | none => { m with slots := none :: m.slots }
  | some p =>
    { m with slots := some ⟨m.nextId, p⟩ :: m.slots, nextId := m.nextId + 1 }

def Machine.pop (m : Machine) (k : ExitKind) : Option Machine :=
  match m.slots with
  | [] => none
  | none :: tail => some { m with slots := tail }
  | some t :: tail => do
    let a ← fallback t.policy k
    return { m with slots := tail, receipts := ⟨t.id, a⟩ :: m.receipts }

/-- Raw moves overwrite their destination. The abstract checker must justify
    that this store cannot lose a live resource. -/
def Machine.exec (m : Machine) : Op → Option Machine
  | .use i =>
    match m.slots[i]? with
    | some (some _) => some m
    | _ => none
  | .finish i =>
    match m.slots[i]? with
    | some (some t) =>
      some { m with slots := m.slots.set i none, receipts := ⟨t.id, .finish⟩ :: m.receipts }
    | _ => none
  | .move src dst =>
    let cleared := m.slots.set src none
    match m.slots[src]?, cleared[dst]? with
    | some (some t), some _ => some { m with slots := cleared.set dst (some t) }
    | _, _ => none

/-- Each syntax-tree position gets an independent choice. Atomic primitives
    have no intermediate cancellation point. -/
inductive Decision where
  | left | right | interrupt
  deriving DecidableEq, Repr

abbrev Oracle := Nat → Decision

def run (p : Program) (m : Machine) (choose : Oracle) (node : Nat := 1) :
    Option (ExitKind × Machine) :=
  if choose node == .interrupt then some (.cancel, m) else
  match p with
  | .skip => some (.normal, m)
  | .fail => some (.failure, m)
  | .act op => (m.exec op).map (fun t => (.normal, t))
  | .branch l r =>
    if choose node == .left then run l m choose (2 * node)
    else run r m choose (2 * node + 1)
  | .scope initial body => do
    let (k, t) ← run body (m.enter initial) choose (2 * node)
    return (k, ← t.pop k)
  | .seq a b => do
    let (k, t) ← run a m choose (2 * node)
    match k with
    | .normal => run b t choose (2 * node + 1)
    | _ => return (k, t)

def liveIds (s : Slots Owner) : List Nat :=
  s.filterMap (fun x => x.map Owner.id)

/-- For every identity ever allocated there is exactly one owner or receipt.
    The allocation counter is independent of the slot update and receipt log. -/
def Accounted (m : Machine) : Prop :=
  (liveIds m.slots ++ m.receipts.map Receipt.id).Perm (List.range m.nextId)

@[simp] private theorem shape_set (s : Slots Owner) (i : Nat) (v : Option Owner) :
    shape (s.set i v) = (shape s).set i (v.map Owner.policy) := by
  simp [shape]

@[simp] private theorem shape_get (s : Slots Owner) (i : Nat) :
    (shape s)[i]? = s[i]?.map (Option.map Owner.policy) := by
  simp [shape]

@[simp] private theorem live_nil : liveIds [] = [] := rfl

@[simp] private theorem live_cons_none (s : Slots Owner) :
    liveIds (none :: s) = liveIds s := rfl

@[simp] private theorem live_cons_some (t : Owner) (s : Slots Owner) :
    liveIds (some t :: s) = t.id :: liveIds s := rfl

theorem clear_perm {s : Slots Owner} {i : Nat} {t : Owner}
    (h : s[i]? = some (some t)) : (liveIds s).Perm (t.id :: liveIds (s.set i none)) := by
  induction i generalizing s with
  | zero =>
    cases s with
    | nil => simp at h
    | cons hd tl =>
      simp at h
      subst hd
      simp
  | succ i ih =>
    cases s with
    | nil => simp at h
    | cons hd tl =>
      simp at h
      cases hd with
      | none => simpa using ih h
      | some x => exact ((ih h).cons x.id).trans (.swap _ _ _)

private theorem id_mem {s : Slots Owner} {i : Nat} {t : Owner}
    (h : s[i]? = some (some t)) : t.id ∈ liveIds s :=
  (clear_perm h).mem_iff.mpr (List.mem_cons_self ..)

theorem slot_id_lt {m : Machine} (good : Accounted m) {i : Nat} {x : Owner}
    (hi : m.slots[i]? = some (some x)) : x.id < m.nextId :=
  List.mem_range.mp (good.mem_iff.mp (List.mem_append_left _ (id_mem hi)))

theorem slot_ids_ne {m : Machine} (good : Accounted m) {i j : Nat} {x y : Owner}
    (hi : m.slots[i]? = some (some x)) (hj : m.slots[j]? = some (some y))
    (ne : i ≠ j) : x.id ≠ y.id := by
  have after : (m.slots.set i none)[j]? = some (some y) := by simpa [ne] using hj
  have perm : (x.id :: (liveIds (m.slots.set i none) ++ m.receipts.map Receipt.id)).Perm
      (List.range m.nextId) := ((clear_perm hi).symm.append_right _).trans good
  have absent := (List.nodup_cons.mp (perm.nodup_iff.mpr List.nodup_range)).1
  intro eq
  exact absent (eq ▸ List.mem_append_left _ (id_mem after))

private theorem fill_perm {s : Slots Owner} {i : Nat} (t : Owner)
    (h : s[i]? = some none) :
    (liveIds (s.set i (some t))).Perm (t.id :: liveIds s) := by
  induction i generalizing s with
  | zero =>
    cases s with
    | nil => simp at h
    | cons hd tl =>
      simp at h
      subst hd
      simp
  | succ i ih =>
    cases s with
    | nil => simp at h
    | cons hd tl =>
      simp at h
      cases hd with
      | none => simpa using ih h
      | some x => exact ((ih h).cons x.id).trans (.swap _ _ _)

theorem enter_sound (m : Machine) (v : Option Policy) (good : Accounted m) :
    shape (m.enter v).slots = v :: shape m.slots ∧ Accounted (m.enter v) := by
  cases v with
  | none => exact ⟨rfl, good⟩
  | some p =>
    refine ⟨rfl, ?_⟩
    unfold Accounted at *
    simp only [Machine.enter, live_cons_some, List.cons_append, List.range_succ]
    exact (good.cons m.nextId).trans (List.perm_append_singleton _ _).symm

theorem pop_sound (m : Machine) (k : ExitKind) (post : Post)
    (ok : checkPop k (shape m.slots) post = true) (good : Accounted m) :
    ∃ t, m.pop k = some t ∧ Accounted t ∧ post k (shape t.slots) = true := by
  cases hs : m.slots with
  | nil => simp [hs, shape, checkPop] at ok
  | cons hd tl =>
    cases hd with
    | none =>
      refine ⟨{ m with slots := tl }, by simp [Machine.pop, hs], ?_, ?_⟩
      · simpa [Accounted, hs] using good
      · simpa [hs, shape, checkPop] using ok
    | some x =>
      cases hf : fallback x.policy k with
      | none => simp [hs, hf, shape, checkPop] at ok
      | some a =>
        refine ⟨{ m with slots := tl, receipts := ⟨x.id, a⟩ :: m.receipts },
          by simp [Machine.pop, hs, hf], ?_, ?_⟩
        · unfold Accounted at *
          simp only [hs, live_cons_some, List.cons_append] at good
          exact List.perm_middle.trans good
        · simpa [hs, hf, shape, checkPop] using ok

theorem checkOp_sound (op : Op) (m : Machine) (s : Shape)
    (ok : checkOp op (shape m.slots) = some s) (good : Accounted m) :
    ∃ t, m.exec op = some t ∧ shape t.slots = s ∧ Accounted t := by
  cases op with
  | use i =>
    cases h : m.slots[i]? with
    | none => simp [checkOp, h] at ok
    | some v =>
      cases v with
      | none => simp [checkOp, h] at ok
      | some x =>
        exact ⟨m, by simp [Machine.exec, h], by simpa [checkOp, h] using ok, good⟩
  | finish i =>
    cases h : m.slots[i]? with
    | none => simp [checkOp, h] at ok
    | some v =>
      cases v with
      | none => simp [checkOp, h] at ok
      | some x =>
        let t := { m with slots := m.slots.set i none, receipts := ⟨x.id, .finish⟩ :: m.receipts }
        refine ⟨t, by simp [t, Machine.exec, h], ?_, ?_⟩
        · simpa [t, shape_set, checkOp, h] using ok
        · unfold Accounted at *
          exact List.perm_middle.trans (((clear_perm h).symm.append_right _).trans good)
  | move src dst =>
    cases h : m.slots[src]? with
    | none => simp [checkOp, h] at ok
    | some v =>
      cases v with
      | none => simp [checkOp, h] at ok
      | some x =>
        have cleared : ((shape m.slots).set src none)[dst]? =
            (m.slots.set src none)[dst]?.map (Option.map Owner.policy) := by
          simpa using shape_get (m.slots.set src none) dst
        cases hd : (m.slots.set src none)[dst]? with
        | none => simp [checkOp, h, cleared, hd] at ok
        | some v' =>
          cases v' with
          | some _ => simp [checkOp, h, cleared, hd] at ok
          | none =>
            refine ⟨{ m with slots := (m.slots.set src none).set dst (some x) },
              by simp [Machine.exec, h, hd], ?_, ?_⟩
            · simpa [checkOp, h, cleared, hd] using ok
            · exact (((fill_perm x hd).trans (clear_perm h).symm).append_right _).trans good

/-- Every oracle execution of an accepted fragment returns, conserves each
    individual obligation, and satisfies the checked continuation. -/
theorem check_sound (p : Program) (m : Machine) (post : Post) (choose : Oracle) (node : Nat)
    (ok : check p (shape m.slots) post = true) (good : Accounted m) :
    ∃ k t, run p m choose node = some (k, t) ∧ Accounted t ∧ post k (shape t.slots) = true := by
  induction p generalizing m post node
  all_goals
    rw [check, Bool.and_eq_true] at ok
    by_cases stop : choose node = .interrupt
    · exact ⟨.cancel, m, by simp [run, stop], good, ok.1⟩
  · exact ⟨.normal, m, by simp [run, stop], good, ok.2⟩
  · exact ⟨.failure, m, by simp [run, stop], good, ok.2⟩
  · rename_i op
    cases h : checkOp op (shape m.slots) with
    | none => simp [h] at ok
    | some s =>
      obtain ⟨t, exec, ty, alive⟩ := checkOp_sound op m s h good
      exact ⟨.normal, t, by simp [run, stop, exec], alive, by simpa [h, ty] using ok.2⟩
  · rename_i a b iha ihb
    obtain ⟨k, t, exec, conserved, continued⟩ := iha m _ (2 * node) ok.2 good
    cases k with
    | normal =>
      obtain ⟨k, u, execB, done, result⟩ := ihb t post (2 * node + 1) continued conserved
      exact ⟨k, u, by simp [run, stop, exec, execB], done, result⟩
    | failure => exact ⟨.failure, t, by simp [run, stop, exec], conserved, continued⟩
    | cancel => exact ⟨.cancel, t, by simp [run, stop, exec], conserved, continued⟩
  · rename_i l r ihl ihr
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp ok.2
    by_cases side : choose node = .left
    · simpa [run, stop, side] using ihl m post (2 * node) hl good
    · simpa [run, stop, side] using ihr m post (2 * node + 1) hr good
  · rename_i initial body ih
    obtain ⟨ty, alive⟩ := enter_sound m initial good
    obtain ⟨k, t, exec, conserved, exitOk⟩ := ih (m.enter initial)
      (fun k s => checkPop k s post) (2 * node) (ty ▸ ok.2) alive
    obtain ⟨u, pop, done, result⟩ := pop_sound t k post exitOk conserved
    exact ⟨k, u, by simp [run, stop, exec, pop], done, result⟩

/-- A closed run has one terminal receipt for every acquired ID, regardless
    of branch selections and cancellation at any node. -/
theorem closed_exactly_once (p : Program) (ok : accepts p = true) (choose : Oracle) :
    ∃ k t, run p {} choose = some (k, t) ∧ t.slots = [] ∧
      (t.receipts.map Receipt.id).Perm (List.range t.nextId) := by
  obtain ⟨k, t, exec, alive, exitOk⟩ := check_sound p {} (fun _ s => s.isEmpty) choose 1 ok .rfl
  have hempty : t.slots = [] := by simpa [shape] using exitOk
  exact ⟨k, t, exec, hempty, by simpa [Accounted, hempty] using alive⟩

end Colang.Resource
