import Colang.Language
import Colang.TaskProtocol

/-! One must-finish transaction passed by ownership through common-language
calls and forks. Its phase is an interface type. The erased local is just an
optional resource ID. The shared world records the external application
count and terminal receipts, so a lost acknowledgment remains observable. -/
namespace Colang.ProtocolLibrary

open Language (Effect)
open Interface.Settlement (Phase Action Outcome Network api invoke rep post)
open TaskProtocol.Transaction (terminal)

inductive Ty where
  | empty | live (phase : Phase) | settled
  deriving DecidableEq, Repr

inductive Op where
  | invoke (op : Action)
  | finish (r : Outcome)
  | poll
  deriving Repr

structure Event where
  network : Option Network := none
  cancel : Bool := false
  deriving Repr

structure Global where
  applied : Nat := 0
  receipts : List Resource.Receipt := []
  deriving Repr, DecidableEq

abbrev Local := Option Nat
abbrev Arms := Option Ty × Option Ty

private def arms (o : Interface.Outcomes Phase) : Arms :=
  ((o.after true).map Ty.live, (o.after false).map Ty.live)

def primRule : Op → Ty → Option Arms
  | .invoke a, .live p => (api.rule p a).map arms
  | .finish r, .live p => if api.finish p r then some (some .settled, none) else none
  | .poll, t => some (some t, some t)
  | _, _ => none

/-- The owner moves into the callee or left child. The sibling's empty frame
    can execute ordinary instructions while the transaction is pending. -/
def rules : Language.Rules Ty Op Unit where
  prim := primRule
  split _ t := some (t, .empty)
  join _ l r := if r = .empty then some l else none
  fits a b := decide (a = b)

def effect : Op → Local → Global → Event → Option (Effect Local Global)
  | .invoke a, some id, g, e =>
    match e.network with
    | none => some .wait
    | some reply => do
      let (b, applied) ← invoke a g.applied reply
      return .next b (some id) {g with applied}
  | .finish r, some id, g, _ =>
    some (.next true none {g with receipts := ⟨id, terminal r⟩ :: g.receipts})
  | .poll, x, g, e => some (.next (!e.cancel) x g)
  | _, _, _, _ => none

def runtime : Language.Runtime Local Op Unit Event Global where
  prim := effect
  split _ x := some (x, none)
  join _ l r := if r.isNone then some l else none

/-- The raw protocol call has the same wait, branch and external effect as
    the existing worker or reaper cursor, for every available/missing reply.
    The two control machines may schedule their continuations differently. -/
theorem agrees_with_cursor (id : Nat) (g : Global) (e : Event)
    (c yes no : TaskProtocol.Cursor Action Outcome) (a : Action)
    (head : c.head = .call a yes no) :
    (effect (.invoke a) (some id) g e).map (fun
      | .wait => TaskProtocol.Advance.more c g.applied
      | .next b _ h => .more (if b then yes else no) h.applied) =
      TaskProtocol.advance invoke c g.applied e.network := by
  cases input : e.network with
  | none => simp [effect, TaskProtocol.advance, head, input]
  | some net =>
    cases invoked : invoke a g.applied net with
    | none => simp [effect, TaskProtocol.advance, head, input, invoked]
    | some pair =>
      obtain ⟨b,n⟩ := pair
      simp [effect, TaskProtocol.advance, head, input, invoked]

def Settled (id : Nat) (g : Global) : Prop :=
  ∃ r, g.receipts = [⟨id, terminal r⟩] ∧ post r g.applied

def World (id : Nat) (g : Global) : Prop :=
  g.applied ≤ 1 ∧ (g.receipts = [] ∨ Settled id g)

def Fits (id : Nat) (owns : Bool) : Ty → Local → Global → Prop
  | .empty, x, _ => owns = false ∧ x = none
  | .live p, x, g => owns = true ∧ x = some id ∧ g.receipts = [] ∧ rep p g.applied
  | .settled, x, g => owns = true ∧ x = none ∧ Settled id g

def model (id : Nat) : Language.Model Bool Ty Local Unit Global where
  rep := Fits id
  world := World id
  family _ d l r := l = d ∧ r = false
  acts d g h := d = false → g = h
  tolerates d g h := d = true → g = h

private theorem bounded (p : Phase) (h : rep p n) : n ≤ 1 := by
  cases p <;> simp_all [rep]

private theorem pick_arms (o : Interface.Outcomes Phase) (b : Bool) :
    Language.pick (arms o) b = (o.after b).map Ty.live := by cases b <;> rfl

private theorem prim_safe {id : Nat} {t : Ty} {d : Bool} {g : Global}
    {op : Op} {out : Arms} {x : Local} (ok : primRule op t = some out)
    (fit : Fits id d t x g) (valid : World id g) (e : Event) :
    effect op x g e = some .wait ∨ ∃ b y h u, effect op x g e = some (.next b y h) ∧
      Language.pick out b = some u ∧ Fits id d u y h ∧ World id h ∧ (d = false → g = h) := by
  cases op with
  | poll =>
    cases ok
    exact Or.inr ⟨!e.cancel, x, g, t, rfl, by cases e.cancel <;> rfl, fit, valid, fun _ => rfl⟩
  | invoke a =>
    cases t with
    | empty | settled => contradiction
    | live p =>
      obtain ⟨rfl, rfl, pending, state⟩ := fit
      cases rule : api.rule p a with
      | none => simp [primRule, rule] at ok
      | some o =>
        have hout : out = arms o := by simpa [primRule, rule, eq_comm] using ok
        subst out
        cases replied : e.network with
        | none => exact Or.inl (by simp [effect, replied])
        | some net =>
          obtain ⟨b, n, q, step, arm, hs⟩ := Interface.Settlement.implements.step p a o _ net state rule
          refine Or.inr ⟨b, some id, {g with applied := n}, .live q, ?_, ?_, ?_, ?_, by simp⟩
          · simp [effect, replied, step]
          · simp [pick_arms, arm]
          · exact ⟨rfl, rfl, pending, hs⟩
          · exact ⟨bounded q hs, Or.inl pending⟩
  | finish r =>
    cases t with
    | empty | settled => contradiction
    | live p =>
      obtain ⟨rfl, rfl, pending, state⟩ := fit
      by_cases h : api.finish p r = true
      · have hout : out = (some Ty.settled, none) := by simpa [primRule, h, eq_comm] using ok
        subst out
        have post' := Interface.Settlement.implements.exit p r _ state h
        have final : Settled id {g with receipts := ⟨id, terminal r⟩ :: g.receipts} :=
          ⟨r, by simp [pending], post'⟩
        exact Or.inr ⟨true, none, _, .settled, rfl, rfl, ⟨rfl, rfl, final⟩,
          ⟨valid.1, Or.inr final⟩, by simp⟩
      · simp [primRule, h] at ok

theorem laws (id : Nat) : Language.Laws rules runtime (model id) where
  widen := by
    intro d s t x g fit here
    obtain rfl : s = t := by simpa [rules] using fit
    exact here
  refl := fun _ _ _ => rfl
  stable := by
    intro d t x g h tol fit
    cases t with
    | empty => exact fit
    | live _ | settled => rwa [← tol fit.1]
  descend := by
    intro k d l r g h fam tol
    obtain ⟨rfl,rfl⟩ := fam
    exact ⟨tol, by simp [model]⟩
  left := by
    intro k d l r g h fam act
    obtain ⟨rfl,rfl⟩ := fam
    exact ⟨act, by simp [model]⟩
  right := by
    intro k d l r g h fam act
    obtain ⟨rfl,rfl⟩ := fam
    have same := act rfl
    exact ⟨fun _ => same, fun _ => same⟩
  primitive := fun ok fit valid => prim_safe ok fit valid _
  partition := by
    intro k d t l r x g h fit _
    obtain ⟨rfl, rfl⟩ : t = l ∧ Ty.empty = r := by simpa [rules] using h
    exact ⟨x, none, d, false, rfl, ⟨rfl,rfl⟩, fit, ⟨rfl,rfl⟩⟩
  recombine := by
    intro k d l r lt rt t x y g ok fam hl hr _
    obtain ⟨rfl,rfl⟩ := fam
    by_cases empty : rt = Ty.empty
    · subst rt
      obtain ⟨_, rfl⟩ := hr
      obtain rfl : lt = t := by simpa [rules] using ok
      exact ⟨x, rfl, hl⟩
    · simp [rules, empty] at ok

/-- IDs held by raw active tasks, suspended frames and completed children. -/
def handles : Language.Machine Local Unit → List Nat
  | .active _ _ x | .returned _ x => x.toList
  | .calling _ _ _ _ frame c => handles c ++ frame.toList
  | .joining _ _ _ _ l r => handles l ++ handles r

private def custody (id : Nat) (d : Bool) (held : List Nat) (g : Global) : Prop :=
  if d then held ++ g.receipts.map Resource.Receipt.id = [id] else held = []

private theorem local_custody {id : Nat} (h : Fits id d t x g) : custody id d x.toList g := by
  cases t with
  | empty => obtain ⟨rfl,rfl⟩ := h; rfl
  | live _ => obtain ⟨rfl,rfl,empty,_⟩ := h; simp [custody, empty]
  | settled => obtain ⟨rfl,rfl,_,log,_⟩ := h; simp [custody, log]

private theorem tree_custody {id : Nat} (h : Language.Typed rules (model id) p d g outs state) :
    custody id d (handles state) g := by
  induction h with
  | active _ _ rep | returned rep => exact local_custody rep
  | weaken _ _ ih => exact ih
  | calling _ family frame _ _ ih =>
    obtain ⟨rfl,rfl⟩ := family
    have empty : _ = [] := local_custody frame
    simpa only [handles, empty, List.append_nil] using ih
  | joining _ family _ _ _ il ir =>
    obtain ⟨rfl,rfl⟩ := family
    have empty : _ = [] := ir
    simpa only [handles, empty, List.append_nil] using il

/-- The common prefix theorem applies to every ordinary checked program
    accepting a fresh transaction. A complete return with a settled exit has
    exactly one receipt for this ID matching the actual application count. -/
theorem checked_settlement (id : Nat) (p : Language.Program Ty Op Unit)
    (typed : Language.check rules p = true) (found : p[f]? = some proc)
    (input : proc.entry = .live .fresh) (output : proc.exits = (.settled,.settled))
    (turns : List (Language.Turn Event)) :
    ∃ m g, Language.run runtime (Language.erase p) (.active f 0 (some id)) {} turns =
      some (m, g) ∧ World id g ∧ handles m ++ g.receipts.map Resource.Receipt.id = [id] ∧
      ∀ b x, m.result? = some (b,x) → x = none ∧ Settled id g := by
  have start : Fits id true proc.entry (some id) {} := by rw [input]; exact ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨m,g,ran,tree,world,done_⟩ := Language.checked_run (laws id) typed found start
    (by exact ⟨by decide, Or.inl rfl⟩) turns
  refine ⟨m,g,ran,world,tree_custody tree,?_⟩
  intro b x ret
  have h := done_ b x ret
  have fit : Fits id true .settled x g := by simpa [output, Language.pick, model] using h
  exact fit.2

/-- Reattach a child's receipt to the frame from which its must-finish owner
    was detached. Other slots and pre-existing receipts retain their IDs. -/
theorem reattach {id : Nat} (m : Resource.Machine) (ok : Resource.Accounted m)
    (held : m.slots[i]? = some (some ⟨id, .mustFinish⟩)) (done_ : Settled id g) :
    Transfer.detach [i] m.slots = some (m.slots.set i none, [id]) ∧
      Resource.Accounted {m with slots := m.slots.set i none, receipts := g.receipts ++ m.receipts} := by
  obtain ⟨r, receipt, _⟩ := done_
  refine ⟨by simp [Transfer.detach, held], ?_⟩
  have remaining := ((Resource.clear_perm held).symm.append_right _).trans ok
  simpa [Resource.Accounted, receipt] using List.perm_middle.trans remaining

namespace Examples

private abbrev Proc := Language.Proc Ty Op Unit
private abbrev Program := Language.Program Ty Op Unit

private def parent : Proc :=
  ⟨.live .fresh, (.settled,.settled), [
    (.live .fresh, .fork () 1 2 1 2),
    (.settled, .ret true), (.settled, .ret false)]⟩

private def worker : Proc :=
  ⟨.live .fresh, (.settled,.settled), [
    (.live .fresh, .call () 3 1 2),
    (.settled, .ret true), (.settled, .ret false)]⟩

private def sibling : Proc := ⟨.empty, (.empty,.empty), [(.empty, .ret true)]⟩

/-- Cancellation before the attempt abandons a fresh transaction. After a
    lost reply, cancellation calls recovery and returns failure even if the
    remote side actually committed. Either return must carry a receipt. -/
private def settle : Proc :=
  ⟨.live .fresh, (.settled,.settled), [
    (.live .fresh, .prim .poll 1 6),
    (.live .fresh, .prim (.invoke .submit) 2 3),
    (.live .committed, .prim (.finish .applied) 8 8),
    (.live .uncertain, .prim .poll 4 5),
    (.live .uncertain, .call () 4 8 9),
    (.live .uncertain, .call () 4 9 9),
    (.live .fresh, .prim (.invoke .abandon) 7 7),
    (.live .abandoned, .prim (.finish .unapplied) 9 9),
    (.settled, .ret true), (.settled, .ret false)]⟩

/-- The environment can recurse before consulting the remote side. A missing
    reply at the query stutters with all saved frames intact. -/
private def recovery : Proc :=
  ⟨.live .uncertain, (.settled,.settled), [
    (.live .uncertain, .branch 1 6),
    (.live .uncertain, .prim (.invoke .reconcile) 2 3),
    (.live .committed, .prim (.finish .applied) 5 5),
    (.live .fresh, .prim (.invoke .abandon) 4 4),
    (.live .abandoned, .prim (.finish .unapplied) 7 7),
    (.settled, .ret true),
    (.live .uncertain, .call () 4 5 7),
    (.settled, .ret false)]⟩

def client : Program := [parent,worker,sibling,settle,recovery]

private def blind : Program :=
  let again : Ty × Language.Instr Op Unit := (.live .uncertain, .prim (.invoke .submit) 2 3)
  client.set 4 {recovery with blocks := recovery.blocks.set 1 again}

example : Language.check rules client = true := rfl
example : Language.check rules blind = false := rfl

private def rootTurn : Language.Turn Event := {env := {}}
private def left : Language.Turn Event := {rootTurn with path := [true]}
private def right : Language.Turn Event := {rootTurn with path := [false]}
private def cancelled : Language.Turn Event := {left with env := { cancel := true }}
private def reply (delivered ack : Bool) : Language.Turn Event :=
  {left with env := { network := some ⟨delivered, ack⟩ }}
private def run (p : Program) (ts : List (Language.Turn Event)) :=
  Language.run runtime (Language.erase p) (.active 0 0 (some 17)) {} ts

-- Parent forks, the right sibling returns, the left calls settle, which
-- submits. Losing the acknowledgment sends the left child into recovery.
private def lost (delivered : Bool) :=
  [rootTurn, right, left, left, reply delivered false, cancelled, left]

-- Recurse once, enter the inner reconcile block, then receive no reply.
private def pending (delivered : Bool) :=
  lost delivered ++ [{left with branch := false}, left, left]

private def cursor : Language.Machine Local Unit → Option (Nat × Nat)
  | .active proc pc _ => some (proc,pc)
  | .calling _ _ _ _ _ m | .joining _ _ _ _ m _ => cursor m
  | .returned _ _ => none

private def snapshot (ts : List (Language.Turn Event)) :=
  (run client ts).map fun (m,g) => (cursor m, handles m, g.applied, g.receipts)

example : runtime.prim (.invoke .reconcile) (some 17) g {} = some .wait := rfl
example : snapshot (pending true) = some (some (4,1), [17], 1, []) := rfl
example : snapshot (pending true ++ [left]) = some (some (4,1), [17], 1, []) := rfl

private def finishTrace (delivered : Bool) :=
  pending delivered ++ [left, reply true true] ++ List.replicate 14 (reply false false) ++
    [rootTurn,rootTurn]

private def observe (p : Program) (ts : List (Language.Turn Event)) :=
  (run p ts).map fun (m,g) => (m.result?.map Prod.fst, handles m, g.applied, g.receipts)

-- Same schedule and outcome of the process; external application count is
-- the observable that distinguishes a definitive query from a blind retry.
example : observe client (finishTrace true) =
    some (some false, [], 1, [⟨17, .finish⟩]) := rfl
example : observe blind (finishTrace true) =
    some (some false, [], 2, [⟨17, .finish⟩]) := rfl
example : observe client (finishTrace false) =
    some (some false, [], 0, [⟨17, .abort⟩]) := rfl

private def ack := [rootTurn,right,left,left,reply true true] ++ List.replicate 7 left ++
  [rootTurn, rootTurn]
example : observe client ack = some (some true, [], 1, [⟨17, .finish⟩]) := rfl

end Examples

end Colang.ProtocolLibrary
