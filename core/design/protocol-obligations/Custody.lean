import Vive.System
import Vive.Link
import Vive.Frame
import Vive.ProtocolLibrary

/-! A bounded design probe. One already acquired protocol instance is carried
with two private backing fields, an owner followed by a word. A holder can
transfer that entire prefix, leave it with its caller, or hand disjoint rows to
a worker. Protocol actions are a supplied package with an independent model.
The library must justify which phases permit backing disposal and how the
physical rows represent the host handle. Source declarations and OS adapters
are outside this model. -/
namespace Vive.PendingFrameProbe

open Language

abbrev Ctx (P : Type) := System.Ctx × Option P
abbrev Op (A : Type) := Sum System.Op A
abbrev Cut (K : Type) := Nat × Frame.Cut K
abbrev Code (P A K : Type) := Program (Ctx P) (Op A) (Cut K)
abbrev Procedure (P A K : Type) := Proc (Ctx P) (Op A) (Cut K)

def backed (rows : System.Ctx) : Bool :=
  rows[0]? == some .owner && rows[1]? == some .word

private def physicalOK (terminal : P → Bool) (op : Op A) (t : Ctx P) : Bool :=
  match op with
  | .inl _ => t.2.all terminal
  | .inr _ => backed t.1

/-- In this probe backing storage is always at offsets 0 and 1 in the holder.
While the ticket is nonterminal, a left transfer must cover both fields and a
right transfer must start at offset zero. Disjoint work goes in another slice.
Inner protocol splits are excluded even if the supplied package defines them. -/
private def routeOK (terminal : P → Bool) (k : Cut K) (t : Ctx P) : Bool :=
  match k.2 with
  | .inner _ => false
  | .left => t.2.all terminal || (backed t.1 && decide (2 ≤ k.1))
  | .right => t.2.all terminal || (backed t.1 && k.1 == 0)

/-- A terminal ticket may become live again according to its library rules.
Recheck the location of the backing prefix when the child returns. -/
private def joinOK (terminal : P → Bool) (k : Cut K) (l r : Ctx P) : Bool :=
  match k.2 with
  | .inner _ => false
  | .left => l.2.all terminal || (backed l.1 && decide (2 ≤ k.1))
  | .right => r.2.all terminal || (backed r.1 && k.1 == 0)

/-- The only change to the common checker is a restriction on the already
linked primitive steps and cuts. A protected holder cannot mutate its own
fields with a raw heap instruction. This conservative probe also excludes raw
operations on other rows until they are split off. -/
def rules (r : Rules P A K) (terminal : P → Bool) : Rules (Ctx P) (Op A) (Cut K) :=
  let base := Link.rules System.rules (Frame.rules r)
  { base with
    prim := fun op t => if physicalOK terminal op t then base.prim op t else none
    split := fun k t => if routeOK terminal k t then base.split k t else none
    join := fun k l v => if joinOK terminal k l v then base.join k l v else none }

def runtime (rt : Runtime X A K E G) := Link.runtime System.runtime (Frame.runtime rt)
def model (m : Model D P X K G) := Link.model System.model (Frame.model m)

/-- The primitive, split and join guards narrow the existing linked rules.
They share the linked runtime and its model. -/
theorem laws {r : Rules P A K} {rt : Runtime X A K E G} {m : Model D P X K G}
    (certified : Laws r rt m) (terminal : P → Bool) :
    Laws (rules r terminal) (runtime rt) (model m) := by
  let base := Link.laws System.laws (Frame.laws certified)
  exact {
    widen := base.widen, refl := base.refl, stable := base.stable,
    descend := base.descend, left := base.left, right := base.right,
    primitive := by
      intro op t outs d x g e accepted repr world
      change (if physicalOK terminal op t then _ else none) = some outs at accepted
      split at accepted
      · exact base.primitive accepted repr world
      · contradiction
    partition := by
      intro k d t l v x g accepted repr world
      change (if routeOK terminal k t then _ else none) = some (l, v) at accepted
      split at accepted
      · exact base.partition accepted repr world
      · contradiction
    recombine := by
      intro k d a b l v t x y g accepted family left right world
      change (if joinOK terminal k l v then _ else none) = some t at accepted
      split at accepted
      · exact base.recombine accepted family left right world
      · contradiction }

/-- No ordinary heap operation (in particular cleanup or release) can consume
the storage of a pending instance in its holder's frame. -/
theorem protects_backing (r : Rules P A K) (terminal : P → Bool) (active : terminal q = false)
    (h : System.Ctx) (op : System.Op) :
    (rules r terminal).prim (.inl op) (h, some q) = none := by
  simp [rules, physicalOK, active]

/-- In a disjoint slice cleanup still destroys heap values, exactly as before.
It executes on raw rows, frames the other package's world, and needs no ticket. -/
theorem disjoint_cleanup (r : Rules P A K) (terminal : P → Bool) (h : System.Ctx) :
    (rules r terminal).prim (.inl .cleanup) (h, none) =
      some (some (h.map fun _ => .vacant, none), none) := rfl

theorem disjoint_cleanup_exec (rt : Runtime X A K E G) (x : System.State) (world : G) (ev : Bool × E) :
    (runtime rt).prim (.inl .cleanup) (x, none) ((), world) ev =
      some (.next true (x.map System.Row.kill, none) ((), world)) := by
  cases ev
  rfl

theorem split_keeps_backing (r : Rules P A K) (terminal : P → Bool) (active : terminal q = false)
    (admitted : (rules r terminal).split k (h, some q) = some sides) :
    backed h = true ∧ ((k.2 = .left ∧ 2 ≤ k.1) ∨ (k.2 = .right ∧ k.1 = 0)) := by
  change (if routeOK terminal k (h, some q) then _ else none) = some sides at admitted
  split at admitted
  · rename_i permitted
    obtain ⟨n, side⟩ := k
    cases side <;> simp_all [routeOK, active]
  · contradiction

theorem no_shifted_rejoin (r : Rules P A K) (terminal : P → Bool)
    (active : terminal q = false) (offset : n ≠ 0) (left right : System.Ctx) :
    (rules r terminal).join (n, .right) (left, none) (right, some q) = none := by
  simp [rules, joinOK, active, offset]

/-- Returns, calls and branch targets distinguish phases with identical
physical rows. An absent instance also has its own type. -/
theorem fits_phase {r : Rules P A K} {terminal : P → Bool}
    (exactPhase : ∀ a b, r.fits a b = true → a = b) {x y : Ctx P}
    (fits : (rules r terminal).fits x y = true) : x.2 = y.2 := by
  have h : (Frame.rules r).fits x.2 y.2 = true := (Bool.and_eq_true_iff.mp fits).2
  cases hx : x.2 <;> cases hy : y.2 <;> simp [hx, hy, Frame.rules] at h ⊢
  exact exactPhase _ _ h

theorem return_preserves_phase {r : Rules P A K} {terminal : P → Bool}
    (exactPhase : ∀ a b, r.fits a b = true → a = b) {p : Code P A K} {proc : Procedure P A K}
    (b : Bool) {h : System.Ctx}
    (admitted : checkBlock (rules r terminal) p proc (h, some q) (.ret b) = true) :
    (pick proc.exits b).2 = some q := (fits_phase exactPhase admitted).symm

/-- Any finite *actual* execution of any admitted CFG from an owned instance
must, if it returns, present that instance at the declared outcome phase.
The package supplies the meaning of that phase for this owner and world.
The checked CFG may include recursion, calls, pending siblings and forks. -/
theorem checked_return {r : Rules P A K} {rt : Runtime X A K E G} {m : Model D P X K G}
    (certified : Laws r rt m) {terminal : P → Bool} {p : Code P A K}
    (admitted : check (rules r terminal) p = true) (found : p[f]? = some proc)
    (initial : (model m).rep (banks, some owner) proc.entry x g)
    (world : (model m).world g) (schedule : List (Turn (Bool × E))) :
    ∃ t g', run (runtime rt) (erase p) (.active f 0 x) g schedule = some (t,g') ∧
      ∀ b y, t.result? = some (b,y) → ∃ q v,
        (pick proc.exits b).2 = some q ∧ y.2 = some v ∧ m.rep owner q v g'.2 := by
  obtain ⟨t,g',ran,_,_,exit⟩ := checked_run (laws certified terminal) admitted found initial world schedule
  refine ⟨t,g',ran,?_⟩
  intro b y finished
  have atExit : Frame.Rep m g'.2 (some owner) (pick proc.exits b).2 y.2 := (exit b y finished).2
  cases phase : (pick proc.exits b).2 <;> rw [phase] at atExit
  · cases atExit
  · cases held : y.2 <;> rw [held] at atExit
    · cases atExit
    · cases atExit with
      | held actual => exact ⟨_, _, rfl, rfl, actual⟩

namespace SettlementExample

open ProtocolLibrary (Ty)
private def terminal : Ty → Bool
  | .settled => true
  | _ => false
private def admitted := rules ProtocolLibrary.rules terminal
private abbrev P := Procedure Ty ProtocolLibrary.Op Unit
private abbrev Prog := Code Ty ProtocolLibrary.Op Unit
private def pending : Ty := .live .uncertain
private def back : System.Ctx := [.owner, .word]
private def whole : System.Ctx := back ++ [.owner]
private def held : System.Ctx := back ++ [.vacant]
private def vacants : System.Ctx := [.vacant, .vacant, .vacant]

/-- The fork transfers custody to the left child. The right child's cleanup
only touches its disjoint owner. A subsequent call settles the transaction on
success or returns it still pending on cancellation. Cleanup of the now
terminal backing happens in the parent only on success. -/
private def parent : P :=
  ⟨(whole, some pending), ((vacants, some .settled), (held, some pending)), [
    ((whole, some pending), .fork (2,.left) 1 2 1 1),
    ((held, some pending), .call (2,.left) 3 2 3),
    ((held, some .settled), .prim (.inl .cleanup) 4 4),
    ((held, some pending), .ret false),
    ((vacants, some .settled), .ret true)]⟩

private def carrier : P :=
  ⟨(back, some pending), ((back, some pending), (back, some pending)),
    [((back, some pending), .ret true)]⟩

private def clean : P :=
  ⟨([.owner], none), (([.vacant], none), ([.vacant], none)), [
    (([.owner], none), .prim (.inl .cleanup) 1 1), (([.vacant], none), .ret true)]⟩

private def resolve : P :=
  ⟨(back, some pending), ((back, some .settled), (back, some pending)), [
    ((back, some pending), .prim (.inr .poll) 1 4),
    ((back, some pending), .prim (.inr (.invoke .reconcile)) 2 3),
    ((back, some (.live .committed)), .prim (.inr (.finish .applied)) 6 6),
    ((back, some (.live .fresh)), .prim (.inr (.invoke .abandon)) 5 5),
    ((back, some pending), .ret false),
    ((back, some (.live .abandoned)), .prim (.inr (.finish .unapplied)) 6 6),
    ((back, some .settled), .ret true)]⟩

private def program : Prog := [parent, carrier, clean, resolve]
theorem program_checked : check admitted program = true := by decide

/-- Bypassing the settler fails at the physical instruction as well as at
a false signature claiming the instance disappeared or changed phase. -/
private def direct (phase : Option Ty) (ok : Bool) : P :=
  ⟨(back,some pending), ((back,phase),(back,phase)), [((back,some pending), .ret ok)]⟩

example (ok : Bool) : check admitted [direct none ok] = false := by cases ok <;> decide
example (ok : Bool) : check admitted [direct (some (.live .committed)) ok] = false := by cases ok <;> decide
example (ok : Bool) : check admitted [direct (some pending) ok] = true := by cases ok <;> decide
example : checkBlock admitted program parent (whole, some pending) (.fork (1,.left) 1 2 1 1) = false := by decide
example : checkBlock admitted program parent (whole, some pending) (.call (2,.right) 3 2 3) = false := by decide
/-- Both children have identical owner+word representations. Only the left
signature may require the transferred ticket. -/
private def twoHalves : P :=
  let t : Ctx Ty := (back ++ back, some pending)
  ⟨t, (t,t), [(t, .fork (2,.left) 1 2 1 1), (t, .ret true)]⟩

private def sibling (ticket : Option Ty) : P :=
  let t : Ctx Ty := (back,ticket)
  ⟨t, (t,t), [(t, .ret true)]⟩

example : check admitted [twoHalves,carrier,sibling none] = true := by decide
example : check admitted [twoHalves,carrier,sibling (some pending)] = false := by decide

/-- Changing just the declared exit phase leaves the raw instructions intact.
The routing cuts and terminal call stay in the executable graph. -/
theorem phase_erases (a b : Option Ty) (ok : Bool) : erase [direct a ok] = erase [direct b ok] := rfl

/-- A concrete already acquired attempt and an unrelated second allocation.
Both physical owners have issuer-local epoch zero, and neither has a prior
release. Bank one holds the protected word. -/
private def seedRows : System.State :=
  [⟨0, 1, .owner 0 #[37], [], []⟩, ⟨1, 0, .word 1, [], []⟩, ⟨2, 1, .owner 0 #[11], [], []⟩]
private def seedWorld : ProtocolLibrary.Global := {applied := 1}

theorem seed_valid :
    (model (ProtocolLibrary.model 17)).rep ([0,1,2], some true)
      parent.entry (seedRows, some (some 17)) ((),seedWorld) ∧ ProtocolLibrary.World 17 seedWorld := by
  refine ⟨⟨⟨rfl, List.Perm.refl _, by decide, ?_⟩,
    Frame.Rep.held ⟨rfl, rfl, rfl, Nat.le_refl 1⟩⟩, ⟨by decide, Or.inl rfl⟩⟩
  intro r member
  simp [seedRows] at member
  rcases member with rfl | rfl | rfl <;> exact List.Perm.refl _

private def observations (cancel : Bool) :
    Option (Bool × System.Ctx × List (List Nat) × Option (Option Nat) × List Resource.Receipt) := do
  let turn (path : List Bool) : Turn (Bool × ProtocolLibrary.Event) :=
    ⟨path, true, (true, ⟨some ⟨true,true⟩, cancel⟩)⟩
  let schedule := [turn [], turn [], turn [false], turn [false]] ++ List.replicate 13 (turn [])
  let (t,h) ← run (runtime ProtocolLibrary.runtime) (erase program)
    (.active 0 0 (seedRows, some (some 17))) ((),seedWorld) schedule
  let (ok,y) ← t.result?
  return (ok, System.shape y.1, y.1.map (·.receipts), y.2, h.2.receipts)

theorem normal_execution : observations false =
    some (true, [.vacant,.vacant,.vacant], [[0],[],[0]], some none, [⟨17,.finish⟩]) := by rfl
theorem cancellation_execution : observations true =
    some (false, [.owner,.word,.vacant], [[],[],[0]], some (some 17), []) := by rfl

/-- Instantiating the generic theorem with the existing, verified transaction
package links the terminal arm to its *modeled* receipt. On a cancelled
return the same id is still owned, and no terminal receipt was recorded. -/
theorem program_outcomes (id : Nat) {g : ProtocolLibrary.Global}
    (initial : (model (ProtocolLibrary.model id)).rep (banks, some true)
      parent.entry (rows, some (some id)) ((),g))
    (world : ProtocolLibrary.World id g) (schedule : List (Turn (Bool × ProtocolLibrary.Event))) :
    ∃ t h, run (runtime ProtocolLibrary.runtime) (erase program)
      (.active 0 0 (rows, some (some id))) ((),g) schedule = some (t,h) ∧
      ∀ b y, t.result? = some (b,y) →
        if b then y.2 = some none ∧ ProtocolLibrary.Settled id h.2
        else y.2 = some (some id) ∧ h.2.receipts = [] := by
  obtain ⟨t,h,ran,onExit⟩ := checked_return (f := 0) (proc := parent) (ProtocolLibrary.laws id)
    program_checked (by rfl) initial ⟨trivial,world⟩ schedule
  refine ⟨t,h,ran,?_⟩
  intro b y exit
  obtain ⟨q,v,phase,heldTicket,fit⟩ := onExit b y exit
  cases b
  · change some pending = some q at phase
    cases Option.some.inj phase
    exact ⟨heldTicket.trans (congrArg some fit.2.1), fit.2.2.1⟩
  · change some ProtocolLibrary.Ty.settled = some q at phase
    cases Option.some.inj phase
    exact ⟨heldTicket.trans (congrArg some fit.2.1), fit.2.2⟩

end SettlementExample
end Vive.PendingFrameProbe
