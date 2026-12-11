import Vive.Protocol.Transaction
import Vive.TaskProtocol

/-! One must-finish transaction passed by ownership through common-language
calls and forks. Its phase is an interface type. The erased local is just an
optional resource ID. The shared world records the external application
count and terminal receipts, so a lost acknowledgment remains observable. -/
namespace Vive.ProtocolLibrary

open Interface.Settlement (Action Outcome invoke)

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

end Vive.ProtocolLibrary
