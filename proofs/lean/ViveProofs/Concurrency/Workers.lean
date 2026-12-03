-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Separation

/-! VC-008. A single Reference scheduler step can change several bytes.
This module identifies one active worker responsible for the whole edit
and states what every sibling retains across that step. -/

namespace ViveProofs.Concurrency

open Vive Core Reference Interleaving Interleaving.Hosted
open Scheduler (Activation Task World)

/-- Observe the storage of a region that already backed a valid view at
entry. The two observations can be arbitrarily late in the schedule. -/
def Changed (original m n : Memory) (v : ByteView) (pos : Nat) : Prop :=
  valid original v ∧ n.regions[v.region]!.data[pos]? ≠ m.regions[v.region]!.data[pos]?

/-- Every view captured by a peer is protected when its bytes are disjoint
from the selected subtree's write grant. Quantifying over grants lets the
caller use the exact arguments it supplied before parking its frame. -/
def RetainsWindows (p : Checked) (original m n : Memory) (selected : Task) : Prop :=
  ∀ worker args peer slots, Granted p.records original worker args selected →
    Nonoverlap p.records worker args peer slots →
    ∀ v, valid original v → ∀ pos, borrowed p.records peer slots v.region pos →
      n.regions[v.region]!.data[pos]? = m.regions[v.region]!.data[pos]?

/-- Follow the edit down the actual tree. Each fork keeps its parked
caller and the entire unselected subtree. `Workers` supplies the
grants and their nonoverlap for both sets of dispatch arguments. -/
inductive ScopedEdit (p : Checked) (original m n : Memory) (writer : Activation) :
    List Bool → Task → Task → Prop where
  | here : ScopedEdit p original m n writer [] (.active writer) next
  | left (peers : Workers p original (Isolated p.records) (.joining parked gate cut l r))
      (stable : RetainsWindows p original m n l)
      (child : ScopedEdit p original m n writer path l u) :
      ScopedEdit p original m n writer (false :: path)
        (.joining parked gate cut l r) (.joining parked gate cut u r)
  | right (peers : Workers p original (Isolated p.records) (.joining parked gate cut l r))
      (stable : RetainsWindows p original m n r)
      (child : ScopedEdit p original m n writer path r u) :
      ScopedEdit p original m n writer (true :: path)
        (.joining parked gate cut l r) (.joining parked gate cut l u)

theorem ScopedEdit.focused (edit : ScopedEdit p original m n writer path t u) :
    focus path t = some writer := by
  induction edit with
  | here => rfl
  | left _ _ _ ih | right _ _ _ ih => exact ih

/-- Other active workers keep their complete activations, including the
stack, program counter, bank and authority. -/
theorem ScopedEdit.peer (edit : ScopedEdit p original m n writer path t u)
    (other : branch ≠ path) (before : focus branch t = some a) : focus branch u = some a := by
  induction edit generalizing branch with
  | here =>
    cases branch with
    | nil => exact (other rfl).elim
    | cons side _ => cases side <;> contradiction
  | left _ _ _ ih | right _ _ _ ih =>
    cases branch with
    | nil => contradiction
    | cons side tail =>
      cases side <;> first | exact before | exact ih (fun same => other (by rw [same])) before

/-- The same instruction or provider response accounts for the entire
memory transition, regardless of how many bytes it changed. -/
def Originates (driver : Driver σ) (p : Checked) (policy : RunPolicy) (writer : Activation)
    (m n : Memory) (host next : σ) : Prop :=
  (∃ op yes no out, writer.frame.proc.code[writer.frame.pc]? = some (.step op yes no) ∧
     runOp policy writer.frame.slots m op = .ok out ∧ out.mem = n) ∨
  (∃ (request : Request p writer) (out : Effect), Receipt driver request m host out next ∧ out.mem = n)

private theorem atLeaf (e : Event driver p cfg policy (.active a) w host t v next)
    (safe : Control p names) (rights : permissions p names)
    (live : Visits source p names policy f input (.active a))
    (held : Captures p original (Isolated p.records) q args (.active a) w.memory)
    (changed : Changed original w.memory v.memory view pos) :
    Originates driver p policy a w.memory v.memory host next ∧
      ∀ x i, Changed original w.memory v.memory x i → offers p.records a.frame.proc a.frame.slots x.region i := by
  have responsible (x i) (h : Changed original w.memory v.memory x i) :
      offers p.records a.frame.proc a.frame.slots x.region i ∧
      Originates driver p policy a w.memory v.memory host next := by
    obtain ⟨path,b,atRoot,allowed,effect⟩ :=
      e.writer safe rights live (held.2.1 x h.1) (held.1 x h.1) h.2
    cases path with
    | cons side _ => cases side <;> contradiction
    | nil =>
      cases Option.some.inj atRoot
      exact ⟨allowed,effect.imp_left And.right⟩
  exact ⟨(responsible view pos changed).2,fun x i h => (responsible x i h).1⟩

private theorem startsActive (act : Action p policy m t u n) (changed : Changed original m n view pos) :
    ∃ a, t = Task.active a := by
  cases act <;> first | exact ⟨_,rfl⟩ | exact (changed.2 rfl).elim

private theorem retains (e : Event driver p cfg policy t w host u v next)
    (safe : Control p names) (rights : permissions p names)
    (live : Visits source p names policy f input t) (backed : BackedBy w.memory original) :
    RetainsWindows p original w.memory v.memory t :=
  fun _ _ _ _ grant apart _ known _ window => grant.protectsSibling e safe rights backed live apart known window

private theorem edited (e : Event driver p cfg policy t w host u v next)
    (safe : Control p names) (rights : permissions p names)
    (live : Visits source p names policy f input t)
    (held : Captures p original (Isolated p.records) q args t w.memory)
    (changed : Changed original w.memory v.memory view pos) :
    ∃ path a, ScopedEdit p original w.memory v.memory a path t u ∧
      Originates driver p policy a w.memory v.memory host next ∧
      ∀ x i, Changed original w.memory v.memory x i → offers p.records a.frame.proc a.frame.slots x.region i := by
  induction e generalizing f input q args with
  | ordinary step act =>
    obtain ⟨a,rfl⟩ := startsActive act changed
    exact ⟨[],a,.here,atLeaf (.ordinary step act) safe rights live held changed⟩
  | wait => exact (changed.2 rfl).elim
  | call reply => exact ⟨[],_,.here,atLeaf (cfg := cfg) (.call reply) safe rights live held changed⟩
  | left step ih =>
    cases live with | joining _ _ _ _ l _ =>
      cases held.2.2 with | fork _ _ _ _ _ _ _ lg _ ls _ =>
        obtain ⟨path,a,sub,origin,allowed⟩ := ih l ⟨held.1,lg,ls⟩ changed
        exact ⟨false :: path,a,.left held.2.2 (retains step safe rights l held.1) sub,origin,allowed⟩
  | right step ih =>
    cases live with | joining _ _ _ _ _ r =>
      cases held.2.2 with | fork _ _ _ _ _ _ _ _ rg _ rs =>
        obtain ⟨path,a,sub,origin,allowed⟩ := ih r ⟨held.1,rg,rs⟩ changed
        exact ⟨true :: path,a,.right held.2.2 (retains step safe rights r held.1) sub,origin,allowed⟩

/-- If any original byte changes on a step after any finite hosted
schedule, one active worker accounts for every original byte changed
on that step. For each byte, its path is exactly the path of the sole
active worker with write authority. All sibling captures are framed
by `ScopedEdit`. A native reply must honor the declared contract. -/
theorem workerIsolation {c : Hosted.Certificate source p name}
    (typed : FrameOccupancy.Composition.Inputs p.records c.proc.decl args)
    (rights : permissions p c.frame.names) (plan : Partitions p c.frame.names)
    (exclusive : ExclusiveArgs p.records c.proc args) (answers : Respondent p c.frame.names driver)
    (prefix_ : Hosted.run driver p cfg policy (Execution.start c.proc args banks) (w,host) ticks admit = .ok (t,v,state))
    (step : Hosted.step driver p cfg policy tick (v,state) t allow = .ok (u,z,next))
    (changed : Changed w.memory v.memory z.memory view pos) :
    ∃ path a, ScopedEdit p w.memory v.memory z.memory a path t u ∧
      Originates driver p policy a v.memory z.memory state next ∧
      ∀ x i, Changed w.memory v.memory z.memory x i →
        offers p.records c.proc args x.region i ∧
        ∀ other b, focus other t = some b → (offers p.records b.frame.proc b.frame.slots x.region i ↔ other = path) := by
  have live := (Hosted.prefixes typed answers prefix_).1
  have event := (live.step c.control answers step).2
  have held := separated typed rights plan exclusive answers prefix_
  obtain ⟨path,a,locality,origin,allowed⟩ := edited event c.control rights (live.visits c.control) held changed
  refine ⟨path,a,locality,origin,?_⟩
  intro x i diff
  have own := allowed x i diff
  have found := locality.focused
  refine ⟨held.2.1.focused diff.1 found own,fun other b seen => ⟨fun same => ?_,fun eq => ?_⟩⟩
  · exact held.2.2.exclusive diff.1 seen found same own
  · subst other
    cases Option.some.inj (seen.symm.trans found)
    exact own

end ViveProofs.Concurrency
