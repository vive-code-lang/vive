-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Serial
import Vive.Core.Reference.OctetLifetime.Callbacks

namespace Vive.Core.Reference.ByteOrigin
open FrameOccupancy.Composition (Inputs layout)
open Interleaving
open Interleaving.Hosted (SameSlots)
open Provider (Invocations Boundary)
variable {p : Checked} {q handler : CheckedProc} {oracle inner : Provider.Oracle σ} {args last : Slots}

/-- A callback receiver either keeps its loan identity throughout
    the invocation or holds a value free of byte descriptors. -/
def receiver (p : Checked) (q : CheckedProc) := q.decl.callback.isNone || q.decl.args[0]?.any fun s =>
  Provider.loan s || (detached p.records (layout p.records s.ty) && !Schedule.descriptor q 0)

private theorem outside (input : Inputs p.records q.decl last) (slot : q.decl.args[0]? = some s)
    (shape : detached p.records (layout p.records s.ty)) (read : Present last[0]! v) : False := by
  obtain ⟨x, seen, contains⟩ := read
  have live := input.present 0 s slot
  rw [←CallInventory.value_eq_join, seen] at live
  obtain ⟨_, got, typed⟩ := input.stored 0 s slot live.symm
  cases Option.some.inj (got.symm.trans seen)
  exact excludes typed shape contains

private theorem retained (calls : Invocations p policy inner q.decl handler args m host trace last n final)
    (cb : Provider.Callback p q.decl handler) (can : receiver p q)
    (before : Inputs p.records q.decl args) (incoming : Provider.Incoming p.records q.decl args last) (i : Nat) :
    last[i]? = args[i]? ∨ (Schedule.descriptor q i = false ∧ ∀ v, ¬ Present last[i]! v) := by
  by_cases zero : i ≠ 0
  · exact .inl (OctetLifetime.others calls i zero)
  have : i = 0 := by omega
  subst i
  cases slot : q.decl.args[0]? with
  | none => simp [receiver, cb.target, slot] at can
  | some s =>
    simp only [receiver, cb.target, Option.isNone_some, Bool.false_or, slot, Option.any_some,
      Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at can
    rcases can with loan | ⟨free, no⟩
    · left
      have b := (List.getElem?_eq_some_iff.mp slot).1
      have a : 0 < args.size := by rwa [before.arity]
      have l : 0 < last.size := by rwa [incoming.typed.arity]
      have eq := incoming.loans 0 s slot loan
      rw [getElem!_pos args 0 a, getElem!_pos last 0 l] at eq
      rw [getElem?_pos args 0 a, getElem?_pos last 0 l, eq]
    · exact .inr ⟨no, fun _ hit => outside incoming.typed slot free hit⟩

/-- A reentrant driver preserves extents after the last callback
    returns and publishes only values assigned by its status. -/
theorem Plan.callback [Measure] (plan : Plan p) (resolved : p.findProc? name = some q) (leaf : q.decl.nativeLeaf = some sym)
    (safe : receiver p q) (input : Inputs p.records q.decl args) (boundary : Boundary src p q.decl)
    (nested : OctetLifetime.Replies p inner) (reply : boundary.reply policy inner args m host out final) :
    Answer p q args m out := by
  unfold Boundary.reply at reply
  split at reply
  · exact plan.answer resolved leaf input.arity reply
  · rename_i h cb cert _
    obtain ⟨_, last, _, calls, written, pub⟩ := reply
    have incoming := calls.typed cb (Provider.responds cert cb.found nested.supplies) (.start input)
    have hold := retained calls cb safe input incoming
    have same : SameSlots q args last := by
      intro i keep
      rcases hold i with equal | ⟨no, _⟩
      · exact equal
      · rw [no] at keep; contradiction
    have returned := (plan.octets.body resolved).native leaf incoming.typed.arity pub
    refine ⟨⟨same.trans returned, OctetLifetime.callbacks calls plan.octets cert cb.found nested⟩, ?_⟩
    rw [pub]
    apply (plan.borrow.body resolved).published leaf written
    intro i v _ seen
    rcases hold i with equal | ⟨_, absent⟩
    · simpa only [CallInventory.value_eq_join, equal] using seen
    · exact (absent v seen).elim

def receivers (p : Checked) := p.procs.all (receiver p)

/-- Discharge the complete serial reply obligation from actual
    invocations of typed handlers in their own provider environment.
    The receiver criterion can be checked on the selected graph. -/
theorem Replies.boundary [Measure] (plan : Plan p) (safe : receivers p) (nested : OctetLifetime.Replies p inner)
    (host : ∀ name q leaf, Machine.findProc p name = .ok q → q.decl.nativeLeaf = some leaf →
      ∀ args m state out next, Inputs p.records q.decl args → oracle leaf args m state out next →
        ∃ b : Boundary src p q.decl, b.reply policy inner args m state out next) : Replies p oracle := by
  intro name q leaf found native args m state out next input ran
  obtain ⟨boundary, reply⟩ := host name q leaf found native args m state out next input ran
  have resolved := Interleaving.Hosted.found found
  have receiver := List.all_eq_true.mp safe q (List.mem_of_find?_eq_some (Checked.findProc?_eq p name ▸ resolved))
  exact ⟨boundary.supply reply nested.supplies, plan.callback resolved native receiver input boundary nested reply⟩

theorem Replies.octets [Measure] (host : Replies p oracle) : OctetLifetime.Replies p oracle := by
  intro name q leaf found native args m state out final input ran
  obtain ⟨typed, all, _⟩ := host name q leaf found native args m state out final input ran
  exact ⟨typed, all⟩

/-- A callback may receive descriptors into the driver's existing
    inputs. Each interval supplied in the tail fits a particular
    enclosing descriptor, including for empty or nested windows. -/
def BorrowedTail (driver tail : Slots) (a b : Nat → Nat := fun _ => 1) :=
  ∀ (i : Nat) v, Present tail[i]! v → ∃ j : Nat, Derived driver[j]! (extent v (b (i+1))) (a j)

private theorem sameReceiver [Measure] (cb : Provider.Callback p q.decl handler) :
    stride p q 0 = stride p handler 0 := by
  obtain ⟨_, _, parent, current, ty, _⟩ := Foreign.callback_context cb.checked
  simp only [List.zip_nil_right, Disposal.subst_empty] at ty
  simp only [stride, Hosted.width, formalSlot current, formalSlot parent, ty]

theorem Backing.delegate (init : Backing p args m a) (tail : BorrowedTail args offered a b) (receiver : a 0 = b 0) :
    Backing p (Provider.callbackArgs args offered) m b := by
  refine ⟨?_, init.literals⟩
  intro i v hit
  cases i with
  | zero =>
    rw [←receiver]
    apply init.args 0 v
    simpa [Provider.callbackArgs, CallInventory.value_eq_join, Array.getElem?_append] using hit
  | succ i =>
    have fromTail : Present offered[i]! v := by
      simpa [Provider.callbackArgs, CallInventory.value_eq_join, Array.getElem?_append] using hit
    obtain ⟨j, w, source, sub⟩ := tail i v fromTail
    exact sub.backed (init.args j w source)

theorem Backing.callback (init : Backing p args m) (tail : BorrowedTail args offered) :
    Backing p (Provider.callbackArgs args offered) m := init.delegate tail rfl

/-- The boundary preceding an arbitrary invocation may already
    include any number of ordinary callback returns and driver edits. -/
theorem Plan.visited [Measure] (plan : Plan p) (cb : Provider.Callback p q.decl handler) (safe : receiver p q)
    (cert : FrameOccupancy.Composition.Certificate src p handler.decl.name hosted) (nested : OctetLifetime.Replies p inner)
    (input : Inputs p.records q.decl args) (init : Backing p args m (stride p q)) (packed : (OctetLifetime.store m).Packed)
    (previous : Invocations p policy inner q.decl handler args m host trace last n state) :
    Backing p last n (stride p q) ∧ (OctetLifetime.store n).Packed := by
  have incoming := previous.typed cb (Provider.responds cert cb.found nested.supplies) (.start input)
  have kept := OctetLifetime.callbacks previous plan.octets cert cb.found nested packed
  refine ⟨⟨?_, fun i data h => kept.valid.mpr (init.literals i data h)⟩, kept.packed packed⟩
  intro i v hit
  rcases retained previous cb safe input incoming i with same | ⟨_, absent⟩
  · apply kept.valid.mpr
    apply init.args i
    simpa only [CallInventory.value_eq_join, same] using hit
  · exact (absent v hit).elim

/-- All selected handler reads, including in a call that will refuse
    or fault, have backing when the driver supplies typed subranges.
    The preceding visits need only have returned normally. -/
theorem Plan.visitSpans [Measure] (plan : Plan p) (cb : Provider.Callback p q.decl handler) (safe : receiver p q)
    (cert : FrameOccupancy.Composition.Certificate src p handler.decl.name hosted) (nested : Replies p inner)
    (input : Inputs p.records q.decl args) (init : Backing p args m (stride p q)) (packed : (OctetLifetime.store m).Packed)
    (previous : Invocations p policy inner q.decl handler args m host trace last n state)
    (typed : Inputs p.records handler.decl (Provider.callbackArgs last tail)) (borrowed : BorrowedTail last tail (stride p q) (stride p handler))
    (ran : Provider.Prefix p policy inner handler (Provider.callbackArgs last tail) n state f ks mem next) : Spans p f mem := by
  obtain ⟨backing, ready⟩ := plan.visited cb safe cert nested.octets input init packed previous
  exact plan.spans cert cb.found typed (backing.delegate borrowed (sameReceiver cb)) ready nested ran

theorem Plan.visiting [Measure] (plan : Plan p) (cb : Provider.Callback p q.decl handler) (safe : receiver p q)
    (cert : FrameOccupancy.Composition.Certificate src p handler.decl.name hosted) (nested : Replies p inner)
    (input : Inputs p.records q.decl args) (init : Backing p args m (stride p q)) (packed : (OctetLifetime.store m).Packed)
    (previous : Invocations p policy inner q.decl handler args m host trace last n state)
    (typed : Inputs p.records handler.decl (Provider.callbackArgs last tail)) (borrowed : BorrowedTail last tail (stride p q) (stride p handler))
    (ran : Provider.Prefix p policy inner handler (Provider.callbackArgs last tail) n state f ks mem next) : Reads f mem :=
  (plan.visitSpans cb safe cert nested input init packed previous typed borrowed ran).reads

end Vive.Core.Reference.ByteOrigin
