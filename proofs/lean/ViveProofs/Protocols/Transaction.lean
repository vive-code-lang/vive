-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Model.Scheduler
import ViveProofs.Protocols.History

/-!
# Delivery and settlement in the linked service (VC-009 through VC-011)

A `Mark` records an externally delivered submit with its acknowledgment bit,
or a terminal instruction with its owner ID. The observer reads the selected
operation, the local handle and its input. The transcript can thus distinguish
a lost acknowledgment from an undelivered submit. Cancellation polls, attempts
without delivery, reconciliation and unrelated operations produce no mark.

Reconciliation in `Interface.Settlement.invoke` is authoritative. A negative
reply excludes future delivery of that attempt.
-/

namespace ViveProofs.Protocols

open Vive
open Vive.Language
open Vive.Interface.Settlement (Outcome)
open Vive.TaskProtocol.Transaction (terminal)
open Vive.ProtocolLibrary (Global)

inductive Mark where
  | delivered (ack : Bool)
  | settled (id : Nat) (outcome : Outcome)
  deriving Repr, DecidableEq

def observeTransaction : ProtocolLibrary.Op → ProtocolLibrary.Local → ProtocolLibrary.Event → Option Mark
  | .invoke .submit, some _, ⟨some ⟨true, ack⟩, _⟩ => some (.delivered ack)
  | .finish outcome, some id, _ => some (.settled id outcome)
  | _, _, _ => none

def observe : Standard.Op → Standard.Local → Standard.Event → Option Mark
  | .inr (.inr op), x, e => x.2.2.bind fun v => observeTransaction op v e.2.2
  | _, _, _ => none

/-- The possible transcript/store pairs, starting from an empty journal.
    Delivery can remain outstanding for arbitrarily many scheduler turns. -/
inductive Journal (id : Nat) : List Mark → Global → Prop where
  | pending : Journal id [] ⟨0, []⟩
  | delivered (ack) : Journal id [.delivered ack] ⟨1, []⟩
  | aborted : Journal id [.settled id .unapplied] ⟨0, [⟨id, .abort⟩]⟩
  | committed (ack) :
      Journal id [.delivered ack, .settled id .applied] ⟨1, [⟨id, .finish⟩]⟩

/-- Exact update from a raw operation, including effects of programs that
    would fail admission if they tried to repeat the delivery or settlement. -/
private def record (mark : Option Mark) (g : Global) : Global :=
  match mark with
  | none => g
  | some (.delivered _) => {g with applied := g.applied + 1}
  | some (.settled id r) => {g with receipts := ⟨id, terminal r⟩ :: g.receipts}

private theorem advance {id} {seen : List Mark} {before after : Global} {mark : Option Mark}
    (ok : Journal id seen before) (change : after = record mark before)
    (safe : ProtocolLibrary.World id after) : Journal id (seen ++ mark.toList) after := by
  subst after
  cases mark with
  | none => simpa [record] using ok
  | some event =>
    cases event with
    | delivered ack =>
      cases ok with
      | pending => exact .delivered ack
      | delivered | committed => simp [ProtocolLibrary.World, record] at safe
      | aborted =>
        obtain ⟨_, empty | ⟨r, h, post⟩⟩ := safe
        · cases empty
        · cases r <;> simp [record, terminal, Interface.Settlement.post] at h post
    | settled i r =>
      obtain ⟨_, empty | ⟨s, h, post⟩⟩ := safe
      · cases empty
      · cases ok <;> cases r <;> cases s <;>
          simp [record, terminal, Interface.Settlement.post] at h post
        · subst i; exact .aborted
        · subst i; exact .committed _

private def after (g : G) : Effect X G → G
  | .wait => g
  | .next _ _ h => h

private theorem transaction_record {op x g e result}
    (ran : ProtocolLibrary.effect op x g e = some result) :
    after g result = record (observeTransaction op x e) g := by
  cases op with
  | poll => cases ran; rfl
  | finish outcome =>
    cases x with
    | none => cases ran
    | some id => cases ran; rfl
  | invoke action =>
    cases x with
    | none => cases ran
    | some id =>
      obtain ⟨net, cancel⟩ := e
      cases net with
      | none => cases ran; cases action <;> rfl
      | some n =>
        obtain ⟨delivery, ack⟩ := n
        cases action <;> cases delivery <;> cases ran <;> rfl

private theorem primitive_record {op x g e result}
    (ran : (Standard.runtime 1 Standard.ticket).prim op x g e = some result) :
    (after g result).2.2 = record (observe op x e) g.2.2 := by
  obtain ⟨base, pub, tx⟩ := x
  obtain ⟨s, a, global⟩ := g
  obtain ⟨input, poll, event⟩ := e
  cases op with
  | inl op =>
    obtain ⟨first, _, rfl⟩ := Option.map_eq_some'.mp ran
    cases first <;> rfl
  | inr op =>
    obtain ⟨ext, he, rfl⟩ := Option.map_eq_some'.mp ran
    cases op with
    | inl op =>
      obtain ⟨first, _, rfl⟩ := Option.map_eq_some'.mp he
      cases first <;> rfl
    | inr op =>
      obtain ⟨second, hs, rfl⟩ := Option.map_eq_some'.mp he
      cases tx with
      | none => cases hs
      | some localId =>
        obtain ⟨raw, hr, rfl⟩ := Option.map_eq_some'.mp hs
        have h := transaction_record hr
        cases raw <;> exact h

abbrev runtime := Standard.runtime 1 Standard.ticket

private theorem records : History.Records runtime observe
    (fun event g h => h.2.2 = record event g.2.2) where
  silent _ := rfl
  wait h := primitive_record h
  next h := primitive_record h

theorem Journal.wait {id : Nat} (h : Journal id marks g.2.2)
    (ran : runtime.prim op x g e = some .wait) (valid : ProtocolLibrary.World id g.2.2) :
    Journal id (marks ++ (observe op x e).toList) g.2.2 :=
  advance h (records.wait ran) valid

theorem Journal.next {id : Nat} (h : Journal id marks g.2.2)
    (ran : runtime.prim op x g e = some (.next arm y v)) (valid : ProtocolLibrary.World id v.2.2) :
    Journal id (marks ++ (observe op x e).toList) v.2.2 :=
  advance h (records.next ran) valid

private def live (x : Standard.Local) : List Nat := (x.2.2.getD none).toList

/-- IDs held anywhere in the linked machine, including a parked call frame
    and a returned child still waiting for its sibling at a join. -/
def handles : Machine Standard.Local Standard.Cut → List Nat
  | .active _ _ x | .returned _ x => live x
  | .calling _ _ _ _ frame child => handles child ++ live frame
  | .joining _ _ _ _ l r => handles l ++ handles r

private def accounts (id : Nat) (d : Option Bool) (owners : List Nat) (g : Global) : Prop :=
  if d = some true then owners ++ g.receipts.map Resource.Receipt.id = [id] else owners = []

variable {id : Nat}

private theorem local_accounts {x : Standard.Local}
    (fit : Frame.Rep (ProtocolLibrary.model id) g d t x.2.2) :
    accounts id d (live x) g := by
  unfold live
  generalize x.2.2 = v at fit ⊢
  cases fit with
  | empty => rfl
  | @held d t x h =>
    cases t with
    | empty => obtain ⟨rfl,rfl⟩ := h; rfl
    | live p => obtain ⟨rfl,rfl,he,_⟩ := h; simp [accounts, he]
    | settled => obtain ⟨rfl,rfl,_,he,_⟩ := h; simp [accounts, he]

private theorem merge_accounts
    (cut : Frame.Family (ProtocolLibrary.model id) k d dl dr)
    (l : accounts id dl left g) (r : accounts id dr right g) :
    accounts id d (left ++ right) g := by
  cases cut with
  | left | empty =>
    have he : right = [] := r
    simpa only [he, List.append_nil] using l
  | right =>
    have he : left = [] := l
    simpa only [he, List.nil_append] using r
  | inner pair =>
    obtain ⟨rfl,rfl⟩ := pair
    have he : right = [] := r
    simpa only [he, List.append_nil] using l

private theorem tree_accounts
    (h : Typed Standard.rules (Standard.model 1 Standard.ticket id) p d g outs s) :
    accounts id d.2.2 (handles s) g.2.2 := by
  induction h with
  | active _ _ rep | returned rep => exact local_accounts rep.2.2
  | weaken _ _ ih => exact ih
  | calling _ cut saved _ _ child => exact merge_accounts cut.2.2 child (local_accounts saved.2.2)
  | joining _ cut _ _ _ left right => exact merge_accounts cut.2.2 left right

open Vive.Model.Scheduler (Checked Executable)

variable {p : Checked}

abbrev start (e : Executable p) (id : Nat) : Machine Standard.Local Standard.Cut :=
  .active e.mainId 0 (e.initial id)

def transcript (e : Executable p) (id : Nat) (ts : List (Turn Standard.Event)) : List Mark :=
  History.events runtime observe p.image (start e id) e.shared ts

/-- The only complete transcripts of a granted transaction. -/
def Complete (id : Nat) (marks : List Mark) : Prop :=
  marks = [.settled id .unapplied] ∨ ∃ ack, marks = [.delivered ack, .settled id .applied]

theorem Journal.complete {g : Global} (h : Journal id marks g)
    (settled : ProtocolLibrary.Settled id g) : Complete id marks := by
  obtain ⟨_, receipt, _⟩ := settled
  cases h with
  | pending | delivered => cases receipt
  | aborted => exact Or.inl rfl
  | committed ack => exact Or.inr ⟨ack, rfl⟩

theorem Journal.empty (h : Journal id marks g) (eq : g = {}) : marks = [] := by
  cases h <;> cases eq
  rfl

/-- State and observation obligations at any point, even while no task can
    advance. On a return, a granted transaction has a terminal observation. -/
structure Snapshot (granted : Bool) (id : Nat) (marks : List Mark)
    (s : Machine Standard.Local Standard.Cut) (g : Global) : Prop where
  journal : Journal id marks g
  custody : handles s ++ g.receipts.map Resource.Receipt.id = if granted then [id] else []
  absent : granted = false → marks = []
  terminal : ∀ b x, s.result? = some (b,x) → granted = true → Complete id marks

/-- Each finite schedule of a linked executable respects the transaction
    specification. The checked image can include system, channel and
    publication instructions as well as transactions. -/
theorem transaction_history (e : Executable p) (id : Nat) (ts : List (Turn Standard.Event)) :
    ∃ s g, run runtime p.image (start e id) e.shared ts = some (s,g) ∧
      Snapshot e.grants.transaction id (transcript e id ts) s g.2.2 := by
  let law := Standard.laws 1 Standard.ticket id
  obtain ⟨initial,world⟩ := e.initial_typed id
  obtain ⟨s,g,ran,tree,_⟩ := prefixes law p.admitted initial world ts
  have journal : Journal id (transcript e id ts) g.2.2 :=
    records.invariant law p.admitted initial world (P := fun seen g => Journal id seen g.2.2)
      .pending (fun ok step good => advance ok step good.2.2) ran
  have owned := tree_accounts tree
  have absent (h : e.grants.transaction = false) : g.2.2 = {} :=
    ((Vive.Model.Scheduler.absent_unchanged e id ran).transaction h).symm
  refine ⟨s,g,ran,journal,?_,fun h => journal.empty (absent h),?_⟩
  · cases grant : e.grants.transaction <;>
      simp [accounts, Runtime.Service.Grants.territory, Runtime.Service.granted, grant] at owned
    · simp [owned, absent grant]
    · exact owned
  · intro b x out grant
    have rep := (tree.result law out).2.2
    have closed := (e.terminal b).2.2.2
    rw [closed] at rep
    change Frame.Rep (ProtocolLibrary.model id) _ (Runtime.Service.granted e.grants.transaction true)
      (Runtime.Service.granted e.grants.transaction .settled) x.2.2 at rep
    simp only [grant, Runtime.Service.granted, ↓reduceIte] at rep
    generalize x.2.2 = v at rep
    cases rep with
    | held fit => exact journal.complete fit.2.2

theorem Journal.after_loss (h : Journal id marks g) (mem : Mark.delivered false ∈ marks)
    (done_ : Complete id marks) :
    marks = [.delivered false, .settled id .applied] ∧ g = ⟨1,[⟨id,.finish⟩]⟩ := by
  cases h <;> simp_all [Complete]

private theorem transcript_mem (e : Executable p) {mark : Mark}
    (seen : mark ∈ transcript e id xs) (ys : List (Turn Standard.Event)) :
    mark ∈ transcript e id (xs ++ ys) := by
  obtain ⟨s,g,ran,_⟩ := transaction_history e id xs
  unfold transcript
  rw [History.events_append ran]
  exact List.mem_append_left _ seen

/-- After delivery without acknowledgment, either exit on any continuation
    (including cancellation) settles that delivery as applied. -/
theorem returned_after_lost_ack (e : Executable p)
    (lost : Mark.delivered false ∈ transcript e id xs)
    (ran : run runtime p.image (start e id) e.shared (xs ++ ys) = some (s,g))
    (returned : s.result? = some (b,x)) :
    transcript e id (xs ++ ys) = [.delivered false, .settled id .applied] ∧
      g.2.2 = ⟨1, [⟨id, .finish⟩]⟩ := by
  obtain ⟨_,_,same,view⟩ := transaction_history e id (xs ++ ys)
  rw [ran] at same
  cases same
  have mem := transcript_mem e lost ys
  have granted : e.grants.transaction = true := by
    cases h : e.grants.transaction with
    | false => simp [view.absent h] at mem
    | true => rfl
  exact view.journal.after_loss mem (view.terminal b x returned granted)

end ViveProofs.Protocols
