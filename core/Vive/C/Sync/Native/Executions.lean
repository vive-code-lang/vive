-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Native.Result
import Vive.C.Sync.Joined.Possible

/-! Relate decisions of the parsed private caller to admissible allocations and the launch reply. Every returned source journal is reproducible in the C interpreter with matching replies and the same final physical allocation table. Every completed C interpretation under those decisions satisfies the source protocol’s four-outcome specification. -/
namespace Vive.C.Sync.Native

open Atomic (Heap)
open Joined (Side Config)
open Scheduled (Note History)
open Callback.Workers (Program)
variable {h : Heap} {cfg : Config}

inductive Decision (h : Heap) where
  | denied
  | undone (token : UInt64) (free : h token = none)
  | accepted (keys : Keys) (free : Fresh h keys) (launch : Bool)

def Decision.nonNull : Decision h → Prop
  | .denied => True
  | .undone t _ => t ≠ 0
  | .accepted x _ _ => x.token ≠ 0 ∧ x.count ≠ 0

def Decision.choices : Decision h → Choices
  | .denied => allocations ⟨0,0⟩ false false
  | .undone k _ => allocations ⟨k,0⟩ true false
  | .accepted x _ _ => allocations x true true

def Decision.launch : Decision h → Bool
  | .accepted _ _ b => b
  | _ => false

def execute (p : Program) (n : Nat) (text sym : String) (d : Decision h) (ss : List Side) :=
  run p n text sym d.choices d.launch ss h

variable {p : Program} (pl : Plan p sym cfg seed) (lib : Atomic.Checked text)
  (budget : bound p ≤ n) (enabled : cfg.active seed)
include pl lib budget enabled

theorem Plan.witness (possible : Joined.Possible cfg seed h xs v) :
    ∃ (d : Decision h) (ss : List Side), d.nonNull ∧ execute p n text sym d ss = some (answer v xs h) := by
  obtain ⟨r,alloc⟩ := possible
  cases r with
  | denied => exact ⟨.denied,[],True.intro,pl.failed lib budget _ false⟩
  | @undone id => exact ⟨.undone id alloc.1.1,[],alloc.1.2,pl.undone (x := ⟨id,0⟩) lib budget alloc.1.1⟩
  | @refused t k diff =>
    let free : Fresh h ⟨t,k⟩ := ⟨alloc.1.1,alloc.2.1,diff⟩
    exact ⟨.accepted _ free false,[],⟨alloc.1.2,alloc.2.2⟩,pl.declined lib budget free⟩
  | @launched t k events diff ordered =>
    let x := Keys.mk t k
    let free : Fresh h x := ⟨alloc.1.1,alloc.2.1,diff⟩
    obtain ⟨ss,ok,trace_⟩ := ordered.choices
    refine ⟨.accepted x free true,ss,⟨alloc.1.2,alloc.2.2⟩,?_⟩
    rw [←trace_]
    exact pl.completes lib budget free enabled (Joined.covers_iff.mpr ok)

theorem Plan.realizes (r : Joined.Result cfg seed xs v) (hist : History text h xs k) :
    ∃ (d : Decision h) (ss : List Side), execute p n text sym d ss = some (answer v xs h) := by
  obtain ⟨d,ss,_,ok⟩ := pl.witness lib budget enabled (r.possible lib hist)
  exact ⟨d,ss,ok⟩

theorem Plan.observed {d : Decision h} (ok : execute p n text sym d ss = some out) :
    ∃ v, Joined.Result cfg seed out.history v ∧ out = answer v out.history h ∧ (d.nonNull → Joined.allocated h out.history) := by
  unfold execute at ok
  cases d with
  | denied =>
    simp only [Decision.choices,Decision.launch,pl.failed lib budget,Option.some.injEq] at ok
    subst out
    exact ⟨none,.denied,rfl,fun _ => ⟨True.intro,True.intro⟩⟩
  | undone t free =>
    simp only [Decision.choices,Decision.launch,pl.undone (x := ⟨t,0⟩) lib budget free,Option.some.injEq] at ok
    subst out
    exact ⟨none,.undone,rfl,fun pos => ⟨⟨free,pos⟩,True.intro⟩⟩
  | accepted x free b =>
    cases b with
    | false =>
      simp only [Decision.choices,Decision.launch,pl.declined lib budget free,Option.some.injEq] at ok
      subst out
      exact ⟨_,.refused free.different,rfl,fun pos => ⟨⟨free.token,pos.1⟩,free.count,pos.2⟩⟩
    | true =>
      simp only [Decision.choices,Decision.launch,pl.launched lib budget free enabled] at ok
      split at ok <;> try contradiction
      rename_i done_
      cases Option.some.inj ok
      exact ⟨_,.launched free.different (Joined.traces (x.pair cfg) seed done_),rfl,
        fun pos => ⟨⟨free.token,pos.1⟩,free.count,pos.2⟩⟩

theorem Plan.returns {d : Decision h} (ok : execute p n text sym d ss = some out) :
    ∃ v, Joined.Result cfg seed out.history v ∧ out = answer v out.history h := by
  obtain ⟨v,r,e,_⟩ := pl.observed lib budget enabled ok
  exact ⟨v,r,e⟩

theorem Plan.terminates (d : Decision h) (ticks : Nat → Side) (fair : Joined.Fair ticks) (now : Nat) :
    ∃ k out, execute p n text sym d (Joined.selection ticks now k) = some out := by
  cases d with
  | denied => exact ⟨0,_,pl.failed lib budget _ false⟩
  | undone t free => exact ⟨0,_,pl.undone (x := ⟨t,0⟩) lib budget free⟩
  | accepted x free b =>
    cases b with
    | false => exact ⟨0,_,pl.declined lib budget free⟩
    | true =>
      obtain ⟨k,eq⟩ := pl.fair lib budget free enabled ticks fair now
      exact ⟨k,_,eq⟩

end Vive.C.Sync.Native
