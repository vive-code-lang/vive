-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Ordered.State
import ViveProofs.ABI.Mapped.Bodies.Ordered.Affine
import ViveProofs.ABI.Mapped.Bodies.Ordered.Traversal

/-! A loop cursor records the logical position at the start of a
lap. Its checked trajectory relates every comparison to the count.
Every admitted affine access lies inside the borrowed descriptor. -/
namespace ViveProofs.ABI.Mapped.Bodies.Ordered
open Vive.Core Native.MappedC.Bodies Native.MappedC.Bodies.Ordered
open Vive.C.Mapped
open Body (Cells Vars Space Span Gate Region Iteration Updates Branch Block)

structure Cursor where
  i : UInt64
  limit : UInt64
  lap : UInt64
  laps : UInt64
  start : UInt64

def Cursor.active (c : Cursor) := c.lap < c.laps
def Cursor.next (c : Cursor) (delta : UInt64) := {c with lap := c.lap+1, i := c.i+delta}

structure Balance (g : Gate) (c : Cursor) : Prop where
  visits : Visited g c.start c.limit c.laps
  at_ : c.i = cursorAt g c.start c.lap.toNat
  within : c.lap.toNat ≤ c.laps.toNat

variable {ctx : Cursor} {s : Cells} {vs : Vars} {forms : Forms} {r : Region}

theorem Cursor.advanced (active : ctx.active) : (ctx.next delta).lap.toNat = ctx.lap.toNat+1 := by
  have := ctx.laps.toNat_lt
  change ctx.lap.toNat < ctx.laps.toNat at active
  simp [Cursor.next,UInt64.toNat_add]
  omega

theorem Balance.next (h : Balance g ctx) (active : ctx.active) : Balance g (ctx.next g.delta) := by
  refine ⟨h.visits,?_,?_⟩
  · rw [Cursor.advanced active,cursor_next]
    simp [Cursor.next,h.at_]
  · rw [Cursor.advanced active]
    exact Nat.succ_le_of_lt active

def Covered (s : Cells) (g : Gate) (lo count : UInt64) (views : List Nat) :=
  ∀ i ∈ views, ∃ v, s i = some (.sequence v) ∧ Fits g lo count v.count

def Base (g : Gate) (c : Cursor) (s : Cells) :=
  Body.word s g.limit = some c.limit ∧ Covered s g c.start c.laps g.views

def Clock (it : Option Iteration) (c : Cursor) (s : Cells) :=
  ∀ x, it = some x → s x.lap = some (.word c.lap) ∧ s x.laps = some (.word c.laps)

structure Ready (r : Region) (fs : Forms) (c : Cursor) (s : Cells) : Prop where
  base : Base r.gate c s
  clock : Clock r.iteration c s
  balance : Balance r.gate c
  known : Known fs s c.i

inductive Sound : Mode → Cells → Prop
  | outside : Sound none cells
  | active {t : Scope} {c : Cursor} {cells : Cells} (ready : Ready t.region t.forms c cells) (lt : c.active) : Sound (some t) cells

theorem Sound.give (h : Sound x s) (sub : inherits x y) : Sound y s := by
  cases y with
  | none => exact .outside
  | some y =>
    cases h with
    | outside => contradiction
    | active ready active =>
      obtain ⟨eq,less⟩ := sub
      exact .active ⟨eq ▸ ready.base,eq ▸ ready.clock,eq ▸ ready.balance,fun {_ _} h => ready.known (less h)⟩ active

theorem Base.inside {g : Gate} (h : Base g ctx s) (balance : Balance g ctx) (active : ctx.active) (f : Affine)
    (used : slot ∈ g.views) (slope : f.slope = g.scale) (offset : f.offset < f.slope) :
    ∃ v, s slot = some (.sequence v) ∧ eval ctx.i f < v.count := by
  obtain ⟨v,view,limit⟩ := h.2 slot used
  refine ⟨v,view,?_⟩
  have fits := limit ctx.lap.toNat active
  rw [←balance.at_,←slope,UInt64.lt_iff_toNat_lt,UInt64.toNat_div] at fits
  have hi := v.count.toNat_lt
  have lower := Nat.mul_le_mul_right f.slope.toNat (Nat.succ_le_of_lt fits)
  rw [Nat.succ_mul] at lower
  have largest := Nat.div_mul_le_self v.count.toNat f.slope.toNat
  change f.offset.toNat < f.slope.toNat at offset
  simp only [UInt64.lt_iff_toNat_lt,eval,UInt64.toNat_add,UInt64.toNat_mul]
  omega

theorem Base.update {g : Gate} (h : Base g ctx s) (limit : Body.word s' g.limit = Body.word s g.limit)
    (view : ∀ i ∈ g.views, s' i = s i) : Base g ctx s' :=
  ⟨limit.trans h.1,fun i in_ => by rw [view i in_]; exact h.2 i in_⟩

theorem same (h : i ≠ dst) : Body.put s dst v i = s i := by simp [Body.put,h]

theorem Known.forget (known : Known forms s i) : Known (forms.forget d) (Body.put s d v) i := by
  intro k a h
  obtain ⟨member,neq⟩ := List.mem_filter.mp h
  exact (same (bne_iff_ne.mp neq)).trans (known member)

theorem Known.record (known : Known forms s i) :
    Known (forms.record d a) (Body.put s d (.word (eval i a))) i := by
  intro k b h
  rcases List.mem_cons.mp h with eq | rest
  · cases eq; simp [Body.put]
  · exact known.forget rest

theorem Known.preserve (known : Known forms s i) (fresh : d ∉ forms.map Prod.fst) :
    Known forms (Body.put s d v) i := by
  intro k b hit
  have live : k ∈ forms.map Prod.fst := List.mem_map.mpr ⟨_,hit,rfl⟩
  have ne : k ≠ d := fun eq => fresh (eq ▸ live)
  exact (same ne).trans (known hit)

theorem Known.shift (known : Known forms s i) (rise : shifted d forms fs) : Known fs s (i+d) := by
  intro v a hit
  rw [←next]
  exact known (rise _ hit)

theorem Sound.store (h : Sound x s) (hit : e.eval space s vs = some val) :
    Sound (Mode.store vs x dst e) (Body.put s dst val) := by
  cases h with
  | outside => exact .outside
  | @active t c s ready lt =>
    change Sound (t.stored dst (term vs t.forms e)) _
    unfold Scope.stored
    split
    · exact .outside
    rename_i write_
    simp only [not_or] at write_
    have bound : Body.word (Body.put s dst val) t.region.gate.limit = Body.word s t.region.gate.limit := by
      cases arg : t.region.gate.limit with
      | lit => rfl
      | reg i =>
        have keep_ : i ≠ dst := fun eq => write_.1 (eq ▸ arg)
        simp [Body.word,Body.value,same keep_]
    have base := ready.base.update bound
      (fun i mem => same (fun eq => write_.2.1 (eq ▸ mem)))
    have tick : Clock t.region.iteration c (Body.put s dst val) := by
      intro it at_
      simp [clock,at_] at write_
      rw [same (Ne.symm write_.2.2.1),same (Ne.symm write_.2.2.2)]
      exact ready.clock it at_
    cases h' : term vs t.forms e with
    | none => exact .active ⟨base,tick,ready.balance,Known.forget ready.known⟩ lt
    | some a =>
      have eq := Known.term ready.known h' space
      cases Option.some.inj (hit.symm.trans eq)
      exact .active ⟨base,tick,ready.balance,Known.record ready.known⟩ lt

end ViveProofs.ABI.Mapped.Bodies.Ordered
