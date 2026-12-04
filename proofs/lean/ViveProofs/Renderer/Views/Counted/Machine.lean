-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Program
import ViveProofs.Renderer.Views.Counted.Advance
import ViveProofs.Renderer.Views.Paint.State
import ViveProofs.Renderer.Views.Scan.State

/-! Relate a physical scoped C activation to its ordinary control
    projection. At a loop header the lap test equals the original
    index test. At a cached load the memo equals the product of the
    current index and the stride. The complete frame follows. -/
namespace ViveProofs.Renderer.Views.CountedLoop
open Vive C.Views C.Views.Counted
variable {c : Cursor} {w : C.Views.Worker} {f dst : Frame} {x n : UInt64} {i j : Nat} {get : Program.Resolver}

theorem At.evaluates (h : At c w f i j x n) (hit : c.loop.rows.lookup f.label = some raw) :
    (c.statement f.label raw).block.eval w.vars f.slots f.heap = (c.loop.proposal f.label raw).eval w.vars f.slots f.heap := by
  have row := (site h.shape hit).2
  by_cases top : f.label = c.loop.head
  · simp only [top,↓reduceIte] at row
    unfold Loop.begin at row
    split at row <;> try contradiction
    have test_ := h.check top
    by_cases go : c.lap < c.laps <;> simp [Cursor.statement,Loop.proposal,Loop.project,Statement.block,Block.eval,top,Cursor.active,go,row.1,test_]
  cases raw with
  | assign p expr l =>
    have cache := h.cached (by simp [Loop.tail,hit])
    by_cases memo : c.loop.cached expr <;> simp [Cursor.statement,Loop.proposal,Loop.project,top,memo,Statement.block,Block.eval,cache]
  | jump l =>
    by_cases tail : l = c.loop.next <;> simp [Cursor.statement,Loop.proposal,Loop.project,top,tail]
  | branch _ _ _ | byte _ _ | packed _ =>
    simp [Cursor.statement,Loop.proposal,Loop.project,top]

private theorem noReturn (b : Statement) (h : b.block.eval vars slots m = some (.returned ok s heap)) : False := by
  cases b <;> simp [Statement.block,Block.eval,Option.bind_eq_some] at h

def next (w : C.Views.Worker) (stack : List Program.Saved) : Option Status → Program.Next
  | some (.running f) => .go w f stack
  | _ => .undefined

theorem Tracked.ordinary (h : Tracked c w f) :
    Program.advance get w f ks = Program.ordinary get w f ks := by
  obtain ⟨_,_,_,_,h⟩ := h
  obtain ⟨raw,hit⟩ := Option.isSome_iff_exists.mp h.inside
  have fetched : w.fetch f.label = some (c.loop.project f.label raw).block := (site h.shape hit).1
  rw [Program.advance,fetched]
  cases c.loop.project f.label raw <;> rfl

theorem project {b : Statement} (found : w.fetch f.label = some b.block) :
    Program.advance get w f ks = next w ks (b.block.eval w.vars f.slots f.heap) := by
  have ordinary : Program.advance get w f ks = match step w f with
    | .running t => .go w t ks
    | .returned ok s m => Program.leave ok s m ks
    | .undefined => .undefined := by
      simp only [Program.advance,Program.ordinary,found]
      cases b <;> rfl
  rw [ordinary,step,found,Option.some_bind]
  cases h : b.block.eval w.vars f.slots f.heap with
  | none => rfl
  | some st =>
    cases st <;> first | rfl | exact (noReturn b h).elim

inductive Follows : Program.Next → Program.Next → Prop where
  | same : Follows src src
  | comparing {c : Option C.Views.Scan.Cursor} {w : C.Views.Worker} {f base : Frame}
      (track : Scan.Tracked w ks c f base) : Follows (.go w base ks) (.comparing w f c ks)
  | painting {c : C.Views.Paint.Cursor} {w : C.Views.Worker} {f base : Frame} (track : Paint.Tracked w c f base) : Follows (.go w base ks) (.painting w f c ks)
  | active {c : Cursor} {w : C.Views.Worker} {f : Frame} (tracked : Tracked c w f) : Follows (.go w f ks) (.inside w f c ks)

theorem interior (tracked : Tracked c w f) : Follows (Program.advance get w f ks) (Program.inside w f c ks) := by
  obtain ⟨i,j,x,n,h⟩ := tracked
  obtain ⟨raw,hit⟩ := Option.isSome_iff_exists.mp h.inside
  have fetched := (site h.shape hit).1
  have simple := project (get := get) (ks := ks) (b := c.loop.project f.label raw) fetched
  change Program.advance get w f ks = next w ks ((c.loop.proposal f.label raw).eval w.vars f.slots f.heap) at simple
  rw [simple]
  simp only [Program.inside,Cursor.step,hit,h.assign,h.evaluates hit,Option.bind_eq_bind,Option.some_bind]
  cases e : (c.loop.proposal f.label raw).eval w.vars f.slots f.heap with
  | none => exact .same
  | some out =>
    cases out with
    | undefined | returned _ _ _ => exact .same
    | running to_ =>
      simp only [Option.some_bind]
      cases at_ : c.follow f.label to_.label with
      | none => exact .same
      | some c' => exact .active (h.next hit e at_)

end ViveProofs.Renderer.Views.CountedLoop
