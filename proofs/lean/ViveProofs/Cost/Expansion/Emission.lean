-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Expansion.Prices

/-! Join the exact recursive trace to the materialized declaration, or the first public failure. -/
namespace ViveProofs.Cost.Expansion

open Vive
open Vive.Source (Declaration Line)
open Vive.Surface.Export (Names)
open Vive.Surface.Export.Inlining
open Worklist (weight)

open Vive.Surface.Export (definition rebuild)

def written (d : Declaration) : Result → Except String (Array Line)
  | .error why _ => .error why
  | .ok _ t => .ok (assembled d t)

inductive Emission (ctx : Context) (d : Declaration) : Work → Except String (Array Line) → Prop where
  | plain (off : ctx.selected.isEmpty) : Emission ctx d (Work.frame d {}) (.ok (renamed d ctx.symbols))
  | expanded (on_ : ctx.selected.isEmpty = false) (work : Eval ctx d {} none (initial d) w result) :
    Emission ctx d w (written d result)

theorem Emission.result (e : Emission ctx d w out) : emit ctx d = out := by
  cases e with
  | plain off => simp only [emit,off,if_true]; rfl
  | @expanded w status flag trace =>
    have returned := trace.result
    cases status <;> simp [emit,written,flag,Surface.Pass.finish,returned,bind,Except.bind,pure,Except.pure]

theorem Eval.minimum (e : Eval ctx d bs ret s w out) : w.frames > 0 ∧ d.body.size ≤ w.inputs := by
  cases e <;> simp [Work.frame]

theorem Supported.emit (p : Supported ctx d f l) :
    ∃ w, Emission ctx d w (Surface.Export.Inlining.emit ctx d) ∧ Paid w d f l := by
  obtain ⟨w,result,tr,cost⟩ := p {} none (initial d)
  cases off : ctx.selected.isEmpty with
  | false =>
    have q := Emission.expanded off tr
    exact ⟨w,q.result.symm ▸ q,cost⟩
  | true =>
    have q := Emission.plain (d:=d) off
    obtain ⟨have_,count_,_,size,_⟩ := cost
    obtain ⟨lower,length⟩ := tr.minimum
    rw [q.result]
    refine ⟨_,q,?_⟩
    constructor <;> simp only [Work.frame] <;> omega

def promote (ctx : Context) (d : Declaration) (private_ : Bool) : Except String (Array Line) → Except String Declaration
  | .ok xs => .ok (definition d ctx.symbols private_ xs)
  | .error e => .error e

theorem compose (ctx : Context) (d : Declaration) (isPrivate : Bool) :
    rebuild d ctx.symbols ctx.declarations ctx.selected isPrivate ctx.entryChecks = promote ctx d isPrivate (emit ctx d) := by
  unfold rebuild
  cases emit ctx d <;> rfl

def FrameRun (ctx : Context) (entry : String) (named : Bool) (n : String) (w : Work) (out : Except String Declaration) :=
  let d := ctx.declarations.get! n
  ∃ result, Emission ctx d w result ∧ out = promote ctx d (n != entry && named) result

theorem FrameRun.result (h : FrameRun ctx entry named n w out) : Surface.Export.Retained.frame ctx entry named n = out := by
  obtain ⟨_,tr,rfl⟩ := h
  rw [Surface.Export.Retained.frame,compose,tr.result]

theorem Supported.frame {ctx : Context} (h : Supported ctx (ctx.declarations.get! n) f l) (entry : String) (named : Bool) :
    ∃ w, FrameRun ctx entry named n w (Surface.Export.Retained.frame ctx entry named n) ∧
      Paid w (ctx.declarations.get! n) f l := by
  obtain ⟨w,r,fee⟩ := h.emit
  exact ⟨w,⟨_,r,compose ..⟩,fee⟩

theorem at_name (p : Prices ctx pool fs ls) (valid : Inlining.Intervals ctx) (mem : n ∈ pool) (read_ : n ∈ ctx.declarations)
    (entry : String) (named : Bool) :
    ∃ w, FrameRun ctx entry named n w (Surface.Export.Retained.frame ctx entry named n) ∧
      Paid w (ctx.declarations.get! n) (fs n) (ls n) := by
  have read_ : ctx.declarations[n]? = some ctx.declarations[n] := Std.HashMap.getElem?_eq_some_getElem
  have get_ := Inlining.read_decl read_
  rw [←get_] at read_
  exact (p.supported valid mem read_).frame entry named

end ViveProofs.Cost.Expansion
