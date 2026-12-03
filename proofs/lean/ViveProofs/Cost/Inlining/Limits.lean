-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inlining.Call

/-! A per-declaration allowance bounds the actual state changes of recursive
    inline emission. Calls consume their callee’s own finite allowance. -/
namespace ViveProofs.Cost.Inlining

open Vive Vive.Source Vive.Surface.Export Vive.Surface.Export.Inlining
open Worklist (weight)

open Export (Rates)

/-- A direct call can charge an expansion only for a selected name. -/
def fee (ctx : Context) (cost : Rates) (n : String) := if ctx.selected.contains n then cost n else {}

def charge (f : String → Nat) (line : Line) := weight f (Export.direct line.words)

theorem charges (ls : List Line) (f : String → Nat) :
    weight (charge f) ls = weight f (Export.calls ls) := by
  induction ls with
  | nil => rfl
  | cons x xs ih => simp only [Worklist.weight_cons,Export.calls,List.flatMap_cons,Worklist.weight_append,charge,ih]

theorem overhead {α : Type} (f : α → Nat) (k : Nat) (ls : List α) :
    weight (fun x=>k+f x) ls = k*ls.length + weight f ls := by
  induction ls <;> simp_all [Nat.mul_add] <;> omega

theorem member_le {x : String} (f : String → Nat) {ys : List String} (mem : x ∈ ys) : f x ≤ weight f ys := by
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    rw [Worklist.weight_cons]
    rcases List.mem_cons.mp mem with rfl | more
    · omega
    have := ih more
    omega

/-- A frame allocation covers its own slots, two rows per original
    instruction, plus six cleanup rows and three rows per copied slot
    at each nested frame. -/
structure Allowance (ctx : Context) (root : String) (names : List String) (rate : Rates) : Prop where
  calls : ∀ {n d x child}, n ∈ names → ctx.declarations[n]? = some d → x ∈ Export.calls d.body.toList → Chosen ctx x child → x ∈ names
  width : ∀ {n d}, n ∈ names → ctx.declarations[n]? = some d →
    slots d (n == root) + weight (fun y => (fee ctx rate y).slots) (Export.calls d.body.toList) ≤ (rate n).slots
  length : ∀ {n d}, n ∈ names → ctx.declarations[n]? = some d →
    6 + 3 * slots d (n == root) + 2 * d.body.size + weight (fun y => (fee ctx rate y).lines) (Export.calls d.body.toList) ≤ (rate n).lines

theorem Chosen.fee (taken : Chosen ctx n d) (rate : Rates) : fee ctx rate n = rate n :=
  if_pos (Std.HashSet.mem_iff_contains.mp taken.1)

theorem Allowance.child {child : Declaration} (h : Allowance ctx root names rate) (parent : n ∈ names) (here : ctx.declarations[n]? = some d)
    (call : x ∈ Export.calls d.body.toList) (target : Chosen ctx x child) :
    x ∈ names ∧ (rate x).lines < (rate n).lines := by
  refine ⟨h.calls parent here call target,?_⟩
  have cap := h.length parent here
  have part := member_le (fun y => (fee ctx rate y).lines) call
  dsimp only at part
  rw [target.fee rate] at part
  omega

structure Paid (before after : State) (own : Nat) (budget : Estimate) : Prop where
  width : after.locals.size + own ≤ before.locals.size + budget.slots
  length : after.body.size + 3*own + 6 ≤ before.body.size + budget.lines

private def row (ctx : Context) (f : Frame) (line : Line) : Build Unit := do
  if let some (child,call) ← prepare ctx f line then
    expand ctx child call.bindings.slots (some call.cleanup)
    retire line call

private theorem expand_eq (ctx : Context) (d : Declaration) (names ret) :
    expand ctx d names ret = (do
      let frame := contents ctx d ret
      let f ← activate d frame.1 frame.2 names ret
      frame.2.forM (row ctx f)) := by
  rw [expand]
  cases contents ctx d ret
  rfl

def Builds (ctx : Context) (root : String) (rate : Rates) (x : String) (child : Declaration) :=
  ∀ {bindings ret s t v}, expand ctx child bindings ret s = .ok v t → Paid s t (slots child (x == root)) (rate x)

private theorem step (item : row ctx f line s = .ok y out)
    (nested : ∀ n ∈ Export.direct line.words, ∀ child, Chosen ctx n child → Builds ctx root rate n child) :
    Growth s out (charge (fun x => (fee ctx rate x).slots) line) (2+charge (fun x => (fee ctx rate x).lines) line) := by
  obtain ⟨req,mid,call,rem⟩ := ran item
  have ready := prepared call root
  cases req with
  | none =>
    obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj rem
    exact Growth.le ready (by omega) (by omega)
  | some pair =>
    obtain ⟨d,c⟩ := pair
    obtain ⟨name,eq,to_,count,local_⟩ := ready
    obtain ⟨_,_,body,close⟩ := ran rem
    obtain ⟨width,range_⟩ := nested name (by simp [eq]) d to_ body
    obtain ⟨u,v⟩ := closed close
    obtain ⟨a,b⟩ := local_
    simp only [charge,eq,Worklist.weight_cons,Worklist.weight_nil,Nat.add_zero,to_.fee]
    constructor <;> omega

private theorem budget (h : Allowance ctx root names rate) (bounds : Intervals ctx) (mem : n ∈ names)
    (found : ctx.declarations[n]? = some d)
    (children : ∀ m ∈ Export.calls d.body.toList, ∀ child, Chosen ctx m child → Builds ctx root rate m child) :
    Builds ctx root rate n d := by
  intro bindings ret s t v hit
  rw [expand_eq] at hit
  obtain ⟨f,start,opened,tail⟩ := ran hit
  obtain ⟨w,a⟩ := activated opened
  let localWidth := charge (fun x => (fee ctx rate x).slots)
  let localRows := fun ln => 2 + charge (fun x => (fee ctx rate x).lines) ln
  have valid := contents_sublist (d := d) (ret := ret) bounds
  rw [forM_eq] at tail
  have paid := rows tail localWidth localRows (fun line have_ _ _ _ ran_ =>
    step ran_ (fun name h => children name (List.mem_flatMap.mpr ⟨line,valid.subset have_,h⟩)))
  obtain ⟨u,b⟩ := paid.le (weighted valid) (weighted valid)
  dsimp only [localWidth,localRows] at u b
  simp only [overhead,charges,Array.length_toList] at u b
  have fee := h.width mem found
  have rows := h.length mem found
  constructor <;> omega

theorem Allowance.builds (h : Allowance ctx root names rate) (bounds : Intervals ctx)
    (mem : n ∈ names) (found : ctx.declarations[n]? = some d) : Builds ctx root rate n d := by
  generalize e : (rate n).lines = k
  induction k using Nat.strongRecOn generalizing n d with
  | ind k ih =>
    refine budget h bounds mem found (fun x use_ child picked => ?_)
    obtain ⟨kind,lt⟩ := h.child mem found use_ picked
    exact ih _ (e ▸ lt) kind picked.2 rfl

end ViveProofs.Cost.Inlining
