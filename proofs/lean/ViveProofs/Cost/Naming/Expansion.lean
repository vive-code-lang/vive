-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Naming.Calls
import ViveProofs.Cost.Inlining.Normalized

/-! Every nested expansion charges the actual serial allocations to its own rows, slots and physical children. -/
namespace ViveProofs.Cost.Naming

open Vive Vive.Surface.NameSupply

open Vive.Source (Declaration Line)
open Vive.Surface.Export.Inlining
open Inlining (slots descendants charge Chosen Intervals)
open Worklist (weight)

structure Prices (ctx : Context) (root : String) (names : List String) (price : String→Nat) : Prop where
  children : ∀ {n d x child}, n ∈ names → ctx.declarations[n]? = some d → x ∈ Export.calls d.body.toList →
    Chosen ctx x child → x ∈ names
  bill : ∀ {n d}, n ∈ names → ctx.declarations[n]? = some d →
    4 + slots d (n == root) + d.body.size + weight (descendants ctx price) (Export.calls d.body.toList) ≤ price n

theorem Prices.child (h : Prices ctx root names price) (mem : n ∈ names) (found : ctx.declarations[n]? = some d)
    (use_ : x ∈ Export.calls d.body.toList) (take_ : Chosen ctx x target) : x ∈ names ∧ price x < price n := by
  have total := h.bill mem found
  have sub := Inlining.member_le (descendants ctx price) use_
  have eq : descendants ctx price x = price x := if_pos (Std.HashSet.mem_iff_contains.mp take_.1)
  rw [eq] at sub
  exact ⟨h.children mem found use_ take_,by omega⟩

/-- Reserve the caller's four possible continuation labels and its
    slot names. At the top frame reserve the original labels instead
    of generating them during activation. -/
def Spends (ctx : Context) (root : String) (price : String→Nat) (n : String) (d : Declaration) :=
  ∀ {bindings ret s v t}, expand ctx d bindings ret s = .ok v t →
    ∃ calls, SpanOf s t calls ∧ calls + 4 + slots d (n == root) + (if ret.isSome then 0 else d.body.size) ≤ price n

private theorem item (nested : ∀ n ∈ Export.direct ln.words, ∀ d, Chosen ctx n d → Spends ctx root price n d) :
    Uses (Inlining.row ctx f ln) (charge (descendants ctx price) ln) := by
  constructor
  intro s v t hit
  obtain ⟨req,mid,call,after_⟩ := Inlining.ran hit
  cases req with
  | none =>
    obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj after_
    have free : SpanOf s mid 0 := prepared false call
    exact Span.le free (Nat.zero_le _)
  | some pair =>
    obtain ⟨child,c⟩ := pair
    obtain ⟨n,eq,take_,_⟩ := Inlining.prepared call root
    have open_ : SpanOf s mid (4 + slots child (n == root)) := prepared (n == root) call
    obtain ⟨_,_,body,close⟩ := Inlining.ran after_
    obtain ⟨k,inside,bound⟩ := nested n (by simp [eq]) child take_ body
    have used := (Span.plus open_ inside).plus ((finish _ _).paid close)
    have ix : descendants ctx price n = price n := if_pos (Std.HashSet.mem_iff_contains.mp take_.1)
    simp only [charge,eq,Worklist.weight_cons,Worklist.weight_nil,ix,Nat.add_zero]
    exact used.le (by omega)

private theorem account (p : Prices ctx root names price) (ranges : Intervals ctx)
    (parent : n ∈ names) (here : ctx.declarations[n]? = some d)
    (nested : ∀ x ∈ Export.calls d.body.toList, ∀ child, Chosen ctx x child → Spends ctx root price x child) :
    Spends ctx root price n d := by
  intro bindings ret s v t hit
  rw [Inlining.expand_eq] at hit
  obtain ⟨f,start,open_,rows⟩ := Inlining.ran hit
  let body := (contents ctx d ret).2
  let rate := charge (descendants ctx price)
  have within : body.toList.Sublist d.body.toList := Inlining.contents_sublist ranges
  have left : SpanOf s start (if ret.isSome then body.size else 0) := (activation ..).paid open_
  have limits : Uses (body.toList.forM (Inlining.row ctx f)) (weight rate body.toList) :=
    each _ rate (fun ln mem=>item (fun x h=>nested x (List.mem_flatMap.mpr ⟨ln,within.subset mem,h⟩)))
  rw [Inlining.forM_eq] at rows
  have end_ := limits.paid rows
  have bound := p.bill parent here
  have size : body.size ≤ d.body.size := by simpa using within.length_le
  have more : weight rate body.toList ≤ weight (descendants ctx price) (Export.calls d.body.toList) := by
    rw [←Inlining.charges]; exact Inlining.weighted within
  refine ⟨_,Span.plus left end_,?_⟩
  cases h : ret.isSome <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem Prices.spends (p : Prices ctx root names price) (ranges : Intervals ctx)
    (parent : n ∈ names) (here : ctx.declarations[n]? = some d) : Spends ctx root price n d := by
  generalize e : price n = k
  induction k using Nat.strongRecOn generalizing n d with
  | ind k ih =>
    refine account p ranges parent here (fun x use_ child selected=>?_)
    obtain ⟨mem,lt⟩ := p.child parent here use_ selected
    exact ih _ (e ▸ lt) mem selected.2 rfl

end ViveProofs.Cost.Naming
