-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Naming.Prices

/-! Bound candidate probes and dictionary entries for the actual root and every published frame. -/
namespace ViveProofs.Cost.Naming

open Vive Vive.Surface.NameSupply

open Vive.Source (Declaration Line)
open Vive.Surface.Export Vive.Surface.Export.Inlining
open Inlining (slots physical localDecl plan retained ReadyPlan)

def borrowed (d : Declaration) (root : Bool) := d.procedure.get!.frame.formals.length - formals d root

@[simp] theorem borrowed_root (d : Declaration) : borrowed d true = 0 := by simp [borrowed,formals]

private theorem pool (xs : List α) (ys : List β) (zs : Array γ)
    (f : α→String) (g : β→String) (label_ : γ→Option String) :
    (Std.HashSet.ofList (xs.map f ++ ys.map g ++ zs.toList.filterMap label_)).size ≤ xs.length + ys.length + zs.size := by
  have h : (Std.HashSet.ofList (xs.map f ++ ys.map g ++ zs.toList.filterMap label_)).size ≤
      (xs.map f ++ ys.map g ++ zs.toList.filterMap label_).length := Std.HashSet.size_ofList_le
  have le_ := List.length_filterMap_le label_ zs.toList
  simp only [List.length_append,List.length_map] at h
  rw [Array.length_toList (xs:=zs)] at le_
  omega

theorem original (d : Declaration) (root : Bool) :
    (initial d).occupied.size ≤ slots d root + borrowed d root + d.body.size := by
  have found : (initial d).occupied.size ≤ d.procedure.get!.frame.formals.length +
      (splitLocals d).1.length + (splitLocals d).2.size := pool _ _ _ _ _ _
  have part := Inlining.locals d
  have sz := (Inlining.raw d).length_le
  simp only [Array.length_toList] at sz
  unfold slots borrowed
  omega

theorem probes_in (cost : Prices ctx root names price) (valid : Inlining.Intervals ctx)
    (name : n ∈ names) (here : ctx.declarations[n]? = some d) (run : expand ctx d {} none (initial d) = .ok () t) :
    t.serial + 4 ≤ price n + borrowed d (n == root) ∧
      t.occupied.size + 4 ≤ price n + borrowed d (n == root) := by
  obtain ⟨calls,span,paid⟩ := cost.spends valid name here run
  change calls + 4 + slots d (n == root) + d.body.size ≤ price n at paid
  have bound := original d (n == root)
  have visits_ := Span.probes span
  have fixed : (initial d).serial = 0 := by simp [initial]
  rw [fixed] at visits_
  have active := Span.size span
  omega

/-- The final serial is the number of numbered candidates examined:
    each search starts at the next unread index and advances past its
    first vacant one. The dictionary includes the occupied source names. -/
inductive Meter (ctx : Context) (d : Declaration) : Array Line → Nat → Nat → Prop where
  | plain (off : ctx.selected.isEmpty) : Meter ctx d (renamed d ctx.symbols) 0 0
  | expanded (on_ : ctx.selected.isEmpty = false) (ok : expand ctx d {} none (initial d) = .ok () s) :
      Meter ctx d (assembled d s) s.serial s.occupied.size

theorem count_names (cost : Prices ctx root names price) (valid : Inlining.Intervals ctx)
    (name : n ∈ names) (here : ctx.declarations[n]? = some d) (made : Inlining.Materialized ctx d out width) :
    ∃ probes active, Meter ctx d out probes active ∧
      probes + 4 ≤ price n + borrowed d (n == root) ∧ active + 4 ≤ price n + borrowed d (n == root) := by
  cases made with
  | plain off =>
    have ok := cost.bill name here
    exact ⟨_,_,.plain off,by omega,by omega⟩
  | inlined on_ hit => exact ⟨_,_,.expanded on_ hit,probes_in cost valid name here hit⟩

variable {parts : Retained.Frames}

def Counted (i : Input) (g : Graph) (m : Surface.CallPlan.Mode) (parts : Retained.Frames) (n : String) (pair : Nat × Nat) :=
  ∃ raw, parts.bodies[n]? = some raw ∧ Meter (plan i g m) (localDecl g n) raw.body pair.1 pair.2

def uncharged (i : Input) (g : Graph) n := borrowed (localDecl g n) (n == i.entry)

@[simp] theorem uncharged_root (i : Input) (g : Graph) : uncharged i g i.entry = 0 := by simp [uncharged]

theorem measure (p : Export.Prepared i g) (ready : ReadyPlan i g m sym parts)
    (hb : Prices (plan i g m) i.entry (physical g) price) (valid : Inlining.Intervals (plan i g m))
    (loc : n ∈ retained i g parts) :
    ∃ pair, Counted i g m parts n pair ∧ max pair.1 pair.2 + 4 ≤ price n + uncharged i g n := by
  obtain ⟨reached,d,raw,_,hit,got,made⟩ := Inlining.placement p ready loc
  obtain ⟨k,stored,c,probes_,size⟩ := count_names hb valid reached hit made
  unfold Counted uncharged localDecl
  rw [Inlining.read_decl hit]
  exact ⟨(k,stored),⟨raw,got,c⟩,by dsimp; omega⟩

theorem measures (p : Export.Prepared i g) (ready : ReadyPlan i g m sym parts)
    (hb : Prices (plan i g m) i.entry (physical g) price) (valid : Inlining.Intervals (plan i g m)) :
    ∃ size : String→Nat × Nat, ∀ n ∈ retained i g parts, Counted i g m parts n (size n) ∧
      max (size n).1 (size n).2 + 4 ≤ price n + uncharged i g n := by
  have one (n) : ∃ pair, n ∈ retained i g parts → Counted i g m parts n pair ∧
      max pair.1 pair.2 + 4 ≤ price n + uncharged i g n := by
    by_cases h : n ∈ retained i g parts
    · obtain ⟨u,ok⟩ := measure p ready hb valid h
      exact ⟨u,fun _=>ok⟩
    exact ⟨(0,0),fun k => (h k).elim⟩
  exact ⟨fun n=>Classical.choose (one n),fun n=>Classical.choose_spec (one n)⟩

def cost (m : String → Nat × Nat) x := max (m x).1 (m x).2

theorem inline_count (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex)
    (sel : (choose g i.entry m).selected = .inline) (ready : ReadyPlan i g m sym parts)
    (valid : Inlining.Intervals (plan i g m)) :
    ∃ table : String→Nat × Nat, (∀ n ∈ retained i g parts, Counted i g m parts n (table n) ∧
      cost table n ≤ 8956 + uncharged i g n) ∧ cost table i.entry ≤ 8956 := by
  obtain ⟨price,ok,fit⟩ := scaled p idx sel
  obtain ⟨table,all⟩ := measures p ready ok valid
  have each_ (n) (loc : n ∈ retained i g parts) : Counted i g m parts n (table n) ∧ cost table n ≤ 8956 + uncharged i g n := by
    obtain ⟨count,c⟩ := all n loc
    have bound := fit n (Inlining.placement p ready loc).1
    change price n ≤ 8960 at bound
    exact ⟨count,by unfold cost; omega⟩
  obtain ⟨rest,root⟩ := Inlining.root_first ready
  exact ⟨table,each_,by simpa using (each_ i.entry (by simp [root])).2⟩

end ViveProofs.Cost.Naming
