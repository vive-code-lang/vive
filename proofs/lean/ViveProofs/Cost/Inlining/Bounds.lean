-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inlining.Product
import ViveProofs.Cost.Inlining.Inventory

/-! The generated portion of a successful inlined product satisfies the frame and row budgets, with a materialization witness for each published declaration. -/
namespace ViveProofs.Cost.Inlining

open Vive Vive.Source Vive.Surface.Export Vive.Surface.Export.Inlining
open Worklist (weight)

open Vive.Surface.Export.Retained
open Analysis.Worklist (Run Front)

open Surface.CallPlan (Mode)

variable {parts : Frames}

def generated (i : Input) (out : Product) := out.declarations.toList.drop i.preamble.size

theorem issued (p : Export.Prepared i g) (ok : produce i m sym = .ok out) :
    ∃ parts, ReadyPlan i g m sym parts ∧ out.declarations.toList = i.preamble.toList ++ definitions i g sym parts := by
  obtain ⟨g',parts,q,_,ready,rfl⟩ := (product ..).mp ok
  have eq := Except.ok.inj (((Export.prepares ..).mpr p).symm.trans ((Export.prepares ..).mpr q))
  subst g'
  exact ⟨parts,ready,image_declarations ..⟩

theorem generated_eq (layout : out.declarations.toList = i.preamble.toList ++ definitions i g sym parts) :
    generated i out = definitions i g sym parts := by
  simp only [generated,layout,←Array.length_toList (xs := i.preamble),List.drop_left]

def rowCount (ds : List Declaration) := weight (·.body.size) ds

def Origin (i : Input) (g : Graph) (m : Mode) (sym : Option String) (parts : Frames)
    (name : String) (out : Declaration) :=
  let symbols := symbolMap i (Export.requested sym) (retained i g parts)
  ∃ d raw slots, i.frameIndex.declarations[name]? = some d ∧
    parts.bodies[name]? = some raw ∧ Materialized (plan i g m) d raw.body slots ∧
    out.body = renamed raw symbols ∧ formals d (name == i.entry) + slots ≤ 256 ∧ out.body.size ≤ 17915

theorem planned (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex) (sel : (choose g i.entry m).selected = .inline) :
    ∃ rate, Bill (plan i g m) i g rate := by
  obtain ⟨price,fit,ok⟩ := price_list p idx sel
  exact ⟨price,ok (plan i g m) rfl (fun _ active _=>normal_candidate p idx active),fit⟩

theorem placement (p : Export.Prepared i g) (ready : ReadyPlan i g m sym parts)
    (member : name ∈ retained i g parts) :
    name ∈ g.physical.order.toList ∧ ∃ d raw cells, g.decls[name]? = some d ∧
      parts.bodies[name]? = some raw ∧ Materialized (plan i g m) d raw.body cells := by
  obtain ⟨physical,required⟩ := (retained_iff p ready name).mp member
  have reached : name ∈ g.physical.order.toList := by
    rw [p.physical,CallPlan.reachable]; exact physical
  have local_ : name ∈ g.decls := required.local_ (installed p)
  have cached := ((complete ready).bodies_iff name).mpr required
  let d := g.decls[name]
  let raw := parts.bodies[name]
  have hit₁ : g.decls[name]? = some d := Std.HashMap.getElem?_eq_some_getElem
  have hit₂ : parts.bodies[name]? = some raw := Std.HashMap.getElem?_eq_some_getElem
  have made := ((binding ready).mp hit₂).2
  unfold Retained.frame at made
  have decl : (plan i g m).declarations = g.decls := rfl
  rw [decl,read_decl hit₁] at made
  obtain ⟨k,yes⟩ := materialized made
  exact ⟨reached,d,raw,k,hit₁,hit₂,yes⟩

theorem charged (p : Export.Prepared i g) (bill : Bill (plan i g m) i g rate)
    (bounds : Intervals (plan i g m)) (ready : ReadyPlan i g m sym parts)
    (name : String) (member : name ∈ retained i g parts) :
    Origin i g m sym parts name (publicBody i g sym parts name) := by
  obtain ⟨reached,d,raw,k,hit₁,hit₂,yes⟩ := placement p ready member
  obtain ⟨cost,rows⟩ := allocated bill.allowed bounds reached hit₁ yes
  obtain ⟨cap_,width⟩ := bill.within name reached
  have a := Nat.le_trans cost cap_
  have b : raw.body.size ≤ maxRows := by unfold maxRows; omega
  refine ⟨d,raw,k,by rw [←p.decls]; exact hit₁,hit₂,yes,?_,a,?_⟩
  · simp only [publicBody,publish,definition,read_decl hit₂]
  rw [public_size hit₂]; exact b

theorem rowCount_le (ds : List Declaration) (all : ∀ d ∈ ds, d.body.size ≤ budget) :
    rowCount ds ≤ ds.length * budget := by
  induction ds with
  | nil => simp [rowCount]
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp all
    have rest := ih tail
    simp only [rowCount,Worklist.weight_cons,List.length_cons,Nat.succ_mul] at *
    omega

structure Bounds (i : Input) (g : Graph) (m : Mode) (sym : Option String) (parts : Frames) (out : Product) : Prop where
  ready : ReadyPlan i g m sym parts
  layout : out.declarations.toList = i.preamble.toList ++ definitions i g sym parts
  count : (generated i out).length ≤ 128
  root : ∃ first tail, generated i out = first::tail ∧ Origin i g m sym parts i.entry first
  each : ∀ d ∈ generated i out, ∃ name ∈ retained i g parts, Origin i g m sym parts name d

theorem Bounds.rows (ok : Bounds i g m sym parts out) (member : d ∈ generated i out) : d.body.size ≤ 17915 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,le_⟩ := ok.each d member
  exact le_

theorem Bounds.size (ok : Bounds i g m sym parts out) :
    i.preamble.size < out.declarations.size ∧ out.declarations.size ≤ i.preamble.size + 128 := by
  obtain ⟨d,ds,eq,_⟩ := ok.root
  have count := ok.count
  have positive := congrArg List.length eq
  simp only [generated,List.length_drop,Array.length_toList,List.length_cons] at positive count
  omega

theorem Bounds.lines (ok : Bounds i g m sym parts out) :
    rowCount (generated i out) ≤ (generated i out).length * 17915 ∧ rowCount (generated i out) ≤ 2293120 := by
  have n := ok.count
  have total := rowCount_le _ (fun _ mem=>ok.rows mem)
  omega

theorem inline_product (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex)
    (intervals : Intervals (plan i g m)) (inline_ : (choose g i.entry m).selected = .inline)
    (delivered : produce i m sym = .ok out) : ∃ parts, Bounds i g m sym parts out := by
  obtain ⟨parts,ready,layout⟩ := issued p delivered
  have same := generated_eq layout
  have small := (receipts p idx inline_).1
  obtain ⟨_,bill⟩ := planned p idx inline_
  have charge := charged p bill intervals ready
  have n := within_tree p small
  obtain ⟨ys,start⟩ := root_first ready
  refine ⟨parts,ready,layout,?_,?_,?_⟩
  · rw [same,definitions,List.length_map,retained]
    exact Nat.le_trans (List.length_filter_le ..) n
  · rw [same,definitions,start,List.map_cons]
    exact ⟨_,_,rfl,charge _ (by simp [start])⟩
  intro d has
  rw [same,definitions] at has
  obtain ⟨name,mem,rfl⟩ := List.mem_map.mp has
  exact ⟨name,mem,charge name mem⟩

end ViveProofs.Cost.Inlining
