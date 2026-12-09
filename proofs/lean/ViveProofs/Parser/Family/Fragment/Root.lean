-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Fragment.Execution

/-! The emitted source is scanned for root calls. A row hidden
    by a multiline comment is copied directly. A visible call
    starts a fresh enclosing path and emits its tree's leaves. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies)
open Vive.Surface.Frame.DeclarationFamily (Use application)
open Vive.Surface.Frame.FamilyFragment
open Vive.Core.Result (bind_ok)

namespace Fragment

def Trigger (fs : Context) (i : Nat) (masked : Prop) (r : ExpandedRow) := ¬masked ∧ Called r (activeAt fs i)

private theorem trigger_iff {b : Bool} (h : b = true ↔ masked) : (!b && calls r (activeAt fs i)) = true ↔ Trigger fs i masked r := by
  cases b <;> simp_all [Trigger,calls_iff]

def Tree.changed : Tree → Bool
  | .branch .. => true
  | .leaf .. => false

inductive Root (path : String) (fs : Context) (i : Nat) (masked : Prop) (r : ExpandedRow) : Tree → Prop
  | leaf (copy : ¬Trigger fs i masked r) : Root path fs i masked r (.leaf r)
  | branch (visible : ¬masked) (ready : Ready path fs r (activeAt fs i) u kids)
      (forest : Forest path fs (under (Active.enter (activeAt fs i) r u) kids) ts) : Root path fs i masked r (.branch r u ts)

theorem Root.row (h : Root path fs i mask r t) : t.row = r := by cases h <;> rfl

theorem Root.changed (h : Root path fs i mask r t) : t.changed ↔ Trigger fs i mask r := by
  cases h with
  | leaf copy => simp [Tree.changed,copy]
  | branch show_ ready => simp [Tree.changed,Trigger,show_,ready.1]

theorem Root.visible (h : Root path fs i mask r t) (live : ¬mask) : Forest path fs [(r,(activeAt fs i))] [t] := by
  cases h with
  | leaf copy => exact .leaf (fun yes => copy ⟨live,yes⟩) .empty
  | branch _ ok forest => exact .branch ok forest .empty

theorem Root.hidden (h : Root path fs i mask r t) (hidden_ : mask) : t = .leaf r := by
  cases h with
  | leaf => rfl
  | branch show_ => contradiction

theorem Root.unique (h : Root path fs i mask r t) (k : Root path fs i mask r u) : t = u := by
  by_cases vis : mask
  · exact (h.hidden vis).trans (k.hidden vis).symm
  · simpa using (h.visible vis).unique (k.visible vis)

def extend (out : Batch) (ts : List Tree) : Batch :=
  ⟨out.expanded || ts.any Tree.changed,out.rows ++ (leaves ts).toArray⟩

@[simp] theorem extend_empty : extend b [] = b := by simp [extend,leaves]

theorem extend_append : extend b (xs++ys) = extend (extend b xs) ys := by
  simp [extend,leaves_append,Bool.or_assoc]

private theorem Root.read {b : Bool} (h : Root path fs i mask r t) (same : b = true ↔ mask) :
    visit path fs i b r out = .ok (extend out [t]) := by
  cases h with
  | leaf no =>
    rw [visit,if_neg (mt (trigger_iff same).mp no)]
    simp [extend,Tree.changed,leaves,pure,Except.pure]
  | branch vis ready forest =>
    have tree := Forest.branch ready forest Forest.empty
    rw [visit,if_pos ((trigger_iff same).mpr ⟨vis,ready.1⟩),tree.run]
    simp [extend,Tree.changed]; rfl

theorem visit_iff {b : Bool} (same : b = true ↔ mask) :
    visit path fs i b r out = .ok dst ↔ ∃ t, Root path fs i mask r t ∧ dst = extend out [t] := by
  constructor
  · intro h
    have found : ∃ t, Root path fs i mask r t := by
      by_cases active : Trigger fs i mask r
      · rw [visit,if_pos ((trigger_iff same).mpr active)] at h
        obtain ⟨_,ok,_⟩ := bind_ok h
        obtain ⟨_,f,_⟩ := drain_iff.mp ok
        cases f with
        | leaf no => exact (no active.2).elim
        | branch ready kids more => exact ⟨_,.branch active.1 ready kids⟩
      · exact ⟨_,.leaf active⟩
    obtain ⟨t,root⟩ := found
    exact ⟨t,root,Except.ok.inj (h.symm.trans (root.read same))⟩
  · rintro ⟨t,root,rfl⟩; exact root.read same

def Problem (path : String) (fs : Context) (i : Nat) (mask : Prop) (r : ExpandedRow) (msg : String) :=
  Trigger fs i mask r ∧ Rejected path fs [(r,(activeAt fs i))] msg

theorem problem_iff {b : Bool} (same : b = true ↔ mask) :
    visit path fs i b r out = .error msg ↔ Problem path fs i mask r msg := by
  unfold Problem
  rw [←rejected_iff (out:=out.rows),visit]
  by_cases active : Trigger fs i mask r
  · rw [if_pos ((trigger_iff same).mpr active)]
    cases drain path fs [(r,(activeAt fs i))] out.rows <;> simp [active,bind,Except.bind,pure,Except.pure]
  · rw [if_neg (mt (trigger_iff same).mp active)]
    simp [active,pure,Except.pure]

end Fragment

end ViveProofs.Parser.Family
