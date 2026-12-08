-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.BitDemand.Calls.Network

namespace ViveProofs.Optimization.BitDemand.Calls
open Vive.Core
open Vive.Core.BitDemand.Calls

inductive Mark where
  | caller (from_ to_ : String)
  | callee (from_ to_ : String)
  | external (name : String)

def Known (e : Edges) : Mark → Prop
  | .caller a b => a ∈ e.callers.getD b []
  | .callee a b => b ∈ e.callees.getD a []
  | .external b => b ∈ e.exposed

def Direct (workers : Workers) (caller target : String) : Instr → Prop
  | .step (.call callee ts _ ws) .. =>
    callee = target ∧ workers.contains caller ∧ workers.contains callee ∧ ts = [] ∧ ws = []
  | _ => False

def Outside (workers : Workers) (caller target : String) : Instr → Prop
  | .step (.call callee ts _ ws) .. =>
    callee = target ∧ workers.contains callee ∧ ¬(workers.contains caller ∧ ts = [] ∧ ws = [])
  | _ => False

def Records (workers : Workers) (caller : String) (ins : Instr) : Mark → Prop
  | .caller a b | .callee a b => caller = a ∧ Direct workers caller b ins
  | .external b => Outside workers caller b ins

private theorem write {m : Names} :
    u ∈ (m.alter k (fun x => some (v :: x.getD []))).getD n [] ↔ u ∈ m.getD n [] ∨ (k = n ∧ v = u) := by
  rw [Std.HashMap.getD_alter]
  by_cases eq : k = n
  · simp [eq,Std.HashMap.getD_eq_getD_getElem?,or_comm,eq_comm]
  · simp [eq]

private theorem linked (ins : Instr) (fact : Mark) :
    Known (link ws name e ins) fact ↔ Known e fact ∨ Records ws name ins fact := by
  fun_cases link ws name e ins <;> simp_all only [link,↓reduceIte] <;> cases fact <;>
    simp_all [Known,Records,Direct,Outside,write,or_comm,and_comm,and_assoc,and_left_comm]
  all_goals first | (split <;> simp_all) | (intros <;> simp_all)

private theorem collect {f : Edges → α → Edges} {marks : α → Prop} (xs : List α)
    (step_ : ∀ e x, Known (f e x) m ↔ Known e m ∨ marks x) :
    Known (xs.foldl f e) m ↔ Known e m ∨ ∃ x ∈ xs, marks x := by
  induction xs generalizing e with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih,step_]; simp [or_assoc]

private theorem body (p : CheckedProc) :
    Known (p.code.foldl (link ws p.decl.name) e) fact ↔ Known e fact ∨ ∃ ins ∈ p.code, Records ws p.decl.name ins fact := by
  rw [←Array.foldl_toList,collect _ (fun _ ins => linked ins fact)]
  simp

def initial (g : Checked) (root : String) : Mark → Prop
  | .external n => n = root ∨ n ∈ g.coEntries ∨ n ∈ g.residentEdits.map (·.2.target) ∨
      ∃ p ∈ g.procs, p.decl.callback.map (·.1) = some n
  | _ => False

theorem member (ns : List String) : x ∈ Std.HashSet.ofList ns ↔ x ∈ ns := by
  change (Std.HashSet.ofList ns).contains x ↔ _
  rw [Std.HashSet.contains_ofList,List.contains_iff_mem]

theorem records (g : Checked) (ws : Workers) (root : String) (fact : Mark) :
    Known (edges g ws root) fact ↔ initial g root fact ∨ ∃ p ∈ g.procs, ∃ ins ∈ p.code, Records ws p.decl.name ins fact := by
  rw [edges,collect _ (fun _ p => body p)]
  cases fact <;> simp [Known,initial,member,Checked.openEntries,Checked.unitEntries,List.mem_filterMap,or_assoc]

end ViveProofs.Optimization.BitDemand.Calls
