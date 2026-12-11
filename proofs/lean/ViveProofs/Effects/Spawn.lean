-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable
import Vive.Surface.Effects

/-! S-EFFECT-001. A name requires spawn authority exactly when a finite
    chain of resolved calls reaches a declaration or intrinsic that requires it. -/
namespace ViveProofs.Effects
open Vive.Surface Vive.Surface.Effects Vive.Analysis.Reachable

def Declared (f : CheckedFunction) :=
  ∃ ts, annotation f = some ts ∧ ∃ t ∈ ts, t.text = "spawn"

def Direct (m : CheckedModule) (n : String) :=
  (∃ sig, m.types.signatures[n]? = some sig ∧ "spawn" ∈ sig.effects) ∨
  ∃ f ∈ m.functions, f.decl.name.text = n ∧ ("spawn" ∈ f.effects ∨ Declared f)

def Calls (m : CheckedModule) (caller callee : String) :=
  ∃ f ∈ m.functions, f.decl.name.text = caller ∧ callee ∈ f.calls

inductive Required (m : CheckedModule) : String → Prop where
  | direct (source : Direct m n) : Required m n
  | caller (edge : Calls m n k) (target : Required m k) : Required m n

theorem declared_iff (f : CheckedFunction) : declaresSpawn f ↔ Declared f := by
  unfold declaresSpawn Declared
  cases annotation f <;> simp [← Array.any_toList]

theorem accumulates (op : β → α → β) (held : β → Prop) (adds : α → Prop)
    (step : ∀ b a, held (op b a) ↔ held b ∨ adds a) (xs : List α) (b : β) :
    held (xs.foldl op b) ↔ held b ∨ ∃ a ∈ xs, adds a := by
  induction xs generalizing b with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih, step]
    simp [or_assoc]

private theorem filtered (key : α → String) (pick : α → Bool) (xs : List α) (b : List String) :
    n ∈ xs.foldl (fun acc a => if pick a then key a :: acc else acc) b ↔
      n ∈ b ∨ ∃ a ∈ xs, key a = n ∧ pick a := by
  apply accumulates _ (n ∈ ·)
  intro _ a
  by_cases h : pick a <;> simp [h, eq_comm, or_comm]

theorem root_iff (m : CheckedModule) (n : String) : n ∈ roots m ↔ Direct m n := by
  unfold roots Direct
  rw [← Array.foldl_toList, Std.HashMap.fold_eq_foldl_toList, filtered, filtered]
  simp [Std.HashMap.mem_toList_iff_getElem?_eq_some, declared_iff]
  apply or_congr_left
  constructor
  · rintro ⟨_,s,h,rfl,spawn⟩; exact ⟨s,h,spawn⟩
  · rintro ⟨s,h,spawn⟩; exact ⟨n,s,h,rfl,spawn⟩

private abbrev Index := Std.HashMap String (List String)
private theorem depends (b : Index) (name : String) (cs : Array String) :
    n ∈ (cs.foldl (fun table k => table.alter k fun xs => some (name :: xs.getD [])) b).getD target [] ↔
    n ∈ b.getD target [] ∨ (name = n ∧ target ∈ cs) := by
  have h := accumulates (fun (table : Index) k => table.alter k fun xs => some (name :: xs.getD []))
    (fun table => n ∈ table.getD target []) (fun k => k = target ∧ name = n) (by
      intro table k
      dsimp only
      rw [Std.HashMap.getD_alter]
      by_cases same : k = target
      · subst k
        rw [Std.HashMap.getD_eq_getD_getElem?]
        simp [eq_comm, or_comm]
      · simp [same]) cs.toList b
  simp only [Array.foldl_toList,Array.mem_toList] at h
  rw [h]
  apply or_congr_right
  constructor
  · rintro ⟨_,mem,rfl,eq⟩; exact ⟨eq,mem⟩
  · rintro ⟨eq,mem⟩; exact ⟨target,mem,rfl,eq⟩

theorem caller_iff (m : CheckedModule) (n k : String) :
    n ∈ (callers m.functions).getD k [] ↔ Calls m n k := by
  unfold callers Calls
  rw [← Array.foldl_toList, accumulates _ (fun (table : Index) => n ∈ table.getD k [])
    (fun f => f.decl.name.text = n ∧ k ∈ f.calls) (fun table f => depends table f.decl.name.text f.calls)]
  simp

private def next (m : CheckedModule) (k : String) : Except String (List String) :=
  .ok ((callers m.functions).getD k [])

private theorem reach_iff (m : CheckedModule) (n : String) :
    Reach (roots m) (next m) n ↔ Required m n := by
  constructor
  · intro h
    induction h with
    | root mem => exact .direct ((root_iff ..).mp mem)
    | step _ eq mem ih =>
      cases Except.ok.inj eq
      exact .caller ((caller_iff ..).mp mem) ih
  · intro h
    induction h with
    | direct mem => exact .root ((root_iff ..).mpr mem)
    | caller edge _ ih => exact .step ih rfl ((caller_iff ..).mpr edge)

/-- Termination and the exact result for every finite checked module.
    Repeated edges and recursion impose no additional hypotheses. -/
theorem inferred (m : CheckedModule) :
    ∃ ns, infer m = .ok ns ∧ ns.Nodup ∧ ∀ name, name ∈ ns ↔ Required m name := by
  let all := roots m ++ m.functions.toList.map (·.decl.name.text)
  obtain ⟨ns, found⟩ := (admits_iff_finite_solution (roots := roots m) (callees := next m)).mpr
    ⟨all, (fun _ h => List.mem_append_left _ h), (by
      intro k _
      refine ⟨_, rfl, fun n h => ?_⟩
      obtain ⟨f, mem, rfl, _⟩ := (caller_iff m n k).mp h
      exact List.mem_append_right _ (List.mem_map_of_mem (Array.mem_toList.mpr mem)))⟩
  obtain ⟨unique,exactly,_⟩ := reachableFromRoots_exact found
  refine ⟨ns, ?_, unique, fun n => (exactly n).trans (reach_iff m n)⟩
  dsimp only [infer]
  split
  · rename_i empty
    rw [List.isEmpty_iff.mp empty, result_of_scan Scan.finish] at found
    exact found
  · exact found

end ViveProofs.Effects
