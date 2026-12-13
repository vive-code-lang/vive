-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Anchors
import Vive.Core.Typing.Frame

/-! The roots of live scoped values are descriptors in the same frame. -/
namespace Vive.Core.Typing

variable {g : Env} {s : Slot} {src : Roots} {i j : Nat}

private theorem byName {slots : List Slot} {name : String} (picked : slots.find? (·.name == name) = some s) :
    slots[(slots.map (·.name)).idxOf name]? = some s := by
  induction slots with
  | nil => contradiction
  | cons head tail ih =>
    cases same : head.name == name <;> simp [List.idxOf_cons,same] at picked ⊢
    · exact ih picked
    · exact picked

private theorem picked {root : Ty} (layout : g.slots = g.caller.slots.toArray)
    (found : (g.caller.slots.find? (·.name == name)).any fun s => s.ty == root.anchorView) :
    let i := (g.caller.slots.map (·.name)).idxOf name
    i < g.slots.size ∧ (g.ty i).isLoan := by
  cases declared : g.caller.slots.find? (·.name == name) <;> simp [declared] at found
  rename_i v
  have at_ := byName declared
  have bound := (List.getElem?_eq_some_iff.mp at_).1
  refine ⟨by simpa [layout] using bound,?_⟩
  simp only [Env.ty,Env.slot,layout,List.getElem?_toArray,at_,Option.getD_some,found]
  cases root <;> rfl

private theorem exact_name {s : Slot} (known : s.exactRoot? = some n) : s.origins = some (.exact n ()) := by
  obtain ⟨o,read,shape⟩ := Option.bind_eq_some.mp known
  cases o <;> cases shape
  exact read

private theorem pair_names {s : Slot} (known : s.productRoots? = some (a,b)) : s.origins = some (.product a b) := by
  obtain ⟨o,read,shape⟩ := Option.bind_eq_some.mp known
  cases o <;> cases shape
  exact read

theorem RootsMatch.parent (roots : RootsMatch g (g.slot i)) (layout : g.slots = g.caller.slots.toArray)
    (data_ : (g.ty i).isLoan = false) (source : g.roots i = some src) (parent : j ∈ src.roots) :
    j < g.slots.size ∧ (g.ty j).isLoan := by
  unfold RootsMatch at roots
  split at roots
  · obtain ⟨⟨a,b⟩,origin,left,right⟩ := roots
    rw [Env.roots,origins,pair_names origin] at source
    cases Option.some.inj source
    change j ∈ [_,_] at parent
    simp only [List.mem_cons,List.not_mem_nil,or_false] at parent
    rcases parent with rfl | rfl
    · exact picked layout left
    · exact picked layout right
  · obtain ⟨a,origin,decl⟩ := roots
    rw [Env.roots,origins,exact_name origin] at source
    cases Option.some.inj source
    cases List.mem_singleton.mp parent
    exact picked layout decl
  · have some_ : (g.slot i).origins.isSome := by
      cases named : (g.slot i).origins <;> first | rfl | simp [Env.roots,origins,named] at source
    exact Bool.noConfusion (data_.symm.trans (roots some_).1)

theorem Signature.parent (sig : Signature g) (layout : g.slots = g.caller.slots.toArray) (bound : i < g.slots.size)
    (data_ : (g.ty i).isLoan = false) (source : g.roots i = some src) (parent : j ∈ src.roots) :
    j < g.slots.size ∧ (g.ty j).isLoan :=
  (sig.declared bound).2.parent layout data_ source parent

/-- The source recorded for a live position is its nominal source.
    Both descriptors of a live paired position remain live. -/
def Positioned (g : Env) (f : Frame) :=
  ∀ i src, (g.ty i).isLoan = false → g.roots i = some src → Holds f i true →
    f[i]? = some (.loan src) ∧ ∀ j ∈ src.roots, Holds f j true


def Protects (g : Env) :=
  ∀ i, i < g.slots.size → (g.ty i).isLoan → forgettable (g.slot i) = false

theorem roots_bound (hit : g.roots i = some src) : i < g.slots.size := by
  by_cases bound : i < g.slots.size
  · exact bound
  have no := Nat.le_of_not_gt bound
  have vacant : g.slot i = default := by simp [Env.slot,Array.getElem?_eq_none no]
  unfold Env.roots at hit
  rw [vacant] at hit
  contradiction

theorem origin_indices {names : List String} {actual : Nat → Nat} (hit : origins names actual s = some src) :
    src.roots = s.roots.map (actual ∘ names.idxOf) := by
  unfold origins at hit
  obtain ⟨o,read,e⟩ := Option.map_eq_some.mp hit
  rw [←e,Slot.roots,read]
  cases o <;> simp [LoanOrigin.mapM,List.mapM_id,LoanOrigin.roots,Id.run,pure,bind,Function.comp_def]

theorem roots_indices (hit : g.roots i = some src) :
    src.roots = (g.slot i).roots.map (g.caller.slots.map (·.name)).idxOf := origin_indices hit

theorem RootsMatch.bound (roots : RootsMatch g (g.slot i)) (layout : g.slots = g.caller.slots.toArray)
    (source : g.roots i = some src) (parent : j ∈ src.roots) : j < g.slots.size := by
  by_cases data_ : (g.ty i).isLoan = false
  · exact (roots.parent layout data_ source parent).1
  have unscoped : (g.slot i).ty.scopedRoots? g.records = none := by
    change ¬(g.slot i).ty.isLoan = false at data_
    cases ty : (g.slot i).ty <;> rw [ty] at data_ <;> first | contradiction | rfl
  rw [roots_indices source] at parent
  obtain ⟨name,member,rfl⟩ := List.mem_map.mp parent
  rw [RootsMatch,unscoped] at roots
  have some_ : (g.slot i).origins.isSome := by simpa [Env.roots,origins] using show (g.roots i).isSome from by rw [source]; rfl
  have present : name ∈ g.caller.slots.map (·.name) := by
    have arg {p} (read : g.caller.args.find? (·.name == name) = some p) :
        name ∈ g.caller.slots.map (·.name) := by
      have eq := List.find?_some read
      exact List.mem_map.mpr ⟨p,List.mem_append_left _ (List.mem_of_find?_eq_some read),eq_of_beq eq⟩
    rcases (roots some_).2.2.2 with result | local_
    · obtain ⟨p,read,_⟩ := result.2 _ member
      exact arg read
    obtain ⟨_,all⟩ := Bool.and_eq_true_iff.mp local_
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all _ member) with read | named
    · cases h : g.caller.args.find? (·.name == name) with
      | none => simp [h] at read
      | some p => exact arg h
    cases h : g.caller.locals.find? (·.name == name) with
    | none => simp [h] at named
    | some p =>
      have eq := List.find?_some h
      exact List.mem_map.mpr ⟨p,List.mem_append_right _ (List.mem_of_find?_eq_some h),eq_of_beq eq⟩
  simpa [layout] using List.idxOf_lt_length present

private theorem occupied_image (v : Option Roots) : occupied (v.elim .live .loan) := by cases v <;> rfl

theorem at_entry (bound : i < g.slots.size) :
    (entry g)[i]? = some (if (g.slot i).live then (g.roots i).elim .live .loan else .vacant) := by simp [entry,Env.slot,bound]

theorem entrant (bound : i < g.slots.size) : Holds (entry g) i true ↔ (g.slot i).live := by
  rw [Holds,at_entry bound]
  cases (g.slot i).live
  · simp [Found,occupied]
  exact ⟨fun _ => rfl,fun _ => ⟨_,rfl,occupied_image _⟩⟩

private theorem find_unique {xs : List Slot} (names : (xs.map (·.name)).Nodup) (slot : s ∈ xs) :
    xs.find? (·.name == s.name) = some s := by
  induction xs with
  | nil => contradiction
  | cons head tail ih =>
    rcases List.mem_cons.mp slot with rfl | member
    · simp
    have no : (head.name == s.name) = false := by
      have ne : head.name ≠ s.name := fun eq => (List.nodup_cons.mp names).1 (List.mem_map.mpr ⟨s,member,eq.symm⟩)
      simp [ne]
    simpa [no] using ih (List.nodup_cons.mp names).2 member

theorem named_index {xs : List Slot} (unique : (xs.map (·.name)).Nodup) (member : s ∈ xs) :
    xs[(xs.map (·.name)).idxOf s.name]? = some s := byName (find_unique unique member)

theorem Signature.positioned (sig : Signature g) (layout : g.slots = g.caller.slots.toArray) : Positioned g (entry g) := by
  intro i src owns origins_ active
  have bound := roots_bound origins_
  have live := (entrant bound).mp active
  constructor
  · simp [at_entry bound,live,origins_]
  intro j parent
  rw [roots_indices origins_] at parent
  obtain ⟨name,hit,rfl⟩ := List.mem_map.mp parent
  have args := (sig.2.2.2.2.2.2.2 _ (g.member bound)).2.2.2
  by_cases param : i < g.caller.args.length
  · rw [if_pos param] at args
    obtain ⟨t,formal,rfl,present,_⟩ := args.2 name hit
    have names : (g.caller.slots.map (·.name)).Nodup := by simpa [layout] using sig.2.1
    have indexed := named_index names (List.mem_append_left _ formal)
    have inside := (List.getElem?_eq_some_iff.mp indexed).1
    refine (entrant (by simpa [layout] using inside)).mpr ?_
    simpa [Env.slot,layout,indexed] using present
  rw [if_neg param] at args
  obtain ⟨init,read⟩ := Option.isSome_iff_exists.mp (args.1.trans live)
  have legal := args.2
  rw [read] at legal
  have window : (g.ty i).isView := ByteSource.view legal
  cases ty : g.ty i <;> rw [ty] at window owns <;> contradiction

end Vive.Core.Typing
