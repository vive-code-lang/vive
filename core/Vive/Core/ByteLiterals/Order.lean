-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals

/-! The model collects distinct payloads in declaration order before
    assigning indices to slots. The compiler registers and relocates
    each descriptor in one pass. -/
namespace Vive.Core.ByteLiterals.Order

/-- Register each distinct payload in order of first occurrence. -/
def register (pool : Pool) (x : Payload) : Pool := if x ∈ pool then pool else pool.push x

def collect (pool : Pool) (xs : List Payload) : Pool := xs.foldl register pool

@[simp] theorem collect_nil : collect pool [] = pool := rfl
@[simp] theorem collect_cons : collect pool (x :: xs) = collect (register pool x) xs := rfl
@[simp] theorem collect_append : collect pool (xs ++ ys) = collect (collect pool xs) ys := List.foldl_append

@[simp] theorem mem_register : x ∈ register pool y ↔ x ∈ pool ∨ x = y := by
  unfold register
  split
  · rename_i present
    exact ⟨Or.inl, fun h => h.elim id (fun eq => eq ▸ present)⟩
  · exact Array.mem_push

@[simp] theorem mem_collect : x ∈ collect pool xs ↔ x ∈ pool ∨ x ∈ xs := by
  induction xs generalizing pool with
  | nil => simp
  | cons a as ih => simp [ih, or_assoc]

theorem collect_unique (h : pool.toList.Nodup) : (collect pool xs).toList.Nodup := by
  induction xs generalizing pool with
  | nil => exact h
  | cons x tail ih =>
    rw [collect_cons]
    apply ih
    unfold register
    split
    · exact h
    · rename_i absent
      rw [Array.push_eq_append_singleton]
      simp only [Array.toList_append, List.Nodup, List.pairwise_append]
      refine ⟨h, by simp, ?_⟩
      simp
      exact fun y m eq => absent (eq ▸ m)

theorem indexed {pool : Pool} (h : x ∈ pool) : pool[pool.idxOf x]? = some x := by
  have found : pool.findIdx? (· == x) = some (pool.idxOf x) :=
    Array.findIdx?_eq_some_iff_findIdx_eq.mpr ⟨Array.idxOf_lt_length h,rfl⟩
  obtain ⟨live, same, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
  rw [Array.getElem?_eq_getElem live, beq_iff_eq.mp same]

theorem register_index (pool : Pool) (x : Payload) : (register pool x).idxOf x = pool.idxOf x := by
  unfold register
  split
  · rfl
  · rename_i absent
    rw [Array.push_eq_append_singleton, Array.idxOf_append, if_neg absent, Array.idxOf_eq_size absent]
    simp [Array.idxOf, Array.findIdx]

theorem collect_index {pool : Pool} (h : x ∈ pool) : (collect pool xs).idxOf x = pool.idxOf x := by
  induction xs generalizing pool with
  | nil => rfl
  | cons a as ih =>
    rw [collect_cons, ih (mem_register.mpr (.inl h))]
    unfold register
    split
    · rfl
    · rw [Array.push_eq_append_singleton, Array.idxOf_append, if_pos h]

private def Indexed (r : Regions) :=
  ∀ x, r.first[x]? = if x ∈ r.data then some (r.data.idxOf x) else none

private theorem inserted (good : Indexed r) (bytes : Payload) :
    Indexed ⟨register r.data bytes, r.first.insertIfNew bytes r.data.size⟩ := by
  intro x
  have seen : bytes ∈ r.first ↔ bytes ∈ r.data := by
    rw [Std.HashMap.mem_iff_contains, Std.HashMap.contains_eq_isSome_getElem?, good bytes]
    split <;> simp_all
  simp only [Std.HashMap.getElem?_insertIfNew, beq_iff_eq, seen, good x, mem_register]
  by_cases same : bytes = x
  · subst bytes
    rw [register_index]
    by_cases h : x ∈ r.data <;> simp [h, Array.idxOf_eq_size]
  by_cases h : x ∈ r.data
  · have stable : (register r.data bytes).idxOf x = r.data.idxOf x := collect_index (xs := [bytes]) h
    simp [h, stable, same]
  simp [h, same, Ne.symm same]

private def Produces (result : α × Regions) (x : α) (pool : Pool) :=
  ∃ out, result = (x, out) ∧ out.data = pool ∧ Indexed out

private theorem assign (r : Regions) (bytes : Payload) (good : Indexed r) :
    Produces (r.register bytes) (r.data.idxOf bytes) (register r.data bytes) := by
  refine ⟨_, ?_, rfl, inserted good bytes⟩
  have both : r.first.getThenInsertIfNew? bytes r.data.size =
      (r.first[bytes]?, r.first.insertIfNew bytes r.data.size) :=
    Prod.ext Std.HashMap.getThenInsertIfNew?_fst Std.HashMap.getThenInsertIfNew?_snd
  simp only [Regions.register, both, good bytes]
  by_cases h : bytes ∈ r.data <;> simp [register, h, Array.idxOf_eq_size]

/-- A region assigned to an item is stable under later registrations. -/
private def Stable (values : α → List Payload) (reindex : Pool → α → α) :=
  ∀ (x : α) (pool : Pool) (more : List Payload),
    (∀ value ∈ values x, value ∈ pool) → reindex (collect pool more) x = reindex pool x

/-- When each item registers its literals and emits one descriptor,
    the loop computes the final pool in source order. The resulting
    descriptors match indexing all the items in that final pool. -/
private theorem batch {values : α → List Payload} {reindex : Pool → α → α}
    (stable : Stable values reindex) (step : α → StateM Regions α)
    (run : ∀ x r, Indexed r → let next := collect r.data (values x)
      Produces ((step x).run r) (reindex next x) next)
    (items : List α) (good : Indexed r) :
    let final := collect r.data (items.flatMap values)
    Produces ((items.mapM step).run r) (items.map (reindex final)) final := by
  induction items generalizing r with
  | nil => exact ⟨r, rfl, rfl, good⟩
  | cons x xs ih =>
    obtain ⟨next, one, bound, mapped⟩ := run x r good
    obtain ⟨last, later, final, ok⟩ := ih mapped
    rw [bound] at later final
    have same := stable x (collect r.data (values x)) (xs.flatMap values) (fun _ h => mem_collect.mpr (.inr h))
    simp only [List.flatMap_cons, collect_append, List.map_cons, same]
    refine ⟨last, ?_, final, ok⟩
    simp [List.mapM_cons, StateT.run_bind, StateT.run_pure, one, later]

def values (s : Slot) : List Payload := (s.byteLiteral.map (·.data)).toList

def literals (q : CheckedProc) := q.decl.locals.flatMap values

def contents (p : Checked) := p.procs.flatMap literals

/-- Interning replaces only the region of a literal descriptor. -/
def reindex (pool : Pool) (s : Slot) : Slot :=
  match s.byteLiteral with
  | none => s
  | some b => {s with byteSource := some (.literal {b with region := pool.idxOf b.data})}

def relocate (pool : Pool) (q : CheckedProc) : CheckedProc :=
  {q with decl := {q.decl with locals := q.decl.locals.map (reindex pool)}}

def finalPool (p : Checked) := if contents p = [] then p.byteData else collect #[] (contents p)

private theorem stable_slot : Stable values reindex := by
  intro s pool more stored
  unfold reindex
  cases e : s.byteLiteral with
  | none => rfl
  | some b =>
    dsimp only
    rw [collect_index (stored b.data (by simp [values, e]))]

private theorem stable_proc : Stable literals relocate := by
  intro q pool more stored
  have same : q.decl.locals.map (reindex (collect pool more)) = q.decl.locals.map (reindex pool) :=
    List.map_inj_left.mpr fun s m => stable_slot s pool more (fun v h => stored v (List.mem_flatMap.mpr ⟨s,m,h⟩))
  unfold relocate
  rw [same]

private theorem no_values (s : Slot) : values s = [] ↔ s.byteLiteral = none := by
  cases h : s.byteLiteral <;> simp [values, h]

private theorem missing (q : CheckedProc) :
    q.decl.locals.any (·.byteLiteral.isSome) = false ↔ literals q = [] := by
  simp [literals, List.flatMap_eq_nil_iff, no_values]

private theorem empty (p : Checked) :
    p.procs.any (fun q => q.decl.locals.any (·.byteLiteral.isSome)) = false ↔ contents p = [] := by
  simp [contents, List.flatMap_eq_nil_iff, ←missing]

private theorem relocate_empty (h : literals q = []) : relocate pool q = q := by
  have same : q.decl.locals.map (reindex pool) = q.decl.locals := by
    calc
      _ = q.decl.locals.map id := List.map_inj_left.mpr fun s m => by
        simp [reindex, (no_values s).mp (List.flatMap_eq_nil_iff.mp h s m)]
      _ = _ := List.map_id _
  simp only [relocate, same]

private theorem procs_empty (h : contents p = []) : p.procs.map (relocate pool) = p.procs := by
  calc
    _ = p.procs.map id := List.map_inj_left.mpr fun q m => relocate_empty (List.flatMap_eq_nil_iff.mp h q m)
    _ = _ := List.map_id _

private theorem slot_run (s : Slot) (r : Regions) (good : Indexed r) :
    let next := collect r.data (values s)
    Produces ((ByteLiterals.internSlot s).run r) (reindex next s) next := by
  cases lit : s.byteLiteral with
  | none =>
    simp only [StateT.run, internSlot, values, reindex, lit, Option.map_none, Option.toList_none, collect_nil]
    exact ⟨r, rfl, rfl, good⟩
  | some b =>
    obtain ⟨out, one, data, ok⟩ := assign r b.data good
    refine ⟨out, ?_, ?_, ok⟩
    · simp [StateT.run, internSlot, values, reindex, lit, one, register_index]
    · simpa [values, lit] using data

private theorem proc_run (q : CheckedProc) (r : Regions) (good : Indexed r) :
    let next := collect r.data (literals q)
    Produces ((ByteLiterals.internProc q).run r) (relocate next q) next := by
  unfold ByteLiterals.internProc
  split
  · obtain ⟨out, slots, data, ok⟩ := batch stable_slot _ slot_run q.decl.locals good
    exact ⟨out, by simp [slots, literals, relocate], data, ok⟩
  · rename_i no
    have absent := (missing q).mp (Bool.eq_false_iff.mpr no)
    simp only [absent, collect_nil, relocate_empty absent]
    exact ⟨r, rfl, rfl, good⟩

/-- The single-pass production interner is equivalent to first collecting
    all payloads, then assigning their indices in the final pool. -/
theorem intern_eq (p : Checked) :
    ByteLiterals.intern p = {p with byteData := finalPool p, procs := p.procs.map (relocate (finalPool p))} := by
  unfold ByteLiterals.intern finalPool
  by_cases none : contents p = []
  · simp [(empty p).mpr none, none, procs_empty none]
  · have any := Bool.ne_false_iff.mp (mt (empty p).mp none)
    have initial : Indexed {} := by simp [Indexed]
    obtain ⟨out, workers, data, _⟩ := batch stable_proc _ proc_run p.procs initial
    simp only [if_neg none, any, if_true, workers, data]
    rfl

@[simp] theorem reindex_literal (s : Slot) :
    (reindex pool s).byteLiteral = s.byteLiteral.map (fun b => {b with region := pool.idxOf b.data}) := by
  unfold reindex
  cases h : s.byteLiteral with
  | none => exact h
  | some b => rfl

end Vive.Core.ByteLiterals.Order
