-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Compiler.ByteLiterals.Pool

/-! The compiler assigns a shared region to each payload in procedure
    order and then local-slot order. The pool includes raw bytes, so
    equal decoded operands share an index regardless of their spelling. -/
namespace ViveProofs.Compiler.ByteLiterals
open Vive.Core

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

private theorem yes_of (h : x ≠ false) : x = true := by cases x <;> simp_all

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

/-- The single-pass production interner is equivalent to first collecting
    all payloads, then assigning their indices in the final pool. -/
theorem intern_eq (p : Checked) :
    ByteLiterals.intern p = {p with byteData := finalPool p, procs := p.procs.map (relocate (finalPool p))} := by
  unfold ByteLiterals.intern
  dsimp only [Id.run]
  by_cases none : contents p = []
  · simp [(empty p).mpr none, finalPool, none, procs_empty none]
  · have any := yes_of (mt (empty p).mp none)
    simp only [finalPool, if_neg none, any, if_true, pure_bind]
    rw [batch stable_proc]
    · simp [contents]
    · intro q state
      dsimp only
      by_cases no : literals q = []
      · simp [(missing q).mpr no, no, relocate_empty no]
      · have yes := yes_of (mt (missing q).mp no)
        simp only [yes, Bool.not_true, Bool.false_eq_true, if_false, pure_bind]
        rw [batch stable_slot]
        · simp [literals, relocate]
        · intro s st
          dsimp only
          cases e : s.byteLiteral with
          | none => simp [values, e, reindex]
          | some b =>
            have index : (st.fst.findIdx? (· == b.data)).getD st.fst.size = st.fst.idxOf b.data := rfl
            simp [values, e, reindex, index, register_index]

            by_cases h : b.data ∈ st.fst
            · simp [register, h, Nat.ne_of_lt (Array.idxOf_lt_length h)]
            · simp [register, h, Array.idxOf_eq_size h]

@[simp] theorem reindex_literal (s : Slot) :
    (reindex pool s).byteLiteral = s.byteLiteral.map (fun b => {b with region := pool.idxOf b.data}) := by
  unfold reindex
  cases h : s.byteLiteral with
  | none => exact h
  | some b => rfl

@[simp] theorem values_reindex : values (reindex pool s) = values s := by
  simp [values, Function.comp_def]

@[simp] theorem reindex_twice : reindex another (reindex pool s) = reindex another s := by
  rw [reindex, reindex_literal]
  cases hit : s.byteLiteral <;> simp [reindex, hit]

@[simp] theorem literals_relocate : literals (relocate pool q) = literals q := by
  simp [literals, relocate, List.flatMap_map]

@[simp] theorem relocate_twice : relocate another (relocate pool q) = relocate another q := by
  simp [relocate, List.map_map, Function.comp_def]

@[simp] theorem intern_contents : contents (ByteLiterals.intern p) = contents p := by
  rw [intern_eq]
  simp [contents, List.flatMap_map]

@[simp] theorem intern_pool : (ByteLiterals.intern p).byteData = finalPool p := by rw [intern_eq]

@[simp] theorem intern_final : finalPool (ByteLiterals.intern p) = finalPool p := by
  rw [finalPool, intern_contents, intern_pool]
  by_cases h : contents p = [] <;> simp [h, finalPool]

/-- A repeat pass after linking or specialization has no effect once
    the program uses canonical region indices. -/
theorem idempotent (p : Checked) : ByteLiterals.intern (ByteLiterals.intern p) = ByteLiterals.intern p := by
  rw [intern_eq (ByteLiterals.intern p), intern_final, intern_eq]
  simp [List.map_map, Function.comp_def]

theorem pool_spec (h : contents p ≠ []) :
    (ByteLiterals.intern p).byteData.toList.Nodup ∧
      ∀ x, x ∈ (ByteLiterals.intern p).byteData ↔ x ∈ contents p := by
  rw [intern_pool, finalPool, if_neg h]
  exact ⟨collect_unique (by simp), fun _ => by simp⟩

/-- Membership concerns the slots that initialize the procedure frame. -/
def Contains (p : Checked) (b : ByteLiteral) :=
  ∃ q ∈ p.procs, ∃ s ∈ q.decl.locals, s.byteLiteral = some b

def Linked (p : Checked) := ∀ b, Contains p b → b.data ∈ p.byteData ∧ b.region = p.byteData.idxOf b.data

theorem Contains.content (h : Contains p b) : b.data ∈ contents p := by
  obtain ⟨q,m,s,n,v⟩ := h
  exact List.mem_flatMap.mpr ⟨q,m,List.mem_flatMap.mpr ⟨s,n,by simp [values, v]⟩⟩

theorem linked (p : Checked) : Linked (ByteLiterals.intern p) := by
  intro b h
  have kept := h.content
  rw [intern_contents] at kept
  have alive : contents p ≠ [] := fun eq => by simp [eq] at kept
  refine ⟨((pool_spec alive).2 _).mpr kept, ?_⟩
  rw [intern_eq] at h
  obtain ⟨q,m,s,n,v⟩ := h
  obtain ⟨origin,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨slot,_,rfl⟩ := List.mem_map.mp n
  rw [reindex_literal] at v
  cases hit : slot.byteLiteral <;> simp [hit] at v
  cases v
  rw [intern_pool]

theorem Linked.lookup (h : Linked p) (m : Contains p b) : p.byteData[b.region]? = some b.data := by
  rw [(h b m).2]
  exact indexed (h b m).1

/-- Two literal descriptors share a region exactly when they contain
    equal bytes, even in distinct procedures. -/
theorem Linked.shared_iff (h : Linked p) (left : Contains p a) (right : Contains p b) :
    a.region = b.region ↔ a.data = b.data := by
  constructor
  · intro eq
    have found := h.lookup left
    rw [eq, h.lookup right] at found
    exact Option.some.inj found.symm
  · intro eq
    rw [(h _ left).2, (h _ right).2, eq]

end ViveProofs.Compiler.ByteLiterals
