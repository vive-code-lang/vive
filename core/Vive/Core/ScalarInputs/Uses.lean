-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Membership
import Vive.Analysis.Tables
import Vive.Core.ScalarInputs.Plan

namespace Vive.Core.ScalarInputs

private def mark (size : Nat) (changed : Std.HashSet Nat) (i : Nat) :=
  if i < size then changed.insert i else changed

private theorem mark_eq (lt : i < size) (xs : List Nat) (start : Std.HashSet Nat) :
    (xs.foldl (mark size) start).contains i = (start.contains i || xs.contains i) := by
  induction xs generalizing start with
  | nil => simp
  | cons j xs ih =>
    rw [List.foldl_cons,ih]
    by_cases h : j = i
    · simp [mark,h,lt]
    · by_cases inside : j < size <;> simp [mark,Ne.symm h,beq_eq_false_iff_ne.mpr h,inside,Std.HashSet.contains_insert]

/-- Record only writes within the argument prefix. An unknown operand
    footprint leaves the per-input checks in charge. -/
@[inline] def collectWrites (size : Nat) (writes : α → Option (List Nat))
    (changed : Std.HashSet Nat) (x : α) : Option (Std.HashSet Nat) :=
  (writes x).map (·.foldl (mark size) changed)

theorem collectWrites_eq (lt : i < size) (xs : List α) (writes : α → Option (List Nat)) (start : Std.HashSet Nat) :
    (xs.foldlM (collectWrites size writes) start).any (!·.contains i) =
      (!start.contains i && xs.all fun x => (writes x).any (!·.contains i)) := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    cases h : writes x <;> simp [List.foldlM_cons,collectWrites,h,ih,mark_eq lt,Bool.and_assoc]

namespace Forwarded

private def calls : Instr → List (Nat × Formal)
  | .step (.call name _ args _) .. => args.mapIdx fun j a => (a,(name,j))
  | _ => []

private abbrev keep (i : Nat) (u : Nat × Formal) := if u.1 == i then some u.2 else none

private theorem next_eq (ins : Instr) (i) (enqueue) (todo) :
    ((calls ins).filterMap (keep i)).foldl enqueue todo = forward i enqueue todo ins := by
  unfold forward
  split
  · rename_i name ts args ws y n
    simp only [calls,List.mapIdx_eq_zipIdx_map,List.foldl_filterMap,List.foldl_map]
    congr 1
    funext queue pair
    obtain ⟨a,j⟩ := pair
    by_cases h : a = i <;> simp [keep,h]
  · rw [calls.eq_2] <;> first | rfl | assumption

private theorem next_all (code : List Instr) (i) (e) (todo) :
    ((code.flatMap calls).filterMap (keep i)).foldl e todo =
      code.foldl (forward i e) todo := by
  rw [List.filterMap_flatMap,List.flatMap,List.foldl_flatten,List.foldl_map]
  simp only [next_eq]

structure Worker where
  follow : Nat → Enqueue → List Formal → List Formal
  valid : (Formal → Bool) → Nat → Bool

private def rows (q : CheckedProc) :=
  q.code.foldl (retainWords q.decl) (inputRows q fun _ => true)

private def admitted (rs : FormalPlan.Rows) (has : Formal → Bool) (i : Nat) :=
  rs[i]?.join.any (·.all has)

open FormalPlan.Rows (Ready)

private theorem admitted_iff (rs : FormalPlan.Rows) (has : Formal → Bool) (i : Nat) :
    admitted rs has i ↔ Ready (has ·) rs i := by
  unfold admitted Ready
  cases rs[i]? with
  | none => simp
  | some r => cases r <;> simp [List.all_eq_true]

private theorem start_iff (q : CheckedProc) :
    Ready p (inputRows q fun _ => true) i ↔ eligible q i := by
  simp only [inputRows,withAllowedSlots_eq,Ready,Array.getElem?_mapIdx,List.getElem?_toArray]
  cases hit : q.decl.args[i]? with
  | none => simp [eligible,Foreign.retainedInput,hit]
  | some _ => cases eligible q i <;> simp

private theorem rows_eq (q : CheckedProc) (has : Formal → Bool) (i) :
    admitted (rows q) has i = (eligible q i && q.code.all (permitsWith (formalKeeps q.decl) has i)) := by
  apply Bool.eq_iff_iff.mpr
  rw [admitted_iff,rows,←Array.foldl_toList,FormalPlan.Rows.process (retainWords q.decl)
    (fun ins => permitsWith (formalKeeps q.decl) has i ins) (fun xs op => retainWords_ready xs op has),start_iff]
  simp only [Bool.and_eq_true,←Array.all_toList,List.all_eq_true]

/-- Follow all uses in dispatch order, even for an input that a write
    disqualifies. Eligible inputs use the native planner's call rules. -/
private def indexedWorker (q : CheckedProc) : Worker :=
  let uses := Analysis.groupRows (q.code.toList.flatMap calls) id
  { follow := fun i e todo => (uses.getD i []).foldl e todo, valid := admitted (rows q) }

/-- Materialize only the procedures visited by the forwarding search. -/
abbrev Index := Std.HashMap String (Thunk Worker)

def prepare (p : Checked) : Index :=
  p.indexByName fun q => Thunk.mk fun _ => indexedWorker q

private def Index.lookup (index : Index) (n : String) : Option Worker :=
  index[n]?.map (·.get)

private theorem lookup_eq (p : Checked) (n) :
    (prepare p).lookup n = ((Forwarding.indexed p).find? n).map indexedWorker := by
  change _ = (p.proceduresByName[n]?).map indexedWorker
  rw [Index.lookup,prepare,Checked.indexByName_eq,Checked.proceduresByName_eq]
  cases p.findProc? n <;> simp [Thunk.get]

private def Index.visit (idx : Index) (key : Formal) (e : Enqueue) (todo : List Formal) :=
  (idx.lookup key.1).elim todo fun q => q.follow key.2 e todo

private def Index.validate (idx : Index) (has : Formal → Bool) (key : Formal) :=
  (idx.lookup key.1).any fun q => q.valid has key.2

private theorem visit_eq (p : Checked) : (prepare p).visit = visit (Forwarding.indexed p) := by
  funext k e t
  rw [Index.visit,visit,lookup_eq]
  cases (Forwarding.indexed p).find? k.1 <;> try rfl
  simp only [Option.map,Option.elim,indexedWorker,Std.HashMap.getD_eq_getD_getElem?,
    Analysis.groupRows_eq,List.map_id,next_all,Array.foldl_toList]

private theorem validate_eq (p : Checked) (xs : List Formal) :
    (prepare p).validate xs.contains = (fun k => validates p xs k (Forwarding.indexed p)) := by
  funext k
  rw [Index.validate,validates,lookup_eq]
  cases (Forwarding.indexed p).find? k.1 <;> try rfl
  simp only [Option.map,Option.any_some,indexedWorker,rows_eq,permits]

def Index.plan (idx : Index) (ctx : Forwarding p) (key : Formal) :=
  collectWith ctx idx.visit ctx.bound.get [key] []

theorem plan_eq (p : Checked) (key : Formal) :
    (prepare p).plan (.indexed p) key = forwardingPlan p key (.indexed p) := by
  unfold Index.plan
  rw [visit_eq]
  rfl

def Index.preserves (idx : Index) (p : Checked) (ctx : Forwarding p) (q : CheckedProc) (i : Nat) :=
  let key := (q.decl.name,i)
  let formals := idx.plan ctx key
  (Analysis.withMembers formals.length formals fun has => has key && formals.all (idx.validate has)) ||
    ((ctx.specializations q.decl.name).isEmpty && readOnly q i)

theorem preserves_eq (p : Checked) (q : CheckedProc) (i : Nat) :
    (prepare p).preserves p (.indexed p) q i = preserves p q i (.indexed p) := by
  simp only [Index.preserves,plan_eq,Analysis.withMembers,validate_eq,preserves,Id.run,pure]
  exact Bool.or_comm _ _

end Forwarded
end Vive.Core.ScalarInputs
