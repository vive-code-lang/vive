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

private theorem next_all (code : Array Instr) (i : Nat) :
    (code.toList.flatMap calls).filterMap (keep i) = CallFrame.forwards code (· == i) := by
  rw [List.filterMap_flatMap]
  unfold CallFrame.forwards CallFrame.forwardsWith
  congr 1
  funext ins
  unfold calls
  split
  · simp only [Analysis.Indexed.filterMap,List.mapIdx_eq_zipIdx_map,List.filterMap_map]
    rfl
  · rename_i other
    split <;> first | exact (other _ _ _ _ _ _ rfl).elim | rfl

structure Worker where
  follow : Nat → List Formal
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
  let valid := withGrants q q.decl.args.length (fun has _ => has) fun _ => admitted (rows q)
  { follow := fun i => uses.getD i [], valid }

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

private def Index.visit (idx : Index) (key : Formal) :=
  (idx.lookup key.1).elim [] fun q => q.follow key.2

private def Index.validate (idx : Index) (has : Formal → Bool) (key : Formal) :=
  (idx.lookup key.1).any fun q => q.valid has key.2

private theorem visit_eq (p : Checked) : (prepare p).visit = visit (Forwarding.indexed p) := by
  funext k
  rw [Index.visit,visit,lookup_eq]
  cases (Forwarding.indexed p).find? k.1 <;> try rfl
  simp only [Option.map,Option.elim,indexedWorker,Std.HashMap.getD_eq_getD_getElem?,
    Analysis.groupRows_eq,List.map_id,next_all]

private theorem validate_eq (p : Checked) (xs : List Formal) :
    (prepare p).validate xs.contains = validatesWith (.indexed p) withGrant xs.contains := by
  funext k
  rw [Index.validate,validatesWith,lookup_eq]
  cases (Forwarding.indexed p).find? k.1 <;> try rfl
  simp only [Option.map,Option.any_some,indexedWorker,withGrant,withGrants,Analysis.withMembers]
  split
  · rename_i w hit
    simp only [hit]
  simp only [rows_eq]

def Index.plan (idx : Index) (ctx : Forwarding p) (key : Formal) :=
  (Frontier.closure ctx idx.visit key).1

theorem plan_eq (p : Checked) (key : Formal) :
    (prepare p).plan (.indexed p) key = forwardingPlan p key (.indexed p) := by
  unfold Index.plan
  rw [visit_eq]
  rfl

def Index.authorizes (idx : Index) (p : Checked) (ctx : Forwarding p) (q : CheckedProc) (i : Nat) :=
  let key := (q.decl.name,i)
  (Frontier.withPlan ctx idx.visit key fun xs has => has key && xs.all (idx.validate has)) ||
    ((ctx.specializations q.decl.name).isEmpty && readOnly q i)

theorem authorizes_eq (p : Checked) (q : CheckedProc) (i : Nat) :
    (prepare p).authorizes p (.indexed p) q i = through (.indexed p) q i (validatesWith (.indexed p) withGrant) := by
  simp only [Index.authorizes,Frontier.withPlan,visit_eq,validate_eq,through]
  exact Bool.or_comm _ _

end Forwarded
end Vive.Core.ScalarInputs
