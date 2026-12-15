-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Membership
import Vive.Analysis.Tables
import Vive.Core.ScalarInputs.Forwarding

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

/-- Each use records the target parameter and whether its argument was
    supplied without a window. Keep duplicates in dispatch order. -/
private abbrev Use := Formal × Bool

private def positions (ws : List CallWindow) := Std.HashSet.ofList (ws.map (·.position))

private theorem positions_eq (ws : List CallWindow) (j) :
    (positions ws).contains j = ws.any (·.position == j) := by
  apply Bool.eq_iff_iff.mpr
  simp [positions,Std.HashSet.contains_ofList,List.any_eq_true]

private def calls : Instr → List (Nat × Use)
  | .step (.call name _ args windows) .. =>
    let selected := positions windows
    args.mapIdx fun j a => (a,(name,j), !selected.contains j)
  | _ => []

private def primitive? : Instr → Option Op
  | .step (.call ..) .. => none
  | .step op .. => some op
  | _ => none

private abbrev keep (i : Nat) (u : Nat × Use) := if u.1 == i then some u.2 else none

private def addUse (enqueue : Enqueue) (todo : List Formal) (u : Use) := enqueue todo u.1

private def allowed (has : Formal → Bool) (u : Use) := has u.1 && u.2

private theorem next_eq (ins : Instr) (i) (enqueue) (todo) :
    ((calls ins).filterMap (keep i)).foldl (addUse enqueue) todo = forward i enqueue todo ins := by
  unfold forward
  split
  · rename_i name ts args ws y n
    simp only [calls,List.mapIdx_eq_zipIdx_map,List.foldl_filterMap,List.foldl_map]
    congr 1
    funext queue pair
    obtain ⟨a,j⟩ := pair
    by_cases h : a = i <;> simp [keep,addUse,h]
  · rw [calls.eq_2] <;> first | rfl | assumption

private theorem allows_eq (ins : Instr) (i) (xs : List Formal) :
    (((calls ins).filterMap (keep i)).all (allowed xs.contains) &&
      (primitive? ins).all (formalKeeps d i)) = permits d xs i ins := by
  unfold calls
  split
  · rename_i name ts args ws y n
    simp only [primitive?,Option.all_none,Bool.and_true,permits,permitsWith,List.mapIdx_eq_zipIdx_map,
      List.all_filterMap,List.all_map]
    congr 1
    funext pair
    obtain ⟨a,j⟩ := pair
    by_cases h : a = i <;> simp [keep,allowed,bne,positions_eq,h]
  · rename_i other
    unfold permits permitsWith
    split <;> first | exact (other _ _ _ _ _ _ rfl).elim | simp [primitive?, *]

private theorem next_all (code : List Instr) (i) (e) (todo) :
    ((code.flatMap calls).filterMap (keep i)).foldl (addUse e) todo =
      code.foldl (forward i e) todo := by
  rw [List.filterMap_flatMap,List.flatMap,List.foldl_flatten,List.foldl_map]
  simp only [next_eq]

private theorem allows_all (code : List Instr) (i) (xs : List Formal) :
    (((code.flatMap calls).filterMap (keep i)).all (allowed xs.contains) &&
      (code.filterMap primitive?).all (formalKeeps d i)) = code.all (permits d xs i) := by
  rw [List.filterMap_flatMap,List.all_flatMap,List.all_filterMap (f := primitive?)]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,List.all_eq_true,←allows_eq,forall_and]
  rfl

structure Worker where
  follow : Nat → Enqueue → List Formal → List Formal
  valid : (Formal → Bool) → Nat → Bool

private theorem known_keeps (ok : (written true op).any (!·.contains i)) : formalKeeps d i op := by
  unfold formalKeeps
  split <;> try contradiction
  cases h : written true op <;> simp_all [primitiveKeeps]

private theorem primitive_eq (d : Proc) (rest : List Op) (width i : Nat) :
    ((i < width && (rest.foldlM (collectWrites width (written true)) {}).any (!·.contains i)) ||
      rest.all (formalKeeps d i)) = rest.all (formalKeeps d i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  apply or_iff_right_of_imp
  rintro ⟨inside,kept⟩
  rw [collectWrites_eq inside] at kept
  have all := (Bool.and_eq_true_iff.mp kept).2
  exact List.all_eq_true.mpr fun op h => known_keeps (List.all_eq_true.mp all op h)

/-- Number each call and collect the direct writes once per worker.
    Unknown effects and potentially modified inputs use the full test. -/
private def indexedWorker (q : CheckedProc) : Worker :=
  let code := q.code.toList
  let uses := Analysis.groupRows (code.flatMap calls) id
  let rest := code.filterMap primitive?
  let slots := q.decl.args.toArray
  let writes := rest.foldlM (collectWrites slots.size (written true)) {}
  withAllowedSlots slots q fun permitsSlot =>
    { follow := fun i e todo => (uses.getD i []).foldl (addUse e) todo
      valid := fun has i => permitsSlot i && ((uses.getD i []).all (allowed has) &&
        ((i < slots.size && writes.any (!·.contains i)) || rest.all (formalKeeps q.decl i))) }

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
    Analysis.groupRows_eq,List.map_id,withAllowedSlots_eq,next_all,Array.foldl_toList]

private theorem validate_eq (p : Checked) (xs : List Formal) :
    (prepare p).validate xs.contains = (fun k => validates p xs k (Forwarding.indexed p)) := by
  funext k
  rw [Index.validate,validates,lookup_eq]
  cases (Forwarding.indexed p).find? k.1 <;> try rfl
  simp only [Option.map,Option.any_some,indexedWorker,primitive_eq,Std.HashMap.getD_eq_getD_getElem?,
    Analysis.groupRows_eq,List.map_id,withAllowedSlots_eq,allows_all,Array.all_toList]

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
