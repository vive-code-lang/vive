-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ScalarInputs.Forwarding

namespace Vive.Core.ScalarInputs.Forwarded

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
    args.zipIdx.map fun (a,j) => (a,(name,j), !selected.contains j)
  | _ => []

private def other : Instr → Bool
  | .step (.call ..) .. => false
  | _ => true

private def keep (i : Nat) (u : Nat × Use) := if u.1 == i then some u.2 else none

private def index (uses : List (Nat × Use)) : Std.HashMap Nat (List Use) :=
  uses.foldr (fun (i,u) m => m.insert i (u :: m.getD i [])) {}

private theorem index_eq (uses) (i) : (index uses).getD i [] = uses.filterMap (keep i) := by
  induction uses with
  | nil => simp [index]
  | cons p rest ih =>
    obtain ⟨j,u⟩ := p
    rw [index,List.foldr_cons,←index,List.filterMap_cons]
    by_cases h : j = i <;> simp [keep,h,Std.HashMap.getD_insert,ih]

private def addUse (enqueue : Enqueue) (todo : List Formal) (u : Use) := enqueue todo u.1

private def allowed (xs : List Formal) (u : Use) := xs.contains u.1 && u.2

private theorem next_eq (ins : Instr) (i) (enqueue) (todo) :
    ((calls ins).filterMap (keep i)).foldl (addUse enqueue) todo = forward i enqueue todo ins := by
  unfold forward
  split
  · rename_i name ts args ws y n
    simp only [calls]
    generalize args.zipIdx = as
    induction as generalizing todo with
    | nil => rfl
    | cons h t ih =>
      obtain ⟨a,j⟩ := h
      by_cases eq : a = i <;> simp [keep,eq,addUse] at * <;> apply ih
  · rw [calls.eq_2] <;> first | rfl | assumption

private theorem allows_eq (ins : Instr) (i) (xs) :
    (((calls ins).filterMap (keep i)).all (allowed xs) &&
      (!other ins || permits xs i ins)) = permits xs i ins := by
  unfold calls
  split
  · rename_i name ts args ws y n
    simp only [other,Bool.not_false,Bool.true_or,Bool.and_true,permits,positions_eq]
    generalize args.zipIdx = as
    induction as with
    | nil => rfl
    | cons h t ih =>
      obtain ⟨a,j⟩ := h
      by_cases eq : a = i
      · simp [eq,keep,allowed] at *; rw [ih]
      · simp [bne,beq_eq_false_iff_ne.mpr eq,keep] at *; exact ih
  · rw [other.eq_2] <;> first | assumption | simp

private theorem next_all (code : List Instr) (i) (e) (todo) :
    ((code.flatMap calls).filterMap (keep i)).foldl (addUse e) todo =
      code.foldl (forward i e) todo := by
  induction code generalizing todo with
  | nil => rfl
  | cons h t ih => rw [List.flatMap_cons,List.filterMap_append,List.foldl_append,next_eq,ih,List.foldl_cons]

private theorem allows_all (code : List Instr) (i) (xs) :
    (((code.flatMap calls).filterMap (keep i)).all (allowed xs) &&
      (code.filter other).all (permits xs i)) = code.all (permits xs i) := by
  induction code with
  | nil => rfl
  | cons h t ih =>
    rw [List.flatMap_cons,List.filterMap_append,List.all_append,List.all_cons,←ih,←allows_eq h]
    cases eq : other h <;> simp [eq,Bool.and_assoc,Bool.and_left_comm]

structure Worker where
  follow : Nat → Enqueue → List Formal → List Formal
  valid : List Formal → Nat → Bool

private def worker (q : CheckedProc) : Worker :=
  { follow := fun i e todo => q.code.foldl (forward i e) todo
    valid := fun xs i => eligible q i && q.code.all (permits xs i) }

private def allowedSlots (slots : Array Slot) (q : CheckedProc) :=
  if q.decl.nativeLeaf.isSome || q.decl.isMethod then eligible q
  else fun i => slots[i]?.any fun a => a.live && a.ty.isScalar

private theorem slots_eq (q : CheckedProc) : allowedSlots q.decl.args.toArray q = eligible q := by
  unfold allowedSlots
  split
  · rfl
  · rename_i h
    simp only [Bool.or_eq_true,not_or] at h
    funext i
    simp [eligible,h.1,h.2]

/-- Number each call once. Non-call instructions retain their original
    preservation test, including operations without a known write set. -/
private def indexedWorker (q : CheckedProc) : Worker :=
  let code := q.code.toList
  let uses := index (code.flatMap calls)
  let rest := code.filter other
  let slots := q.decl.args.toArray
  { follow := fun i e todo => (uses.getD i []).foldl (addUse e) todo
    valid := fun xs i => allowedSlots slots q i && ((uses.getD i []).all (allowed xs) && rest.all (permits xs i)) }

private theorem worker_eq (q : CheckedProc) : indexedWorker q = worker q := by
  simp only [indexedWorker,worker,index_eq,slots_eq,next_all,allows_all,Array.foldl_toList,Array.all_toList]

/-- Materialize only the procedures visited by the forwarding search. -/
abbrev Index := Std.HashMap String (Thunk Worker)

def prepare (p : Checked) : Index :=
  p.procs.foldr (fun q m => m.insert q.decl.name ⟨fun _ => indexedWorker q⟩) {}

private def Index.lookup (index : Index) (n : String) : Option Worker :=
  index[n]?.map (·.get)

private theorem lookup_eq (p : Checked) (n) :
    (prepare p).lookup n = ((Forwarding.indexed p).find? n).map worker := by
  change _ = (p.proceduresByName[n]?).map worker
  unfold Index.lookup prepare Checked.proceduresByName
  induction p.procs with
  | nil => simp
  | cons q qs ih =>
    by_cases h : q.decl.name = n
    · simp [h,Std.HashMap.getElem?_insert,Thunk.get,worker_eq]
    · simpa [h,Std.HashMap.getElem?_insert] using ih

private def Index.visit (idx : Index) (key : Formal) (e : Enqueue) (todo : List Formal) :=
  (idx.lookup key.1).elim todo fun q => q.follow key.2 e todo

private def Index.validate (idx : Index) (xs : List Formal) (key : Formal) :=
  (idx.lookup key.1).any fun q => q.valid xs key.2

private theorem visit_eq (p : Checked) : (prepare p).visit = visit (Forwarding.indexed p) := by
  funext k e t
  rw [Index.visit,visit,lookup_eq]
  cases (Forwarding.indexed p).find? k.1 <;> rfl

private theorem validate_eq (p : Checked) (xs) :
    (prepare p).validate xs = (fun k => validates p xs k (Forwarding.indexed p)) := by
  funext k
  rw [Index.validate,validates,lookup_eq]
  cases (Forwarding.indexed p).find? k.1 <;> rfl

def Index.preserves (idx : Index) (p : Checked) (ctx : Forwarding p) (key : Formal) :=
  let formals := collectWith p idx.visit ctx.bound.get [key] []
  formals.contains key && formals.all (idx.validate formals)

theorem covered (p : Checked) (q : CheckedProc) (i : Nat)
    (ok : (prepare p).preserves p (Forwarding.indexed p) (q.decl.name,i)) :
    preserves p q i (Forwarding.indexed p) := by
  unfold Index.preserves at ok
  simp only [visit_eq,validate_eq] at ok
  exact Bool.or_eq_true_iff.mpr (.inr ok)

end Vive.Core.ScalarInputs.Forwarded
