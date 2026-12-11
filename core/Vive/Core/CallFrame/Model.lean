-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
import Vive.ControlFlow.Reachable
import Vive.Core.ScalarInputs.Forwarding
import Vive.Analysis.Reachable.Fold

namespace Vive.Core.CallFrame

/-- The named formal retains its whole input on the specified ordinary exit. -/
abbrev Claim := String × Nat × Bool
abbrev Plan := Std.HashSet Claim
abbrev Formal := String × Nat
abbrev Bodies := String → Option (Array Instr)

/-- Interchangeable or opaque bodies cannot promise preservation by inspection. -/
def body? (methods : MethodTable) (d : Proc) (code : Array Instr) : Option (Array Instr) :=
  if d.nativeLeaf.isSome || d.isMethod || d.linkageOrigin.isSome ||
      (methods.lookup d.name).isSome then none else some code

/-- Each traversal shares a lazy index. The partial application captures
    the thunk before the traversal supplies individual names. -/
@[macro_inline] def bodies (p : Checked) : Bodies :=
  lookup p.methods (Thunk.mk fun _ => p.proceduresByName)
where
  lookup (methods : MethodTable) (index : Thunk (Std.HashMap String CheckedProc)) (n : String) := do
    let q ← index.get[n]?
    body? methods q.decl q.code

/-- Check every occurrence of an actual, including forwarded captures. An
    unrelated window cannot replace the descriptor of a plain formal. -/
def keeps (plan : Plan) (i : Nat) (ok : Bool) : Op → Bool
  | .call name _ args windows => Analysis.Indexed.all args fun j a =>
      a != i || (plan.contains (name,j,ok) && !windows.any (·.position == j))
  -- Taking a shared address creates a descriptor without replacing its root.
  | .borrow dst .. => i != dst
  | op =>
    match Range.writtenSlots ok op with
    | some changed => !changed.contains i
    | none => ScalarInputs.primitiveKeeps i op

/-- The provider supplies opaque protocol signals. For ordinary
    operations only a possible refusal contributes a path. -/
def canRefuse : Op → Bool
  | .protocol _ => true
  | op => op.canTakeFailure

theorem allowed {op : Op} (h : op.canTakeFailure) : canRefuse op := by
  unfold canRefuse
  split <;> first | rfl | exact h

def advance (code : Array Instr) (plan : Plan) (i pc : Nat) (held : Bool) : List (Nat × Bool) :=
  match code[pc]? with
  | some (.jump dst) => [(dst,held)]
  | some (.step op yes no) =>
    (yes,held && keeps plan i true op) :: (if canRefuse op then [(no,held && keeps plan i false op)] else [])
  | _ => []

open Analysis.Reachable

/-- Two states per PC suffice. Both possible outcomes are considered even if
    only one of them retains the actual. -/
def edges (code : Array Instr) (plan : Plan) (i : Nat) (at_ : Nat × Bool) :=
  Except.ok (ε := String) (advance code plan i at_.1 at_.2)

def intact (code : Array Instr) (ok : Bool) (at_ : Nat × Bool) : Bool :=
  match code[at_.1]? with
  | some (.ret b) => b != ok || at_.2
  | some _ => true
  | none => false

/-- A visited state pairs the instruction with whether it still holds the input. -/
@[inline] def pointIndex (pt : Nat × Bool) : Nat :=
  2 * pt.1 + pt.2.toNat

def checks (lookup : Bodies) (plan : Plan) (key : Claim) : Bool :=
  (lookup key.1).any fun code =>
    ControlFlow.allIndexed (2 * code.size) pointIndex [(0,true)]
      (fun pt => advance code plan key.2.1 pt.1 pt.2) (intact code key.2.2)

def closed (lookup : Bodies) (plan : Plan) := plan.toList.all (checks lookup plan)

def validates (p : Checked) (plan : Plan) := closed (bodies p) plan

/-- Visit forwarding occurrences in call and operand order. A single
    actual may occupy more than one formal position. -/
@[inline] def forwardsWith (code : Array Instr) (select : String → List Nat → α) (wanted : α → Nat → Bool) :
    List Formal :=
  code.toList.flatMap fun
    | .step (.call name _ args _) .. =>
      let slots := select name args
      Analysis.Indexed.filterMap args fun j a => if wanted slots a then some (name,j) else none
    | _ => []

def forwards (code : Array Instr) (wanted : Nat → Bool) : List Formal :=
  forwardsWith code (fun _ _ => wanted) id

def track (slots : Std.HashSet Nat) : Instr → Std.HashSet Nat
  | .step (.sinit i (.lit _)) .. | .step (.compactKeep i _) .. => slots.insert i
  | _ => slots

def tracked (code : Array Instr) := code.foldl track {}

def demands (code : Array Instr) : List Formal :=
  let slots := tracked code
  if slots.isEmpty then [] else forwards code slots.contains

def children (lookup : Bodies) (k : Formal) :=
  (lookup k.1).elim [] (fun code => forwards code (· == k.2))

abbrev Parents := Std.HashMap Formal (List Formal)

def exits (k : Formal) : List Claim := [(k.1,k.2,true),(k.1,k.2,false)]
def formal (k : Claim) : Formal := (k.1,k.2.1)

@[inline] def addParents (back : Parents) (parent : Formal) (targets : List Formal) :=
  targets.foldl (fun back child => back.alter child fun old => some (parent :: old.getD [])) back

def parents (lookup : Bodies) (work : List Formal) : Parents :=
  work.foldl (fun back key => addParents back key (children lookup key)) {}

/-- The scheduling index affects which claim we check next. It has no
    authority to add or invalidate a claim. -/
def revisit (back : Parents) (k : Claim) (todo : List Claim) (queued : Plan) :=
  (back.getD (formal k) []).foldl (init := (todo,queued)) fun acc parent =>
    (exits parent).foldl (init := acc) fun (rest,seen) key =>
      if seen.contains key then (rest,seen) else (key::rest,seen.insert key)

private theorem smaller (p : Plan) (h : k ∈ p) : (p.erase k).size < p.size := by
  have live := Std.HashSet.isEmpty_eq_false_iff_exists_mem.mpr ⟨k,h⟩
  rw [Std.HashSet.isEmpty_eq_size_eq_zero,beq_eq_false_iff_ne] at live
  rw [Std.HashSet.size_erase,if_pos h]
  omega

/-- Rechecking a failed claim schedules both outcomes of each parent. -/
def drain (lookup : Bodies) (back : Parents) (plan : Plan) (pending : List Claim) (queued : Plan) : Plan :=
  match pending with
  | [] => plan
  | k::ks =>
    if _bad : k ∈ plan ∧ checks lookup plan k = false then
      let rest := revisit back k ks (queued.erase k)
      drain lookup back (plan.erase k) rest.1 rest.2
    else drain lookup back plan ks (queued.erase k)
termination_by (plan.size,pending.length)
decreasing_by
  · exact Prod.Lex.left _ _ (smaller _ _bad.1)
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)

private def settle (lookup : Bodies) (plan : Plan) : Plan :=
  match _found : plan.toList.find? (fun k => !checks lookup plan k) with
  | none => plan
  | some k => settle lookup (plan.erase k)
termination_by plan.size
decreasing_by exact smaller _ (Std.HashSet.mem_toList.mp (List.mem_of_find?_eq_some _found))

/-- Finalize a solver with a caller-supplied reverse index. -/
def solve (lookup : Bodies) (back : Parents) (plan : Plan) (pending : List Claim) (queued : Plan) :=
  settle lookup (drain lookup back plan pending queued)

theorem solve_closed : closed lookup (solve lookup back plan todo queued) := by
  have finish (p : Plan) : closed lookup (settle lookup p) := by
    fun_induction settle lookup p
    · rename_i h
      rw [settle,h]
      simpa [closed,List.all_eq_true,List.find?_eq_none] using h
    · rename_i h ih
      rw [settle,h]; exact ih
  exact finish _

theorem settled (ok : closed lookup (drain lookup back plan todo queued)) :
    solve lookup back plan todo queued = drain lookup back plan todo queued := by
  have h : (drain lookup back plan todo queued).toList.find? (fun k => !checks lookup (drain lookup back plan todo queued) k) = none := by
    simpa [closed,List.all_eq_true,List.find?_eq_none] using ok
  rw [solve,settle,h]

def discovery (lookup : Bodies) (needs : List Formal) :=
  reachableFromRoots needs fun k => .ok (children lookup k)

/-- Expand each formal once. Its forwarding occurrences provide both the next
    formals to visit and the reverse edges for later rechecks. -/
def discoveryIndex (lookup : Bodies) (needs : List Formal) : List Formal × Parents :=
  match foldFromRoots needs (row lookup) (fun r => .ok r.2) record ([],{}) with
  | .ok out => (out.value.1.reverse,out.value.2)
  | .error _ => ([],{})
where
  @[inline] row (lookup : Bodies) (key : Formal) := (key,children lookup key)
  @[inline] record (acc : List Formal × Parents) (r : Formal × List Formal) :=
    (r.1 :: acc.1,addParents acc.2 r.1 r.2)

def inferFrom (lookup : Bodies) (needs : List Formal) : Plan :=
  if needs.isEmpty then {} else
  let (work,back) := discoveryIndex lookup needs
  let claims := work.flatMap exits
  let plan := Std.HashSet.ofList claims
  drain lookup back plan claims plan

def infer (p : Checked) : Plan :=
  inferFrom (bodies p) (p.procs.flatMap fun q => demands q.code)

/-- Admission cache keys include only outcomes used at these call sites. -/
def projected (plan : Plan) (needs : List Formal) : List Claim :=
  needs.flatMap fun (name,i) => [(name,i,true),(name,i,false)].filter plan.contains

end Vive.Core.CallFrame
