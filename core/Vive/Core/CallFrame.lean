-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ScalarInputs.Forwarding
import Vive.Analysis.Flow
import Vive.Analysis.Reachable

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
  | .call name _ args windows => args.zipIdx.all fun (a,j) =>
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

def checks (lookup : Bodies) (plan : Plan) (key : Claim) : Bool :=
  (lookup key.1).any fun code =>
    (reachableFromRoots [(0,true)] (edges code plan key.2.1)).toOption.any
      (·.all (intact code key.2.2))

def closed (lookup : Bodies) (plan : Plan) := plan.toList.all (checks lookup plan)

def validates (p : Checked) (plan : Plan) := closed (bodies p) plan

/-- Only follow operands that could affect a sparse table or a compact cursor. -/
def forwards (code : Array Instr) (wanted : Nat → Bool) : List Formal :=
  code.toList.flatMap fun instr =>
    match instr with
    | .step (.call name _ args _) .. =>
      args.zipIdx.filterMap fun (a,j) => if wanted a then some (name,j) else none
    | _ => []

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

def parents (lookup : Bodies) (work : List Formal) : Parents := Id.run do
  let mut back := {}
  for key in work do
    for child in children lookup key do
      back := back.alter child fun old => some (key :: old.getD [])
  return back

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

/-- Remove only refuted claims. Each requeue loses a claim; the final
    scan establishes closure independently of the scheduling index. -/
def solve (lookup : Bodies) (back : Parents) (plan : Plan) (pending : List Claim) (queued : Plan) : Plan :=
  match pending with
  | [] =>
    match _found : plan.toList.find? (fun k => !checks lookup plan k) with
    | none => plan
    | some k => solve lookup back (plan.erase k) [] {}
  | k::ks =>
    if _bad : k ∈ plan ∧ checks lookup plan k = false then
      let rest := revisit back k ks (queued.erase k)
      solve lookup back (plan.erase k) rest.1 rest.2
    else solve lookup back plan ks (queued.erase k)
termination_by (plan.size,pending.length)
decreasing_by
  · exact Prod.Lex.left _ _ (smaller _ (Std.HashSet.mem_toList.mp (List.mem_of_find?_eq_some _found)))
  · exact Prod.Lex.left _ _ (smaller _ _bad.1)
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)

theorem solve_closed : closed lookup (solve lookup back plan todo queued) := by
  fun_induction solve lookup back plan todo queued
  · rename_i h
    rw [solve, h]
    simpa [closed,List.all_eq_true,List.find?_eq_none] using h
  · rename_i h ih
    rw [solve,h]; exact ih
  · rename_i h rest ih
    rw [solve,dif_pos h]; exact ih
  · rename_i h ih
    rw [solve,dif_neg h]; exact ih

def discovery (lookup : Bodies) (needs : List Formal) :=
  reachableFromRoots needs fun k => .ok (children lookup k)

def inferFrom (lookup : Bodies) (needs : List Formal) : Plan :=
  if needs.isEmpty then {} else
  let work := (discovery lookup needs).toOption.getD []
  let claims := work.flatMap exits
  let plan := Std.HashSet.ofList claims
  solve lookup (parents lookup work) plan claims plan

def infer (p : Checked) : Plan :=
  inferFrom (bodies p) (p.procs.flatMap fun q => demands q.code)

/-- Admission cache keys include only outcomes used at these call sites. -/
def projected (plan : Plan) (needs : List Formal) : List Claim :=
  needs.flatMap fun (name,i) => [(name,i,true),(name,i,false)].filter plan.contains

theorem inferredFrom_closed (lookup : Bodies) (needs : List Formal) :
    closed lookup (inferFrom lookup needs) = true := by
  have empty : closed lookup {} = true := by
    apply List.all_eq_true.mpr
    intro k member
    simp at member
  simp only [inferFrom]
  split
  · exact empty
  · exact solve_closed

theorem inferredFrom_valid (p : Checked) (needs : List Formal) :
    validates p (inferFrom (bodies p) needs) = true := inferredFrom_closed _ _

theorem inferred_valid (p : Checked) : validates p (infer p) = true :=
  inferredFrom_valid p _

end Vive.Core.CallFrame
