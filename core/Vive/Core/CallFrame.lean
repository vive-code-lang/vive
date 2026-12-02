-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ScalarInputs.Forwarding
import Vive.Analysis.Flow

namespace Vive.Core.CallFrame

/-- The named formal retains its whole input on the specified ordinary exit. -/
abbrev Claim := String × Nat × Bool
abbrev Plan := List Claim
abbrev Bodies := String → Option (Array Instr)

/-- Interchangeable or opaque bodies cannot promise preservation by inspection. -/
def body? (methods : MethodTable) (d : Proc) (code : Array Instr) : Option (Array Instr) :=
  if d.nativeLeaf.isSome || d.isMethod || d.linkageOrigin.isSome ||
      (methods.lookup d.name).isSome then none else some code

def bodies (p : Checked) : Bodies := fun n => do
  let q ← p.findProc? n
  body? p.methods q.decl q.code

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

def advance (code : Array Instr) (plan : Plan) (i pc : Nat) (held : Bool) : List (Nat × Bool) :=
  match code[pc]? with
  | some (.jump dst) => [(dst,held)]
  | some (.step op yes no) =>
    [(yes,held && keeps plan i true op),(no,held && keeps plan i false op)]
  | _ => []

/-- Intersect incoming paths at each join. Only paths reaching the selected
    exit contribute, including the refusal of a callee after earlier edits. -/
def checks (lookup : Bodies) (plan : Plan) (key : Claim) : Bool :=
  (lookup key.1).any fun code =>
    (Analysis.forward code.size true Bool.and (advance code plan key.2.1)).any fun held =>
      code.toList.zipIdx.all fun (instr,pc) =>
        match instr with
        | .ret ok => ok != key.2.2 || (held[pc]?).join != some false
        | _ => true

def validates (p : Checked) (plan : Plan) := plan.all (checks (bodies p) plan)

/-- Only follow operands that could affect a sparse table or a compact cursor. -/
private def forwards (code : Array Instr) (slots : List Nat) : List (String × Nat) :=
  if slots.isEmpty then [] else code.foldl (init := []) fun out instr =>
    match instr with
    | .step (.call name _ args _) .. => args.zipIdx.foldl (init := out) fun acc (a,j) =>
        if slots.contains a then (name,j) :: acc else acc
    | _ => out

def demands (code : Array Instr) : List (String × Nat) :=
  forwards code (code.foldl (init := []) fun slots instr =>
    match instr with
    | .step (.sinit i (.lit _)) .. | .step (.compactKeep i _) .. => i :: slots
    | _ => slots)

/-- Missing bodies and overwritten inputs eliminate dependent promises.
    Recursive forwarding can survive only if its entire cycle closes. -/
def prune (lookup : Bodies) : Nat → Plan → Plan
  | 0, _ => []
  | n+1, plan =>
    let next := plan.filter (checks lookup plan)
    if next == plan then plan else prune lookup n next

private def candidates (lookup : Bodies) (needs : List (String × Nat)) : Plan := Id.run do
  let mut pending := needs
  let mut seen : Std.HashSet (String × Nat) := {}
  let mut plan := []
  while true do
    let (name,i) :: rest := pending | break
    pending := rest
    if seen.contains (name,i) then continue
    seen := seen.insert (name,i)
    let some code := lookup name | continue
    plan := (name,i,true) :: (name,i,false) :: plan
    pending := forwards code [i] ++ pending
  return plan

def inferFrom (lookup : Bodies) (needs : List (String × Nat)) : Plan :=
  let proposed := candidates lookup needs
  prune lookup (proposed.length+1) proposed

def infer (p : Checked) : Plan :=
  inferFrom (bodies p) (p.procs.flatMap fun q => demands q.code)

private theorem pruned (lookup : Bodies) (fuel : Nat) (plan : Plan) :
    let out := prune lookup fuel plan
    out.all (checks lookup out) = true := by
  induction fuel generalizing plan with
  | zero => rfl
  | succ n ih =>
    simp only [prune]
    split
    · rename_i same
      apply List.all_eq_true.mpr
      intro k member
      have seen : k ∈ plan.filter (checks lookup plan) := by rw [beq_iff_eq.mp same]; exact member
      exact (List.mem_filter.mp seen).2
    · exact ih _

theorem inferredFrom_valid (p : Checked) (needs : List (String × Nat)) :
    validates p (inferFrom (bodies p) needs) = true :=
  pruned _ _ _

theorem inferred_valid (p : Checked) : validates p (infer p) = true :=
  pruned _ _ _

end Vive.Core.CallFrame
