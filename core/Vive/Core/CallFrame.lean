-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ScalarInputs.Forwarding
import Vive.Analysis.Flow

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

def bodies (p : Checked) : Bodies :=
  let byName := Thunk.mk fun _ => p.proceduresByName
  fun n => do
    let q ← byName.get[n]?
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

def closed (lookup : Bodies) (plan : Plan) := plan.toList.all (checks lookup plan)

def validates (p : Checked) (plan : Plan) := closed (bodies p) plan

/-- Only follow operands that could affect a sparse table or a compact cursor. -/
private def forwards (code : Array Instr) (wanted : Nat → Bool) : List Formal :=
  code.foldl (init := []) fun out instr =>
    match instr with
    | .step (.call name _ args _) .. => args.zipIdx.foldl (init := out) fun acc (a,j) =>
        if wanted a then (name,j) :: acc else acc
    | _ => out

def demands (code : Array Instr) : List Formal :=
  let tracked := code.foldl (init := ({} : Std.HashSet Nat)) fun slots instr =>
    match instr with
    | .step (.sinit i (.lit _)) .. | .step (.compactKeep i _) .. => slots.insert i
    | _ => slots
  if tracked.isEmpty then [] else forwards code tracked.contains

/-- Missing bodies and overwritten inputs eliminate dependent promises.
    Recursive forwarding can survive only if its entire cycle closes. -/
private def candidates (lookup : Bodies) (needs : List Formal) : Plan := Id.run do
  let mut pending := needs
  let mut seen : Std.HashSet Formal := {}
  let mut callers : Std.HashMap Formal (List Formal) := {}
  let mut formals := []
  let mut plan : Plan := {}
  while true do
    let key :: rest := pending | break
    pending := rest
    if seen.contains key then continue
    seen := seen.insert key
    let some code := lookup key.1 | continue
    formals := key :: formals
    plan := (plan.insert (key.1,key.2,true)).insert (key.1,key.2,false)
    for child in forwards code (· == key.2) do
      callers := callers.alter child fun parents => some (key :: parents.getD [])
      pending := child :: pending
  -- Revisit a caller only when it loses evidence. Each formal can lose
  -- at most two claims, even in a cycle or a wide forwarding graph.
  pending := formals
  while true do
    let key :: rest := pending | break
    pending := rest
    seen := seen.erase key
    let mut changed := false
    for side in [true,false] do
      let claim := (key.1,key.2,side)
      if plan.contains claim && !checks lookup plan claim then
        plan := plan.erase claim
        changed := true
    if changed then
      for parent in callers.getD key [] do
        unless seen.contains parent do
          seen := seen.insert parent
          pending := parent :: pending
  return plan

/-- The search is a proposal. Recheck every surviving claim against the
    final plan independently of worklist order. -/
def inferFrom (lookup : Bodies) (needs : List Formal) : Plan :=
  if needs.isEmpty then {} else
  let plan := candidates lookup needs
  if closed lookup plan then plan else {}

def infer (p : Checked) : Plan :=
  inferFrom (bodies p) (p.procs.flatMap fun q => demands q.code)

/-- Admission cache keys include only outcomes used at these call sites. -/
def projected (plan : Plan) (needs : List Formal) : List Claim :=
  needs.flatMap fun (name,i) => [(name,i,true),(name,i,false)].filter plan.contains

theorem inferredFrom_valid (p : Checked) (needs : List Formal) :
    validates p (inferFrom (bodies p) needs) = true := by
  have empty : validates p {} = true := by
    apply List.all_eq_true.mpr
    intro k member
    simp at member
  simp only [inferFrom]
  split
  · exact empty
  · split
    · assumption
    · exact empty

theorem inferred_valid (p : Checked) : validates p (infer p) = true :=
  inferredFrom_valid p _

end Vive.Core.CallFrame
