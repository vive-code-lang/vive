-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Order
import Vive.Core.Reference.Scheduler.Execution

/-!
For scheduler execution, a split is one dispatch. Visiting the three
private call instructions serially misses the grant partition, launch
refusal and join. Read the two worker bindings and every continuation
from the same sites as the interpreter. A point relates two PCs in a
pair of procedures; the numbering can differ across graphs.
-/
namespace Vive.Compiler.Correspondence.Scheduling
open Core Analysis.Reachable

/-- The bank interpreter reads these fields when updating or releasing
    the physical slots of a frame. -/
def bankLayout (d : Proc) : List (Nat × Ty × Bool) :=
  d.slots.zipIdx.map fun (s,i) => (i, s.ty, ValueInputs.retained d i)

abbrev Header (a b : CheckedProc) :=
  Link.SameFrame a.decl b.decl ∧ a.decl.name = b.decl.name ∧
    a.decl.nativeLeaf = b.decl.nativeLeaf ∧ bankLayout a.decl = bankLayout b.decl

deriving instance DecidableEq for Parallel.Arm

abbrev Location := Nat → Nat → Prop

/-- Source expansion can append instructions without a physical line. -/
def metadata (q : CheckedProc) (pc : Nat) := q.decl.body.getD pc default

theorem metadata_eq (q : CheckedProc) (pc : Nat) : q.decl.body[pc]! = metadata q pc :=
  Array.getElem!_eq_getD

def localWorker (p : Checked) (name : String) := (p.findProc? name).any (·.decl.nativeLeaf.isNone)

abbrev Fork (p : Checked) (names : List String) (a b : CheckedProc) (i j : Nat)
    (s t : Parallel.Site) :=
  s.left = t.left ∧ s.right = t.right ∧ s.left.name ∈ names ∧ s.right.name ∈ names ∧
    localWorker p s.left.name ∧ localWorker p s.right.name ∧
  (metadata a i).totalFork = (metadata b j).totalFork ∧
    (metadata a s.gate).grantCut = (metadata b t.gate).grantCut

def Call (names : List String) (a b : CheckedProc) (i j : Nat) : Op → Prop
  | .call n .. => n ∈ names ∧ (metadata a i).grantCut = (metadata b j).grantCut ∧
      (metadata a i).tailCall = (metadata b j).tailCall
  | _ => True

instance : Decidable (Call names a b i j op) := by unfold Call; split <;> infer_instance

/-- A clock comparison uses the very same ticks. An action comparison
    can absorb a finite sequence of unconditional jumps before an event. -/
inductive Pace where
  | clock
  | actions
  deriving DecidableEq

structure Scope where
  names : List String
  pace : Pace
  mayRefuse : String → Bool

/-- A non-native call without argument windows can take a refusal
    edge only when both aligned executions reach a refusal return. -/
def fallible (p q : Checked) (name : String) :=
  Alignment.refusal p p (.call name [] [] []) && Alignment.refusal q q (.call name [] [] [])

theorem fallible_symm : fallible p q = fallible q p := by
  funext n
  unfold fallible
  rw [Bool.and_comm]

def Scope.refusal (scope : Scope) : Op → Bool
  | op@(.scalar ..) | op@(.divmod ..) => op.canTakeFailure
  | .call name _ _ [] => scope.mayRefuse name
  | _ => true

/-- The two instructions perform corresponding work and resume at
    related locations. Only an unstarted conditional fork uses its
    ordinary refusal edge. -/
inductive Rule (p : Checked) (scope : Scope) (a b : CheckedProc) (i j : Nat)
    (R : Location) : Prop where
  | jump (left : a.code[i]? = some (.jump dst)) (right : b.code[j]? = some (.jump dst'))
      (next : R dst dst')
  | ret (left : a.code[i]? = some (.ret ok)) (right : b.code[j]? = some (.ret ok))
  | fault (left : a.code[i]? = some .fault) (right : b.code[j]? = some .fault)
  | work (left : a.code[i]? = some (.step op y n)) (right : b.code[j]? = some (.step op y' n'))
      (ordinary : op ≠ .joinStart) (call : Call scope.names a b i j op) (yes : R y y') (no : scope.refusal op → R n n')
  | fork (left : a.code[i]? = some (.step .joinStart x n))
      (right : b.code[j]? = some (.step .joinStart x' n'))
      (one : Parallel.site a i = .ok s) (two : Parallel.site b j = .ok t)
      (workers : Fork p scope.names a b i j s t)
      (no : (metadata a i).totalFork = false → R n n')
      (joined : ∀ u v, R (s.continuation u v) (t.continuation u v))

private structure Obligation (F : Location → Prop) where
  exits : List (Nat × Nat)
  close : ∀ {R}, (∀ x ∈ exits, R x.1 x.2) → F R

private def synchronize (p : Checked) (scope : Scope) (a b : CheckedProc) (i j : Nat) :
    Result (Obligation (Rule p scope a b i j)) := do
  let mismatch := fun part => s!"{a.decl.name} PC {i}/{j}: scheduler {part} differ"
  match left : a.code[i]?, right : b.code[j]? with
  | some (.jump x),some (.jump y) =>
    return ⟨[(x,y)],fun k => .jump left right (k (x,y) (by simp))⟩
  | some (.ret x),some (.ret y) =>
    if h : x = y then return ⟨[],fun _ => .ret left (by rwa [←h] at right)⟩
    throw (mismatch "returns")
  | some .fault,some .fault => return ⟨[],fun _ => .fault left right⟩
  | some (.step op y n),some (.step op' y' n') =>
    if same : op = op' then
      have paired : b.code[j]? = some (.step op y' n') := by rwa [same]
      if join : op = .joinStart then
        match one : Parallel.site a i, two : Parallel.site b j with
        | .ok s,.ok t =>
          if workers : Fork p scope.names a b i j s t then
            let joins := [(s.both,t.both),(s.leftOnly,t.leftOnly),(s.rightOnly,t.rightOnly),(s.neither,t.neither)]
            let exits := if (metadata a i).totalFork then joins else (n,n')::joins
            return ⟨exits,fun k => .fork (by rwa [join] at left) (by rwa [join] at paired)
              one two workers (fun h => k (n,n') (by simp [exits,h])) (fun u v => by
                apply k (s.continuation u v,t.continuation u v)
                cases u <;> cases v <;> unfold exits <;> split <;> simp [joins,Parallel.Site.continuation])⟩
          throw (mismatch "worker grants or arguments")
        | .error e,_ | _,.error e => throw e
      else
        if call : Call scope.names a b i j op then
          let exits := (y,y') :: (if scope.refusal op then [(n,n')] else [])
          return ⟨exits,fun k => .work left paired join call
            (k (y,y') (by simp [exits])) (fun fail => k (n,n') (by simp [exits,fail]))⟩
        throw (mismatch "call grants")
    throw (mismatch "operations")
  | _,_ => throw (mismatch "instructions")


def jumping (a : CheckedProc) (i : Nat) := a.code[i]? matches some (.jump _)

/-- A unilateral jump is allowed only if it leads to a non-jump
    instruction. If both sides are jumping, advance both of them. -/
inductive Motion (p : Checked) (scope : Scope) (a b : CheckedProc) (i j : Nat) (R : Location) : Prop where
  | same (rule : Rule p scope a b i j R)
  | left (allowed : scope.pace = .actions) (jump : a.code[i]? = some (.jump dst))
      (finite : jumping a (Alignment.head a i) = false) (other : jumping b j = false)
      (next : R dst j)
  | right (allowed : scope.pace = .actions) (jump : b.code[j]? = some (.jump dst))
      (finite : jumping b (Alignment.head b j) = false) (other : jumping a i = false)
      (next : R i dst)

private def describe (p : Checked) (scope : Scope) (a b : CheckedProc) (i j : Nat) :
    Result (Obligation (Motion p scope a b i j)) := do
  if loose : scope.pace = .actions then
    if other : jumping b j = false then
      match hit : a.code[i]? with
      | some (.jump dst) =>
        if finite : jumping a (Alignment.head a i) = false then
          return ⟨[(dst,j)],fun k => .left loose hit finite other (k (dst,j) (by simp))⟩
        throw s!"{a.decl.name} PC {i}/{j}: unmatched source jump cycle"
      | _ => pure ()
    if other : jumping a i = false then
      match hit : b.code[j]? with
      | some (.jump dst) =>
        if finite : jumping b (Alignment.head b j) = false then
          return ⟨[(i,dst)],fun k => .right loose hit finite other (k (i,dst) (by simp))⟩
        throw s!"{a.decl.name} PC {i}/{j}: unmatched target jump cycle"
      | _ => pure ()
  let sync ← synchronize p scope a b i j
  return ⟨sync.exits,fun guard => .same (sync.close guard)⟩

/-- A relation on locations is closed when each pair can advance by
    the scheduler rules into that same relation. Finite worklist reach
    is the relation chosen by the executable checker. -/
def Simulation (p : Checked) (scope : Scope) (a b : CheckedProc) (i j : Nat) :=
  ∃ R : Location, R i j ∧ ∀ i j, R i j → Motion p scope a b i j R

private def edges (p : Checked) (scope : Scope) (a b : CheckedProc) (point : Nat × Nat) :=
  (describe p scope a b point.1 point.2).map (·.exits)

private abbrev Point (p : Checked) (scope : Scope) (a b : CheckedProc) (i j : Nat) :=
  Reach [(0,0)] (edges p scope a b) (i,j)

structure Body (p : Checked) (scope : Scope) (a b : CheckedProc) : Prop where
  header : Header a b
  entered : a.decl.nativeLeaf = none → Simulation p scope a b 0 0

private def body (p : Checked) (scope : Scope) (a b : CheckedProc) :
    Result (PLift (Body p scope a b)) := do
  if same : Header a b then
    if foreign : a.decl.nativeLeaf.isSome then return ⟨⟨same,fun h => by simp [h] at foreign⟩⟩
    match scan : reachableFromRoots [(0,0)] (edges p scope a b) with
    | .error e => throw e
    | .ok pairs =>
      return ⟨⟨same,fun _ => ⟨Point p scope a b,.root (by simp),fun i j reached => by
        obtain ⟨_,coverage,closed⟩ := reachableFromRoots_exact scan
        obtain ⟨cs,move,inside⟩ := closed (i,j) ((coverage _).mpr reached)
        cases got : describe p scope a b i j with
        | error _ => simp [edges,got,Except.map] at move
        | ok fact =>
          simp only [edges,got,Except.map,Except.ok.injEq] at move
          exact fact.close (fun x member => (coverage x).mp (inside x (move ▸ member)))⟩⟩⟩
  else throw s!"{a.decl.name}: scheduler frames or native identities differ"

abbrev Covered (p q : Checked) (scope : Scope) (name : String) :=
  ∃ a b, p.findProc? name = some a ∧ q.findProc? name = some b ∧ Body p scope a b

private def allBodies (p q : Checked) (scope : Scope) :
    (rest : List String) → Result (PLift (∀ n ∈ rest, Covered p q scope n))
  | [] => .ok ⟨by simp⟩
  | n :: ns => do
    match before : p.findProc? n, after : q.findProc? n with
    | some a,some b =>
      let one ← body p scope a b
      let more ← allBodies p q scope ns
      return ⟨List.forall_mem_cons.mpr ⟨⟨a,b,before,after,one.down⟩,more.down⟩⟩
    | _,_ => throw s!"missing scheduled procedure '{n}'"

structure Certificate (p q : Checked) (root : String) (pace : Pace := .clock) where
  names : List String
  mayRefuse : String → Bool
  refusals : mayRefuse = fallible p q
  entry : root ∈ names
  local_ : localWorker p root
  lookup : ∀ n ∈ names, Covered p q ⟨names,pace,mayRefuse⟩ n

abbrev Certificate.scope (c : Certificate p q root pace) : Scope := ⟨c.names,pace,c.mayRefuse⟩

def certify (p q : Checked) (root : String) (pace : Pace := .clock) : Result (Certificate p q root pace) := do
  let names := p.procs.map (·.decl.name)
  if inside : root ∈ names ∧ localWorker p root then
    let mayRefuse := fallible p q
    return ⟨names,mayRefuse,rfl,inside.1,inside.2,(←allBodies p q ⟨names,pace,mayRefuse⟩ names).down⟩
  throw s!"missing local scheduler entry '{root}'"

end Vive.Compiler.Correspondence.Scheduling
