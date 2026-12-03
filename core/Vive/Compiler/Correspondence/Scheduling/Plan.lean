-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Order
import Vive.Core.Reference.Scheduler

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

/-- The two instructions perform corresponding work and resume at
    related locations. Only an unstarted conditional fork uses its
    ordinary refusal edge. -/
inductive Rule (p : Checked) (names : List String) (a b : CheckedProc) (i j : Nat)
    (R : Location) : Prop where
  | jump (left : a.code[i]? = some (.jump dst)) (right : b.code[j]? = some (.jump dst'))
      (next : R dst dst')
  | ret (left : a.code[i]? = some (.ret ok)) (right : b.code[j]? = some (.ret ok))
  | fault (left : a.code[i]? = some .fault) (right : b.code[j]? = some .fault)
  | work (left : a.code[i]? = some (.step op y n)) (right : b.code[j]? = some (.step op y' n'))
      (ordinary : op ≠ .joinStart) (call : Call names a b i j op) (yes : R y y') (no : R n n')
  | fork (left : a.code[i]? = some (.step .joinStart x n))
      (right : b.code[j]? = some (.step .joinStart x' n'))
      (one : Parallel.site a i = .ok s) (two : Parallel.site b j = .ok t)
      (workers : Fork p names a b i j s t)
      (no : (metadata a i).totalFork = false → R n n')
      (joined : ∀ u v, R (s.continuation u v) (t.continuation u v))

private structure Obligation (F : Location → Prop) where
  exits : List (Nat × Nat)
  close : ∀ {R}, (∀ x ∈ exits, R x.1 x.2) → F R

private def describe (p : Checked) (names : List String) (a b : CheckedProc) (i j : Nat) :
    Result (Obligation (Rule p names a b i j)) := do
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
          if workers : Fork p names a b i j s t then
            let joins := [(s.both,t.both),(s.leftOnly,t.leftOnly),(s.rightOnly,t.rightOnly),(s.neither,t.neither)]
            let exits := if (metadata a i).totalFork then joins else (n,n')::joins
            return ⟨exits,fun k => .fork (by rwa [join] at left) (by rwa [join] at paired)
              one two workers (fun h => k (n,n') (by simp [exits,h])) (fun u v => by
                apply k (s.continuation u v,t.continuation u v)
                cases u <;> cases v <;> unfold exits <;> split <;> simp [joins,Parallel.Site.continuation])⟩
          throw (mismatch "worker grants or arguments")
        | .error e,_ | _,.error e => throw e
      else
        if call : Call names a b i j op then
          return ⟨[(y,y'),(n,n')],fun k => .work left paired join call
            (k (y,y') (by simp)) (k (n,n') (by simp))⟩
        throw (mismatch "call grants")
    throw (mismatch "operations")
  | _,_ => throw (mismatch "instructions")

private def edges (p : Checked) (names : List String) (a b : CheckedProc) (point : Nat × Nat) :=
  (describe p names a b point.1 point.2).map (·.exits)

abbrev Point (p : Checked) (names : List String) (a b : CheckedProc) (i j : Nat) :=
  Reach [(0,0)] (edges p names a b) (i,j)

structure Body (p : Checked) (names : List String) (a b : CheckedProc) : Prop where
  header : Header a b
  entered : a.decl.nativeLeaf = none → ∀ i j, Point p names a b i j →
    Rule p names a b i j (Point p names a b)

private def body (p : Checked) (names : List String) (a b : CheckedProc) :
    Result (PLift (Body p names a b)) := do
  if same : Header a b then
    if foreign : a.decl.nativeLeaf.isSome then return ⟨⟨same,fun h => by simp [h] at foreign⟩⟩
    match scan : reachableFromRoots [(0,0)] (edges p names a b) with
    | .error e => throw e
    | .ok pairs =>
      return ⟨⟨same,fun _ i j reached => by
        obtain ⟨_,coverage,closed⟩ := reachableFromRoots_exact scan
        obtain ⟨cs,move,inside⟩ := closed (i,j) ((coverage _).mpr reached)
        cases got : describe p names a b i j with
        | error _ => simp [edges,got,Except.map] at move
        | ok fact =>
          simp only [edges,got,Except.map,Except.ok.injEq] at move
          exact fact.close (fun x member => (coverage x).mp (inside x (move ▸ member)))⟩⟩
  else throw s!"{a.decl.name}: scheduler frames or native identities differ"

abbrev Covered (p q : Checked) (names : List String) (name : String) :=
  ∃ a b, p.findProc? name = some a ∧ q.findProc? name = some b ∧ Body p names a b

private def allBodies (p q : Checked) (names : List String) :
    (rest : List String) → Result (PLift (∀ n ∈ rest, Covered p q names n))
  | [] => .ok ⟨by simp⟩
  | n :: ns => do
    match before : p.findProc? n, after : q.findProc? n with
    | some a,some b =>
      let one ← body p names a b
      let more ← allBodies p q names ns
      return ⟨List.forall_mem_cons.mpr ⟨⟨a,b,before,after,one.down⟩,more.down⟩⟩
    | _,_ => throw s!"missing scheduled procedure '{n}'"

structure Certificate (p q : Checked) (root : String) where
  names : List String
  entry : root ∈ names
  local_ : localWorker p root
  lookup : ∀ n ∈ names, Covered p q names n

def certify (p q : Checked) (root : String) : Result (Certificate p q root) := do
  let names := p.procs.map (·.decl.name)
  if inside : root ∈ names ∧ localWorker p root then
    return ⟨names,inside.1,inside.2,(←allBodies p q names names).down⟩
  throw s!"missing local scheduler entry '{root}'"

end Vive.Compiler.Correspondence.Scheduling
