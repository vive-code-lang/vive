-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Primitive
import Vive.Analysis.Reachable
import Vive.Core.Check.Capabilities

namespace Vive.Core.Reference.Interleaving

def noGrants : Standard.Local := (([],{owned := {}}),none,none)
def plainCut : Standard.Cut := ((0,{}),.right,.right)

structure Parked where
  name : Option String
  before : Row
  actuals : List Nat
  yes : Nat
  no : Nat
  deriving DecidableEq, Hashable, Inhabited

def Parked.row (w : Parked) := vacate w.before w.actuals

structure Point where
  name : Option String
  pc : Nat
  row : Row
  stack : List Parked
  deriving DecidableEq, Hashable, Inhabited

def resolve (p : Checked) (worker : CheckedProc) : Option String → Result CheckedProc
  | none => .ok worker
  | some n => Machine.findProc p n

def inventory (row : Row) : List Parked → Row
  | [] => row
  | f :: fs => row ++ inventory f.row fs

def Point.start (p : Checked) (q : CheckedProc) : Point := ⟨none,0,initial p q,[]⟩

def Point.enter (a : Point) (name : String) (q : CheckedProc) (xs : List Nat) (yes no : Nat) : Point :=
  ⟨some name,0,withLocals q (pick a.row xs),⟨a.name,a.row,xs,yes,no⟩ :: a.stack⟩

def Parked.resume (k : Parked) (rest : List Parked) (row : Row) (ok : Bool) : Point :=
  ⟨k.name,if ok then k.yes else k.no,install k.row k.actuals row,rest⟩

/-- Check the *complete* owner and loan inventory, including suspended
    product payloads. Equal runtime values still have independent tokens. -/
def Conserves (entry row : Row) : Prop :=
  (tokens row).Perm (tokens entry) ∧ (tokens row).Nodup

instance (entry row : Row) : Decidable (Conserves entry row) := by unfold Conserves; infer_instance

def Cell.isPayload (c : Cell) := c matches .payload _

def Returns (d : Proc) (entry row : Row) (ok : Bool) : Prop :=
  (∀ i : Fin d.args.length,
    row[i.val]!.present = d.liveOnExit ok d.args[i] ∧
    (d.args[i].ty.isBorrowed = true → row[i.val]! = entry[i.val]!) ∧
    row[i.val]!.isPayload = false) ∧
  (∀ j : Fin row.size, (row[j.val]!).token.isSome = true → j.val < d.args.length) ∧
  (∀ j : Fin d.locals.length, d.locals[j].canForget = false → row[d.args.length+j.val]! = .empty)

instance (d entry row ok) : Decidable (Returns d entry row ok) := by unfold Returns; infer_instance

def successors (a : Point) (yes no : Nat) (edges : Edges) : List Point :=
  edges.map fun (ok,row) => {a with pc := if ok then yes else no,row}

inductive At (p : Checked) (q : CheckedProc) (entry : Row) (a : Point) : Instr → List Point → Prop where
  | jump : At p q entry a (.jump i) [{a with pc := i}]
  | step (legal : Rule entry a.row op edges) : At p q entry a (.step op yes no) (successors a yes no edges)
  | call (resolved : Machine.findProc p name = .ok callee)
      (plain : callee.decl.nativeLeaf.isSome = false)
      (vacant : callee.decl.locals.all (·.byteSource.isNone) = true)
      (cut : Capabilities.callCut q a.pc callee.decl = plainCut) :
      At p q entry a (.step (.call name types xs []) y n) [a.enter name callee xs y n]
  | returned (caller : a.stack = k :: rest) (result : Returns q.decl (pick k.before k.actuals) a.row ok) :
      At p q entry a (.ret ok) [k.resume rest a.row ok]
  | finish (root : a.stack = []) (result : Returns q.decl entry a.row ok) : At p q entry a (.ret ok) []

private def analyze (p : Checked) (q : CheckedProc) (entry : Row) (a : Point) :
    (ins : Instr) → Option {cs // At p q entry a ins cs}
  | .jump _ => some ⟨_,.jump⟩
  | .step (.call name _ _ []) .. => do
    guard (a.name != some name && !a.stack.any (fun k => k.name == some name))
    match resolved : Machine.findProc p name with
    | .error _ => none
    | .ok callee =>
      guard (!callee.decl.isMethod && (p.methods.lookup name).isNone)
      if valid : callee.decl.nativeLeaf.isSome = false ∧ callee.decl.locals.all (·.byteSource.isNone) = true ∧
          Capabilities.callCut q a.pc callee.decl = plainCut then
        return ⟨_,.call resolved valid.1 valid.2.1 valid.2.2⟩
      none
  | .step op .. => (classify entry a.row op).map fun rule => ⟨_,.step rule.property⟩
  | .ret ok => match stack : a.stack with
    | [] => if h : Returns q.decl entry a.row ok then some ⟨_,.finish stack h⟩ else none
    | k :: _ => if h : Returns q.decl (pick k.before k.actuals) a.row ok then some ⟨_,.returned stack h⟩ else none
  | .fault => none

structure ValidAt (p : Checked) (q : CheckedProc) (entry : Row) (i : Point) (xs : List Point) : Prop where
  conserved : Conserves entry (inventory i.row i.stack)
  code : ∃ f ins, resolve p q i.name = .ok f ∧ f.code[i.pc]? = some ins ∧ At p f entry i ins xs

private def checkAt (p : Checked) (q : CheckedProc) (entry : Row) (i : Point) :
    Option {xs // ValidAt p q entry i xs} := do
  if ok : Conserves entry (inventory i.row i.stack) then
    match callee : resolve p q i.name with
    | .error _ => none
    | .ok f =>
      match found : f.code[i.pc]? with
      | none => none
      | some ins =>
        let row ← analyze p f entry i ins
        return ⟨row.val,ok,f,ins,callee,found,row.property⟩
  none

private def expand (p : Checked) (q : CheckedProc) (entry : Row) (i : Point) : Result (List Point) :=
  (checkAt p q entry i).elim (.error s!"{i.pc} {i.name.getD q.decl.name}") (fun h => .ok h.val)

structure Worker (p : Checked) (q : CheckedProc) where
  ordinary : q.decl.nativeLeaf.isSome = false
  vacant : q.decl.locals.all (·.byteSource.isNone) = true
  points : List Point
  first : Point.start p q ∈ points
  closed : ∀ i ∈ points, ∃ xs, ValidAt p q (inputs p q) i xs ∧ ∀ j ∈ xs, j ∈ points

abbrev Failure := FrameOccupancy.Composition.Failure

private def boundary (ins : Option Instr) : String :=
  match ins with
  | some (.step (.call target ..) ..) => s!"recursive, projected, granted or opaque worker call to '{target}'"
  | some (.step .joinStart ..) => "nested worker dispatch"
  | some (.step (.protocol ..) ..) => "worker uses a protocol grant"
  | some (.step (.drop ..) ..) => "worker disposal outside the exact transfer proof"
  | some (.ret _) => "worker exit does not preserve the captured inventory and declared occupancy"
  | some .fault => "worker can fault"
  | none => "worker branch leaves the instruction graph"
  | _ => "worker instruction has no matching rule for its incoming slots and ownership inventory"

def worker (p : Checked) (q : CheckedProc) : Except Failure (Worker p q) := do
  let error := FrameOccupancy.Composition.Failure.mk q.decl.name
  if plain : q.decl.nativeLeaf.isSome = false then
    if vacant : q.decl.locals.all (·.byteSource.isNone) then
      match run : Analysis.Reachable.reachableFromRoots [Point.start p q] (expand p q (inputs p q)) with
      | .error message =>
        let index :: names := message.splitOn " " | throw (error none message)
        let some pc := index.toNat? | throw (error none message)
        let n := String.intercalate " " names
        let f := (p.findProc? n).getD q
        throw ⟨n,some pc,boundary f.code[pc]?⟩
      | .ok points =>
        have reached := Analysis.Reachable.reachableFromRoots_exact run
        return ⟨plain,vacant,points,(reached.2.1 _).mpr (.root (by simp)),by
          intro i member
          obtain ⟨xs,hit,closed⟩ := reached.2.2 i member
          unfold expand at hit
          cases checked : checkAt p q (inputs p q) i with
          | none => simp [checked] at hit
          | some proof =>
            simp only [checked,Option.elim_some,Except.ok.injEq] at hit
            exact ⟨xs,hit ▸ proof.property,closed⟩⟩
    throw (error none "initialized worker local")
  throw (error none "worker has no Reference body")

def Inventory (p : Checked) (q : CheckedProc) (args s : Slots) : Prop :=
  ∃ row, Realizes args row s ∧ Conserves (inputs p q) row

def Finished (p : Checked) (q : CheckedProc) (args s : Slots) (ok : Bool) : Prop :=
  ∃ row, Realizes args row s ∧ Conserves (inputs p q) row ∧ Returns q.decl (inputs p q) row ok

theorem Finished.occupancy (done : Finished p q args s ok) (i : Fin q.decl.args.length) :
    s[i.val]!.isSome = q.decl.liveOnExit ok q.decl.args[i] := by
  obtain ⟨_,h,_,exits⟩ := done
  exact (Cell.occupation (h.slot i.val)).trans (exits.1 i).1

end Vive.Core.Reference.Interleaving
