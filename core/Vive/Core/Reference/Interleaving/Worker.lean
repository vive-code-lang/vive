-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Primitive
import Vive.Analysis.Reachable

namespace Vive.Core.Reference.Interleaving

abbrev Point := Nat × Row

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

def successors (yes no : Nat) (edges : Edges) : List Point :=
  edges.map fun (ok,row) => (if ok then yes else no,row)

inductive At (d : Proc) (entry row : Row) : Instr → List Point → Prop where
  | jump : At d entry row (.jump i) [(i,row)]
  | step (legal : Rule entry row op edges) : At d entry row (.step op yes no) (successors yes no edges)
  | ret (result : Returns d entry row ok) : At d entry row (.ret ok) []

private def analyze (d : Proc) (entry row : Row) : (ins : Instr) → Option {cs // At d entry row ins cs}
  | .jump _ => some ⟨_,.jump⟩
  | .step op .. => (classify entry row op).map fun rule => ⟨_,.step rule.property⟩
  | .ret ok => if h : Returns d entry row ok then some ⟨_,.ret h⟩ else none
  | .fault => none

private structure ValidAt (q : CheckedProc) (entry : Row) (i : Point) (xs : List Point) : Prop where
  conserved : Conserves entry i.2
  code : ∃ ins, q.code[i.1]? = some ins ∧ At q.decl entry i.2 ins xs

private def checkAt (q : CheckedProc) (entry : Row) (i : Point) :
    Option {xs // ValidAt q entry i xs} := do
  if ok : Conserves entry i.2 then
    match found : q.code[i.1]? with
    | none => none
    | some ins =>
      let row ← analyze q.decl entry i.2 ins
      return ⟨row.val,ok,ins,found,row.property⟩
  none

private def expand (q : CheckedProc) (entry : Row) (i : Point) : Result (List Point) :=
  (checkAt q entry i).elim (.error (toString i.1)) (fun h => .ok h.val)

structure Worker (p : Checked) (q : CheckedProc) where
  ordinary : q.decl.nativeLeaf.isSome = false
  vacant : q.decl.locals.all (·.byteSource.isNone) = true
  points : List Point
  first : (0,initial p q) ∈ points
  closed : ∀ i ∈ points, ∃ xs, ValidAt q (inputs p q) i xs ∧ ∀ j ∈ xs, j ∈ points

abbrev Failure := FrameOccupancy.Composition.Failure

private def boundary (ins : Option Instr) : String :=
  match ins with
  | some (.step (.call target ..) ..) => s!"call to '{target}' inside a worker"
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
      match run : Analysis.Reachable.reachableFromRoots [(0,initial p q)] (expand q (inputs p q)) with
      | .error message =>
        match message.toNat? with
        | some pc => throw (error (some pc) (boundary q.code[pc]?))
        | none => throw (error none message)
      | .ok points =>
        have reached := Analysis.Reachable.reachableFromRoots_exact run
        return ⟨plain,vacant,points,(reached.2.1 _).mpr (.root (by simp)),by
          intro i member
          obtain ⟨xs,hit,closed⟩ := reached.2.2 i member
          unfold expand at hit
          cases checked : checkAt q (inputs p q) i with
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

def Active (c : Worker p q) (args : Slots) (pc : Nat) (s : Slots) : Prop :=
  ∃ row, (pc,row) ∈ c.points ∧ Realizes args row s

theorem Active.inventory {c : Worker p q} (state : Active c args pc s) : Inventory p q args s := by
  obtain ⟨row,member,realizes⟩ := state
  obtain ⟨_,atPC,_⟩ := c.closed _ member
  exact ⟨row,realizes,atPC.conserved⟩

/-- A worker can take the next instruction at any memory preserving its
    input descriptors. No hypothesis about the machine's next step is needed. -/
theorem Active.step {c : Worker p q} (st : Active c args pc s) (backed : Backed args m) :
    (∃ dst, q.code[pc]? = some (.jump dst) ∧ Active c args dst s) ∨
    (∃ ok, q.code[pc]? = some (.ret ok) ∧ Finished p q args s ok) ∨
    (∃ op y n out row edges, q.code[pc]? = some (.step op y n) ∧
       Rule (inputs p q) row op edges ∧ runOp policy s m op = .ok out ∧
       Active c args (if out.ok then y else n) out.slots ∧ Confined (writes (inputs p q) args) m out.mem) := by
  obtain ⟨row,seen,held⟩ := st
  obtain ⟨xs,⟨conserved,ins,hit,kind⟩,closed⟩ := c.closed _ seen
  cases kind with
  | jump => exact .inl ⟨_,hit,_,closed _ List.mem_cons_self,held⟩
  | ret exits => exact .inr (.inl ⟨_,hit,row,held,conserved,exits⟩)
  | step rule =>
    obtain ⟨out,next,ran,edge,holds,preserves⟩ := rule.sound (policy := policy) held backed
    exact .inr (.inr ⟨_,_,_,out,row,_,hit,rule,ran,
      ⟨next,closed _ (List.mem_map.mpr ⟨_,edge,rfl⟩),holds⟩,preserves⟩)

end Vive.Core.Reference.Interleaving
