-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Composition.Frames
import Vive.Core.Reference.FrameOccupancy.Operations
import Vive.Core.Reference.FrameOccupancy.Guard
import Vive.Core.Check.Flow
import Vive.Core.Check.SlotDeclarations
import Vive.Core.VacantSuffix

/-! Local transfer obligations and the graph of bodies covered by a certificate. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition
open Check

def Windowed (records : List Record) (d : Proc) (ws : List CallWindow) (actuals : Facts) :=
  ∀ i ∈ ws.map (·.position), actuals[i]! = Fact.bytes ∧ ∀ ok : Bool, (outputs records d ok)[i]! = Fact.bytes

private instance (records d ws actuals) : Decidable (Windowed records d ws actuals) := by
  unfold Windowed; infer_instance

def Aliases (rs : List Record) (d : Proc) (row : Facts) (ids : List Nat) : Prop :=
  ids.zipIdx.Pairwise fun p q =>
    p.1 ≠ q.1 ∨ Ownership.disposable rs row[p.1]! ∧ ∀ ok : Bool, Ownership.disposable rs (outputs rs d ok)[p.2]!

private instance (rs d row ids) : Decidable (Aliases rs d row ids) := by unfold Aliases; infer_instance

inductive Step (program : Checked) (names : List String) (d : Proc) (a yes no : Facts) : Op → Prop where
  | op (computed : primitive program.records d a op = some edges) (success : Refines edges.yes yes)
      (refusal : ∀ b ∈ edges.no, Refines b no) : Step program names d a yes no op
  | call (covered : name ∈ names) (resolved : program.findProc? name = some callee)
      (inputs : Fits program.records callee.decl (gather a xs))
      (preflight : ws.isEmpty = false → Refines a no)
      (windows : Windowed program.records callee.decl ws (gather a xs))
      (aliases : Aliases program.records callee.decl a xs)
      (restore : ∀ ok : Bool, (.ret ok ∈ callee.code ∨ callee.decl.nativeLeaf.isSome) →
        Refines (resume a xs (outputs program.records callee.decl ok)) (if ok then yes else no)) :
      Step program names d a yes no (.call name tys xs ws)

def At (program : Checked) (names : List String) (d : Proc)
    (facts : Nat → Facts) (pc : Nat) : Instr → Prop
  | .jump dst => Refines (facts pc) (facts dst)
  | .step op yes no => Step program names d (facts pc) (facts yes) (facts no) op
  | .ret ok => Refines (facts pc) (outputs program.records d ok)
  | .fault => True

def ready (program : Checked) (names : List String) (a : Facts) (arm : Parallel.Arm) : Bool :=
  decide (arm.name ∈ names) && (program.findProc? arm.name).any fun q =>
    q.decl.nativeLeaf.isNone && decide (Fits program.records q.decl (gather a arm.slots))

/-- Both workers capture the frame at the gate, before either returns. -/
def dispatchable (program : Checked) (names : List String) (q : CheckedProc)
    (a : Facts) (pc : Nat) : Instr → Bool
  | .step .joinStart .. =>
    match Parallel.site q pc with
    | .ok s => ready program names a s.left && ready program names a s.right
    | .error _ => true
  | _ => true

/-- Each profile supplies its own local transfer rule over the same flow rows. -/
abbrev SiteRule := (Nat → Facts) → Nat → Instr → Prop

structure CertifiedRows (source : Program) (program : Checked) (proc : CheckedProc)
    (rows : Rows) (valid : SiteRule) : Prop where
  flow : Check.flowStates source proc.decl proc.code program.withoutErr (CallFrame.infer program) = .ok rows
  declared : Check.checkSlotDeclarations source proc.decl = .ok ()
  start : ∃ first, proc.decl.slots.toArray.mapM (Check.entrySlot proc.decl) = .ok first ∧
    Refines (initial program.records proc.decl first) (factsAt program.records proc.decl rows 0)
  site : ∀ pc instr, proc.code[pc]? = some instr → (state rows pc).size = (state rows 0).size →
    valid (factsAt program.records proc.decl rows) pc instr

namespace Rules

/-- A literal put into a proved vacancy cannot take the refusal edge.
    Keep the unchanged frame as the abstract refusal in that case. -/
def impossible (v : Option (VacantSuffix.Certificate code plan)) (pc : Nat) (op : Op) : Bool :=
  if op matches .sput .. then v.any (·.provesPut pc op) else false

def edge (v : Option (VacantSuffix.Certificate code plan)) (pc : Nat) : Instr → Instr
  | .step op y n => .step op y (if impossible v pc op then pc else n)
  | ins => ins

def Ordinary (program : Checked) (names : List String) (proc : CheckedProc)
    (vacancies : Option (VacantSuffix.Certificate proc.code plan)) : SiteRule := fun facts pc instr =>
  At program names proc.decl facts pc (edge vacancies pc instr) ∧
    dispatchable program names proc (facts pc) pc instr ∧ Ownership.safeAt program.records proc.decl (facts pc) instr

abbrev Body (source : Program) (program : Checked) (names : List String) (proc : CheckedProc) (rows : Rows) :=
  CertifiedRows source program proc rows (Ordinary program names proc (VacantSuffix.analyze proc.code (CallFrame.infer program)))

def Covered (source : Program) (program : Checked) (names : List String) (name : String) : Prop :=
  ∃ proc rows, program.findProc? name = some proc ∧ Body source program names proc rows

def Supplied (p : Checked) (name : String) :=
  (p.findProc? name).any fun q => q.decl.nativeLeaf.isSome && q.code.isEmpty

end Rules

/-- A separate certificate can allow supplied native returns. Such a leaf
    must have no Reference body and cannot stand in for the entry point. -/
structure Certificate (source : Program) (program : Checked) (name : String) (hosted : Bool := false) where
  names : List String
  root : name ∈ names
  bodies : ∀ child ∈ names, Rules.Covered source program names child ∨
    (hosted = true ∧ child ≠ name ∧ Rules.Supplied program child = true)

end Vive.Core.Reference.FrameOccupancy.Composition
