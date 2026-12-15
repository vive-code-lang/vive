-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Machine.Integers
import Vive.Core.Native.ViewC.Rules
import Vive.Core.Difference.Plan
import Vive.Core.Native.ScalarC.Words

namespace Vive.Core.Native.ObjectC.Machine
open C.Objects.Machine (Block)
open ScalarC.Workers (Write Rendered)
open C.Scalar (Expr)

/-- A 32-bit destination requires a bound at the successful successor. -/
def Scope.wordResult (s : Scope) (plan : ScalarC.Workers.Bounds q) (next dst : Nat) :=
  if s.cell half dst ∧ ScalarC.Workers.fits32 plan.get next (.reg dst) then s.home dst else s.address dst

def Scope.comparison (s : Scope) (cmp : Cmp) (x y : Arg) : Option Expr := do
  return ScalarC.Workers.compare cmp (← s.words.arg x) (← s.words.arg y)

/-- Build the executable decision in the same branch as its proposition.
    This avoids a second case split over instructions and C blocks. -/
private structure BlockTest where
  holds : Prop
  [decision : Decidable holds]

private def jumpTest (scope : Scope) (label : String) : Instr → BlockTest
  | .step (.drop i) pc _ => ⟨i < scope.vars.length ∧ label = C.label pc⟩
  | .jump pc | .step (.clear _) pc _ | .step (.endLoans _) pc _ => ⟨label = C.label pc⟩
  | _ => ⟨False⟩

def moves (scope : Scope) (label : String) (i : Instr) : Prop := (jumpTest scope label i).holds

instance : Decidable (moves s l i) := (jumpTest s l i).decision

def byteWindow (w : WindowBorrow Nat Arg) : ObjectC.Op :=
  .view w.dst w.source w.start w.count ⟨{size := 1,alignment := 1},.same⟩

private def plainTest (s : Scope) : Instr → Block → BlockTest
  | .ret x,.ret y => ⟨x = y⟩
  | ins,.jump l => jumpTest s l ins
  | .step (.len d a) y _,.assign p x l => ⟨s.address d = some p ∧ s.len a x ∧ l = C.label y⟩
  | .step (.openWindow w) y n,.object cmd =>
    ⟨w.series?.isNone ∧ s.object (byteWindow w) ∧
      expected s.homes (byteWindow w) (C.label y) (C.label n) .whole = some cmd⟩
  | .step (.equalViews d a b) y _,.equal p left right label =>
    ⟨s.address d = some p ∧ s.kind a = .view 1 ∧ s.home a = some left ∧
      s.kind b = .view 1 ∧ s.home b = some right ∧ label = C.label y⟩
  | .step (.cmp f a b) y n,.branch x yes no => ⟨s.comparison f a b = some x ∧ yes = C.label y ∧ no = C.label n⟩
  | _,_ => ⟨False⟩

def plain (s : Scope) (i : Instr) (b : Block) : Prop := (plainTest s i b).holds

instance : Decidable (plain s i b) := (plainTest s i b).decision

abbrev byte (bounds : Bool) (s : Scope) (dst src : Nat) (idx : Arg) (y n : Nat)
    (test : Option Expr) (t : C.Views.Transfer) :=
  (s.destination dst .u8).map C.Views.Transfer.Action.load = some t.action ∧
    s.kind src = .view 1 ∧ s.home src = some t.view ∧ s.words.arg idx = some t.index ∧ t.success = C.label y ∧
    (test.isSome → t.failure = some (C.label n)) ∧ test = ViewC.readTest bounds t.toOperands.room

/-- Validation of one block recovered from the C worker. Widths
    describe the logical element count of each descriptor. A direct
    octet load without a branch requires a checked index bound. -/
inductive Rule (q : CheckedProc) (pc : Nat) (s : Scope) : Instr → Block → Prop where
  | assign (from_ : s.home src = some p) (to_ : s.home dst = some q') (read : s.cell k src) (write : s.cell k dst)
      (kind : op = .move src dst ∨ op = .scalar dst (.copy src)) :
      Rule q pc s (.step op y n) (.assign q' (.load (.outer p)) (C.label y))
  | integer (ok : Integral s op x z d (C.label y) (C.label n) b) : Rule q pc s (.step (.scalar d (.integer op x z)) y n) b
  | plain (ok : plain s i b) : Rule q pc s i b
  | decided (plan : ScalarC.Workers.Bounds q) (edge : ScalarC.Workers.decided plan pc f x z y n = some target) :
      Rule q pc s (.step (.cmp f x z) y n) (.jump (C.label target))
  | compute {plan : ScalarC.Workers.Bounds q} (w : Write op) (place : s.wordResult plan y w.dst = some p) (expr : Rendered q pc s.mixedWords (s.mixedWords false) w.formula x) :
      Rule q pc s (.step op y n) (.assign p x (C.label y))
  | load (plan : GapPlan.Plan q) (layout : byte bounds s dst src arg y n test t)
      (bound : bounds = false → plan.proves (.indexed pc src arg 1)) :
      Rule q pc s (.step (.byteLoad dst src arg .u8) y n) (.byte test t)
  | object (typed : s.object op) (valid : Inspectable op)
      (parsed : expected s.homes op (C.label y) (C.label n) whole = some cmd) :
      Rule q pc s (.step (.object op) y n) (.object cmd)

structure Analysis (q : CheckedProc) where
  bounds : ScalarC.Workers.Bounds q := ScalarC.Workers.bounds q
  gaps : Thunk (GapPlan.Plan q) := Thunk.mk fun _ => GapPlan.planAccesses q

private def assignment (s : Scope) (src dst y : Nat) (p d : C.Scalar.Place) (next : String)
    (kind : op = Core.Op.move src dst ∨ op = .scalar dst (.copy src)) :
    Option (PLift (Rule q pc s (.step op y n) (.assign d (.load (.outer p)) next))) := do
  let .number k := s.kind src | none
  if h : s.home src = some p ∧ s.home dst = some d ∧ s.cell k src ∧ s.cell k dst ∧ C.label y = next then
    return ⟨h.2.2.2.2 ▸ Rule.assign h.1 h.2.1 h.2.2.1 h.2.2.2.1 kind⟩
  none

private def specific (a : Analysis q) (pc : Nat) (s : Scope) : (i : Instr) → (b : Block) → Option (PLift (Rule q pc s i b))
  | .step (.move src dst) y _,.assign d (.load (.outer p)) next =>
    assignment s src dst y p d next (.inl rfl)
  | .step (.scalar dst (.copy src)) y _,.assign d (.load (.outer p)) next =>
    assignment s src dst y p d next (.inr rfl)
  | .step (.cmp f x z) y n,.jump label =>
    match edge : ScalarC.Workers.decided a.bounds pc f x z y n with
    | some target => if eq : C.label target = label then some ⟨eq ▸ Rule.decided a.bounds edge⟩ else none
    | none => none
  | .step (.scalar d (.integer op x z)) y n,block => do
    let proof ← integral s op x z d (C.label y) (C.label n) block
    return ⟨Rule.integer proof.down⟩
  | .step op y _,.assign target x label => do
    let w ← ScalarC.Workers.writes op
    if eq : s.wordResult a.bounds y w.dst = some target ∧ C.label y = label then
      let formula ← ScalarC.Workers.checkTarget a.bounds pc s.mixedWords (s.mixedWords false) w.formula x
      return ⟨eq.2 ▸ Rule.compute w eq.1 formula.down⟩
    else none
  | .step (.byteLoad dst src arg .u8) y n,.byte test t =>
    if h : byte test.isSome s dst src arg y n test t ∧ (test.isSome = false → a.gaps.get.proves (.indexed pc src arg 1)) then
      some ⟨.load a.gaps.get h.1 h.2⟩
    else none
  | .step (.object op) y n,.object cmd =>
    if shape : s.object op ∧ Inspectable op then
      (matchCommand? s.homes op (C.label y) (C.label n) cmd).map fun hit =>
        ⟨.object shape.1 shape.2 hit.property⟩
    else none
  | _,_ => none

def rule (a : Analysis q) (pc : Nat) (s : Scope) (i : Instr) (b : Block) :=
  if h : plain s i b then some (PLift.up (Rule.plain h)) else specific a pc s i b

end Vive.Core.Native.ObjectC.Machine
