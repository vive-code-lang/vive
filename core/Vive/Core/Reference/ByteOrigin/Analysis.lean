-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Labels
import Vive.Core.Reference.OctetLifetime.Plan
import Vive.Core.Reference.Provider.Direct

namespace Vive.Core.Reference.ByteOrigin
variable [Measure]
abbrev Map := Nat → Roots
abbrev Table := Array Row

def selected (p : Checked) (q : CheckedProc) := Analysis.Indexed.matching q.decl.slots (tracks p)
def formal (p : Checked) (q : CheckedProc) := Analysis.Indexed.matching q.decl.args (tracks p)
def here (t : Table) (pc : Nat) := t[pc]?.getD #[]

private def mergeRoots (old add : Roots) := add.foldl (fun out x => if x ∈ out then out else x::out) old

private def merge (positions : List Nat) (row : Row) (next : Map) := positions.foldl (fun out i =>
  out.set! i (mergeRoots (roots out i) (next i))) row

private def completions (gate : Parallel.Site) := [gate.both,gate.leftOnly,gate.rightOnly,gate.neither]

private def edges (p : Checked) (q : CheckedProc) (pc : Nat) (r : Row) : Instr → List (Nat × Map)
  | .jump j => [(j,roots r)]
  | .step op y n =>
    let other := if op matches .joinStart then
      match (Parallel.site q pc).toOption with
      | none => []
      | some gate => (completions gate).map fun k => (k,both p r gate)
    else []
    (y,(fun i => after p q r true i op)) :: (n,(fun i => after p q r false i op)) :: other
  | _ => []

/-- Compute candidate sources by following the allocated instructions,
    including the four worker continuations. The validation below
    checks each inclusion used in the proof independently. -/
def propagate (p : Checked) (q : CheckedProc) (ids : List Nat) : Table := Id.run do
  if ids.isEmpty then return #[]
  let empty := Array.replicate q.decl.slots.length []
  let mut labels := (Array.replicate (max q.code.size 1) empty).set! 0 (merge ids empty (inputs q))
  let mut work := List.range q.code.size
  while !work.isEmpty do
    let pc := work.head!
    work := work.tail!
    for (j,values) in edges p q pc (here labels pc) q.code[pc]! do
      let prev := here labels j
      let row := merge ids prev values
      if j < q.code.size && row != prev then
        labels := labels.set! j row
        work := j :: work
  return labels

def analyze (p : Checked) (q : CheckedProc) := propagate p q (selected p q)

def labels (p : Checked) (q : CheckedProc) := here (analyze p q)

def Allows (ids : List Nat) (xs ys : Map) := ∀ i ∈ ids, ∀ x ∈ xs i, x ∈ ys i
instance (ids xs ys) : Decidable (Allows ids xs ys) := by unfold Allows; infer_instance

def Worker (p : Checked) (q : CheckedProc) (t : Table) (pc : Nat) (site : Parallel.Site) :=
  validInputs (here t pc) site.left.slots ∧ validInputs (here t pc) site.right.slots ∧
  ∀ l r : Bool, Allows (selected p q) (both p (here t pc) site) (roots (here t (site.continuation l r)))
instance (p q t pc site) : Decidable (Worker p q t pc site) := by unfold Worker; infer_instance

def forwards (p : Checked) (q : CheckedProc) (t : Table) (pc : Nat) : Op → Bool
  | .lendOctets i _ | .host (.shareBytes i _) => stride p q i == 1
  | .object (.lend i _ n elem) => stride p q i ≤ (n.element elem).layout.size
  | .call name _ args ws => validInputs (here t pc) args &&
      (projected p q args ws && (p.findProc? name).all (fun child => aligned p q child args))
  | .joinStart => (Parallel.site q pc).toOption.any (fun site => decide (Worker p q t pc site))
  | _ => true

/-- Check the strides embedded in the instruction against those of
    the selected slots, including the entire projected member range. -/
def dimensions (p : Checked) (q : CheckedProc) : Op → Bool
  | .object (.view dst src _ _ repr) => stride p q src == repr.parentStride && stride p q dst == repr.childStride
  | .object (.project dst src _ pr) => stride p q src == pr.parent.layout.size &&
      stride p q dst == pr.layout.size && pr.offset + pr.count * pr.layout.size ≤ pr.parent.layout.size
  | .object (.read _ src _ shape) => stride p q src == shape.layout.size
  | .object (.write dst _ src shape) => stride p q dst == shape.layout.size &&
      Interleaving.Objects.fits p.records shape (FrameOccupancy.Composition.layout p.records (Check.slotAt q.decl src).ty)
  | _ => true

def inspect (p : Checked) (q : CheckedProc) (t : Table) (ids : List Nat) (pc : Nat) : Instr → Bool
  | .fault => true
  | .ret _ => decide (Allows (formal p q) (roots (here t pc)) (gives q))
  | .jump j => decide (Allows ids (roots (here t pc)) (roots (here t j)))
  | .step op y n =>
    let r := here t pc
    let route := fun tag j => Allows ids (fun i => after p q r tag i op) (roots (here t j))
    (!Measure.physical || dimensions p q op) && (validInputs r (uses op) && forwards p q t pc op && decide (route true y ∧ route false n))

def native (p : Checked) (q : CheckedProc) :=
  q.decl.nativeLeaf.isNone || q.decl.args.all (fun s =>
    s.live || !(q.decl.liveOnExit true s || q.decl.liveOnExit false s) ||
      detached p.records (FrameOccupancy.Composition.layout p.records s.ty))

/-- A callback receiver either keeps its loan identity throughout
    the invocation or holds a value free of byte descriptors. -/
def receiver (p : Checked) (q : CheckedProc) := q.decl.callback.isNone || q.decl.args[0]?.any fun s =>
  Provider.loan s || (detached p.records (FrameOccupancy.Composition.layout p.records s.ty) && !Interleaving.Schedule.descriptor q 0)

def receivers (p : Checked) := p.procs.all (receiver p)

def Accepts (p : Checked) (q : CheckedProc) (t : Table) :=
  native p q ∧ q.decl.locals.all (initialMatches p) ∧ Allows (selected p q) (inputs q) (roots (here t 0)) ∧
    ∀ pc : Fin q.code.size, inspect p q t (selected p q) pc.val q.code[pc.val]
instance (p q t) : Decidable (Accepts p q t) := by unfold Accepts; infer_instance

abbrev Body (p : Checked) (q : CheckedProc) := Accepts p q (analyze p q)
def Covers (p : Checked) := ∀ q ∈ p.procs, Body p q
instance (p) : Decidable (Covers p) := by unfold Covers; infer_instance

structure Plan (p : Checked) : Prop where
  borrow : Covers p
  octets : OctetLifetime.Covers p

end Vive.Core.Reference.ByteOrigin
