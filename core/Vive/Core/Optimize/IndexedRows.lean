-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Certificate
import Vive.Core.Optimize.IndexedRows.Arithmetic
import Vive.Core.Optimize.Loops.Invariants

namespace Vive.Core.IndexedRows

structure Plan where
  needs : List Need := []
  reads : List Nat := []
  tests : List Nat := []
  narrow : List Nat := []
  derivesIndex : Bool := false
  deriving Inhabited

/-- Follow the fallthrough path already checked by the counted loop. Each
    skipped comparison and byte read has a whole-row entry condition. A
    failed condition enters the original code with all its partial effects. -/
def analyze (p : CheckedProc) (head control : Nat) (body : List Nat)
    (stable : Loops.Invariants p head body := Loops.Invariants.ofLap p head body) : Option Plan := do
  let mut facts : Facts := (Array.replicate p.decl.slotCount none).set! control (some ⟨1,0,false⟩)
  let mut plan : Plan := {}
  for pc in body do
    let ins ← p.code[pc]?
    if ins matches .jump _ then continue
    let .step op _ _ := ins | none
    match op with
    | .byteLoad dst view index layout =>
      let b ← facts.bound index
      let need ← b.cover layout.bytes (.bytes view)
      plan := { plan with
        needs := need :: plan.needs
        reads := pc :: plan.reads
        derivesIndex := plan.derivesIndex || b.lane }
      facts := facts.set! dst (some ⟨0,layout.maxValue.toNat,true⟩)
    | .cmp .lt index cap | .cmp .le index cap =>
      let b ← facts.bound index
      let need ← b.cover 1 (.word cap)
      plan := {plan with needs := need :: plan.needs, tests := pc :: plan.tests}
    | .set dst x => facts := facts.set! dst (facts.bound x)
    | .bin op dst x y => facts := facts.set! dst (facts.arithmetic op x y)
    | .scalar dst instr =>
      if let .fromBits .binary32 x := instr then
        if (facts.bound x).any (fun b => b.stride == 0 && b.offset < 2^32) then
          plan := {plan with narrow := pc :: plan.narrow}
      facts := facts.set! dst none
    | .select _ dst .. | .countZeros _ dst _ => facts := facts.set! dst none
    | _ => return ← none
  guard plan.derivesIndex
  let needs := plan.needs.reverse.eraseDups
  guard <| needs.all fun need => match need.capacity with
    | .bytes view => stable.keeps (.reg view)
    | .word cap => stable.keeps cap
  return {plan with needs}

open Optimizer Optimizer.Elision

def Need.condition (limit : Arg) (n : Need) : Form :=
  let size := match n.capacity with
    | .bytes i => Form.term (.size i)
    | .word x => .arg x
  size.plus (.arg limit) (-(n.stride : Int))

def Plan.scope (r : Plan) (s : Loops.Spine p) : Scope :=
  ⟨s.head,r.needs.map (Need.condition s.limit),(Std.HashSet.ofList (s.head :: s.body)).contains⟩

def predicate : Instr → Option Form
  | .step (.cmp .lt i j) .. => some (Rule.order i j 1).before
  | .step (.cmp .le i j) .. => some (Rule.order i j 0).before
  | _ => none

/-- The row preflight is only a proposal. Every load and removed
    comparison must follow from the gate on the actual loop edges. -/
abbrev Plan.Covers (r : Plan) (s : Loops.Spine p) (c : Certificate p .opaque (r.scope s)) : Prop :=
  (r.reads.all fun pc => (p.code[pc]?.bind Access.atInstr).any (c.admits pc)) ∧
  (r.tests.all fun pc => (p.code[pc]?.bind predicate).any (c.rows.getD pc []).entails)

def Plan.Checked (r : Plan) (s : Loops.Spine p) : Prop :=
  ∃ c, r.Covers s c

end Vive.Core.IndexedRows
