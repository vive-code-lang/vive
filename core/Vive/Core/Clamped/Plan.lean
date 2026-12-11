import Vive.Analysis.Indexed.Array
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

/-! Recognize two guarded advances that divide an interval at a call site. -/
namespace Vive.Core.Clamped

/-- Both unsigned comparison spellings select the same mathematical minimum. -/
inductive OrderTest where
  | strict | inclusive
  deriving DecidableEq, Repr

def OrderTest.cmp : OrderTest → Cmp
  | .strict => .lt
  | .inclusive => .le

def OrderTest.ofCmp? (cmp : Cmp) : Option { t : OrderTest // t.cmp = cmp } :=
  match cmp with
  | .lt => some ⟨.strict,rfl⟩
  | .le => some ⟨.inclusive,rfl⟩
  | .eq => none

def operands (swapped : Bool) (a b : Arg) : Arg × Arg := if swapped then (b,a) else (a,b)

def sum (swapped : Bool) (d : Nat) (a b : Arg) : Op :=
  let p := operands swapped a b
  .bin .add d p.1 p.2

def minimum (test : OrderTest) (swapped : Bool) (d : Nat) (a b : Arg) : Op :=
  let p := operands swapped a b
  .select test.cmp d p.1 p.2 p.1 p.2

def targets (dst : Nat) : Instr → Bool
  | .jump dest => dest == dst
  | .step _ yes no => yes == dst || no == dst
  | _ => false

def incoming (proc : CheckedProc) (dst : Nat) : List Nat :=
  Analysis.Indexed.filterMapArray proc.code fun src ins => if targets dst ins then some src else none

/-- A control-flow edge whose destination can be reached only through this
    instruction. Entry also has an implicit predecessor, so it cannot qualify. -/
structure Link (proc : CheckedProc) (dst : Nat) (op : Op) where
  pc : Nat
  yes : Nat
  no : Nat
  instruction : proc.code[pc]? = some (.step op yes no)
  nonentry : dst ≠ 0
  only : incoming proc dst = [pc]

private def Link.rewriteOp {proc : CheckedProc} {dst : Nat} {op op' : Op}
    (link : Link proc dst op) (same : op = op') : Link proc dst op' :=
  ⟨link.pc,link.yes,link.no,by simpa only [same] using link.instruction,link.nonentry,link.only⟩

inductive Scalar where
  | add (dst : Nat) (a b : Arg)
  | sub (dst a b : Nat)
  | minimum (test : OrderTest) (dst : Nat) (a b : Arg)
  | comparison (test : OrderTest) (a b : Nat)
  deriving Repr

def Scalar.op : Scalar → Op
  | .add d a b => .bin .add d a b
  | .sub d a b => .bin .sub d (.reg a) (.reg b)
  | .minimum t d a b => .select t.cmp d a b a b
  | .comparison t a b => .cmp t.cmp (.reg a) (.reg b)

private def decode (op : Op) : Option { f : Scalar // f.op = op } := match op with
  | .bin .add d a b => some ⟨.add d a b,rfl⟩
  | .bin .sub d (.reg a) (.reg b) => some ⟨.sub d a b,rfl⟩
  | .cmp cmp (.reg a) (.reg b) => do
    let ⟨test,same⟩ ← OrderTest.ofCmp? cmp
    return ⟨.comparison test a b,by simp [Scalar.op,same]⟩
  | .select cmp d a b yes no => do
    let ⟨test,same⟩ ← OrderTest.ofCmp? cmp
    if arms : a = yes ∧ b = no then
      return ⟨.minimum test d a b,by simp [Scalar.op,same,arms.1,arms.2]⟩
    else none
  | _ => none

def link? (proc : CheckedProc) (dst : Nat) : Option ((f : Scalar) × Link proc dst f.op) := do
  if nonentry : dst ≠ 0 then
    match only : incoming proc dst with
    | [pc] =>
      match found : proc.code[pc]? with
      | some (.step op yes no) =>
        let ⟨f,same⟩ ← decode op
        return ⟨f,⟨pc,yes,no,by simpa [same] using found,nonentry,only⟩⟩
      | _ => none
    | _ => none
  else none

/-- Solve for the other operand of a commutative operation without
    prescribing which side of the source expression contains the known one. -/
private def other? (anchor left right : Arg) :
    Option ((a : Arg) × { swap : Bool // operands swap a anchor = (left,right) }) :=
  if matchRight : right = anchor then some ⟨left,false,by simp [operands,matchRight]⟩
  else if matchLeft : left = anchor then some ⟨right,true,by simp [operands,matchLeft]⟩
  else none

structure Cut (proc : CheckedProc) (atPC : Nat) where
  base : Nat
  width : Arg
  cap : Nat
  room : Nat
  dst : Nat
  addSwap : Bool
  test : OrderTest
  pickSwap : Bool
  add : Link proc atPC (sum addSwap dst (.reg base) (.reg dst))
  pick : Link proc add.pc (minimum test pickSwap dst width (.reg room))
  sub : Link proc pick.pc (.bin .sub room (.reg cap) (.reg base))
  baseRoom : base ≠ room
  widthRoom : width ≠ .reg room
  baseDst : base ≠ dst

def cut? (proc : CheckedProc) (pc : Nat) : Option (Cut proc pc) := do
  let ⟨.add dst a b,add⟩ ← link? proc pc | none
  let ⟨.minimum test picked x y,pick⟩ ← link? proc add.pc | none
  let ⟨.sub room cap base,sub⟩ ← link? proc pick.pc | none
  let ⟨other,addSwap,orderAdd⟩ ← other? (.reg dst) a b
  let ⟨width,pickSwap,orderPick⟩ ← other? (.reg room) x y
  if slots : picked = dst ∧ other = .reg base ∧ base ≠ room ∧ width ≠ .reg room ∧ base ≠ dst then
    return (by
      obtain ⟨rfl,rfl,br,wr,bd⟩ := slots
      let sumLink := add.rewriteOp (op' := sum addSwap picked (.reg base) (.reg picked))
        (by simp only [sum,orderAdd,Scalar.op])
      let pickLink := pick.rewriteOp (op' := minimum test pickSwap picked width (.reg room))
        (by simp only [minimum,orderPick,Scalar.op])
      exact ⟨base,width,cap,room,picked,addSwap,test,pickSwap,sumLink,pickLink,sub,br,wr,bd⟩)
  else none

private def comparison (t : OrderTest) (swapped : Bool) (base cap : Nat) : Op :=
  let p := operands swapped (.reg base) (.reg cap)
  .cmp t.cmp p.1 p.2

structure Guard (proc : CheckedProc) (dst base cap : Nat) where
  test : OrderTest
  swapped : Bool
  link : Link proc dst (comparison test swapped base cap)
  other : (if swapped then link.yes else link.no) ≠ dst

private def guard? (proc : CheckedProc) (dst base cap : Nat) : Option (Guard proc dst base cap) := do
  let ⟨.comparison test a b,link⟩ ← link? proc dst | none
  if forward : a = base ∧ b = cap ∧ link.no ≠ dst then
    return (by obtain ⟨rfl,rfl,h⟩ := forward; exact ⟨test,false,link,h⟩)
  else if reverse : a = cap ∧ b = base ∧ link.yes ≠ dst then
    return (by obtain ⟨rfl,rfl,h⟩ := reverse; exact ⟨test,true,link,h⟩)
  else none

structure Split (proc : CheckedProc) (pc : Nat) where
  right : Cut proc pc
  left : Cut proc right.sub.pc
  guard : Guard proc left.sub.pc left.base left.cap
  sharedBase : right.base = left.dst
  sharedCap : right.cap = left.cap
  original : left.base ≠ right.dst ∧ left.base ≠ right.room
  capLeft : left.cap ≠ left.dst ∧ left.cap ≠ left.room
  capRight : left.cap ≠ right.dst ∧ left.cap ≠ right.room

def split? (proc : CheckedProc) (pc : Nat) : Option (Split proc pc) := do
  let right ← cut? proc pc
  let left ← cut? proc right.sub.pc
  let guard ← guard? proc left.sub.pc left.base left.cap
  if ok : right.base = left.dst ∧ right.cap = left.cap ∧
      (left.base ≠ right.dst ∧ left.base ≠ right.room) ∧ (left.cap ≠ left.dst ∧ left.cap ≠ left.room) ∧
      (left.cap ≠ right.dst ∧ left.cap ≠ right.room) then
    return (by
      obtain ⟨base,cap,original,capLeft,capRight⟩ := ok
      exact ⟨right,left,guard,base,cap,original,capLeft,capRight⟩)
  else none

end Vive.Core.Clamped
