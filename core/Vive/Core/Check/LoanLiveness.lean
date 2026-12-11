-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.BitMask.Indices
import Vive.Core.Check.LoanLiveness.Demand
import Vive.Core.ValueInputs

/-! Use liveness at the original positions to insert releases on individual edges. -/
namespace Vive.Core.Check.LoanLiveness

private def Edge.after (e : Edge) (bits : Nat) : Nat :=
  without bits e.written ||| e.live

/-- A dispatch and its worker calls form one borrow scope. Carry lifetime
    ends across its internal edges to the four joined continuations. -/
def holdUntilJoin (code : Array Instr) (info : Array Uses) (live : Array Nat) :
    Array Nat × Std.HashSet Nat := Id.run do
  let mut live := live
  let mut first := {}
  for h : pc in [:code.size] do
    let .step .joinStart left _ := code[pc] | continue
    let .step _ yes no := code[left]! | continue
    first := first.insert left
    let both := live[left]! ||| live[pc]!
    live := live.set! left both
    live := live.modify yes (· ||| info[left]!.yes.after both)
    live := live.modify no (· ||| info[left]!.no.after both)
  return (live,first)

structure Lender where
  root : Nat
  issue : Op

/-- Decisions for the original instruction positions. Inserting an
    edge-local lifetime end uses these facts at the source and target. -/
structure Plan where
  slots : Array Slot
  mask : BitMask
  lenders : Std.HashMap Nat Lender
  canRefuse : Op → Bool
  info : Array Uses
  live : Array Nat
  first : Std.HashSet Nat

/-- Local loans eligible for release in declaration order. -/
def Plan.locals (p : Plan) := BitMask.indices p.slots.size p.mask

def collectLender (loans : Std.HashMap Nat Lender) (ins : Instr) :=
  if let .step op .. := ins then
    match op.lend? with
    | some (view,root) => loans.insert view ⟨root,op⟩
    | none => loans
  else loans

/-- Reuse the representation selected when issuing the loan. -/
def restore (view : Nat) (lender : Lender) (child : Ty) : Op :=
  match lender.issue with
  | .object (.lend _ _ count elem) => .object (.restore lender.root view count elem child.isExclusiveView)
  | _ => .returnOctets view lender.root (child == .mutbytes)

def restoreName (op : Op) :=
  if op matches .object _ then "return elements" else "return octets"

def plan (callees : Std.HashMap String Proc) (withoutErr : Std.HashSet String) (d : Proc)
    (code : Array Instr) : Plan :=
  let body := ValueInputs.bodyScope d
  let slots := body.slots.toArray
  let mask := maskOf (localLoans d slots)
  let lenders := code.foldl collectLender {}
  let canRefuse := canRefuse withoutErr
  let raw := code.map (uses callees body slots)
  let (info,parents,children) := dependencies canRefuse d slots mask code raw
  let (live,first) := holdUntilJoin code info (liveBefore canRefuse code info parents children)
  {slots,mask,lenders,canRefuse,info,live,first}

/-- Prepend a release at the end of the current graph, pointing to
    the previous destination. A returned descriptor points to
    the lifetime end or a previously inserted return. -/
def Plan.edge (p : Plan) (d : Proc) (pc dst : Nat) (e : Edge)
    (ops : Array Instr) (lines : Array Line) : Nat × Array Instr × Array Line :=
  let ends := p.mask &&& without (e.after p.live[pc]!) p.live[dst]!
  if ends == 0 then (dst,ops,lines) else
    let loans := BitMask.indices p.slots.size ends
    let line := {location := d.body[pc]!.location, content := "end loans" :: loans.map (p.slots[·]!.name) : Line}
    let next := (ops.size,ops.push (.step (.endLoans loans) dst dst),lines.push line)
    if p.lenders.isEmpty then next else
      loans.foldl (init := next) fun (pc,ops,lines) i =>
        match p.lenders[i]? with
        | none => (pc,ops,lines)
        | some loan =>
          let op := restore i loan p.slots[i]!.ty
          let release := {line with content := [restoreName op, p.slots[i]!.name, p.slots[loan.root]!.name]}
          (ops.size,ops.push (.step op pc pc),lines.push release)

@[inline] def Plan.insert (p : Plan) (d : Proc) (pc : Nat) (ins : Instr)
    (ops : Array Instr) (lines : Array Line) : Array Instr × Array Line :=
  let u := p.info[pc]!
  match ins with
  | .step op yes no =>
    let (a,body,source) := p.edge d pc yes u.yes ops lines
    let (b,body,source) := if p.canRefuse op then p.edge d pc no u.no body source
      else if yes != no && p.first.contains pc then (no,body,source)
      else (a,body,source)
    (body.set! pc (.step op a b),source)
  | _ => (ops,lines)

def Plan.apply (p : Plan) (d : Proc) (code : Array Instr) : Proc × Array Instr := Id.run do
  let mut ops := code
  let mut lines := d.body
  for h : pc in [:code.size] do
    let result := p.insert d pc code[pc] ops lines
    ops := result.1
    lines := result.2
  return ({d with body := lines},ops)

/-- Insert edge-local lifetime ends in the executable graph. A dead reference
    has no destructor. The checker still verifies that every surviving child
    keeps its parent, including on a refusal or backedge. -/
def elaborate (callees : Std.HashMap String Proc) (withoutErr : Std.HashSet String) (d : Proc) (code : Array Instr) : Proc × Array Instr :=
  if !d.locals.any (·.ty.isLoan) then (d,code)
  else (plan callees withoutErr d code).apply d code

end Vive.Core.Check.LoanLiveness
