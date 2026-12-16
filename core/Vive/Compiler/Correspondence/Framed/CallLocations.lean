-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Script
import Vive.Compiler.Correspondence.Framed.CallSyntax
import Vive.Core.Check.Operands

/-! Match the markers of the source reading to typed lexical
    positions, including the lifetime of an issued reference. -/
namespace Vive.Compiler.Correspondence.Framed
open Core

namespace Capture
def lookup (s : Frame.Script) (key : String) : Result Nat :=
  match s.labels.val.lookup key with
  | some pc => .ok pc
  | none => .error s!"missing result marker '{key}'"

def operationAt (s : Frame.Script) (key : String) : Result Nat :=
  (lookup s key).map (Frame.operationStart s.frame)

@[irreducible] def operand (s : Frame.Script) (n : String) : Result Arg := do
  if let some value ← wordLiteral? n then return .lit value
  return .reg (← s.operands.get.val.index n)

end Capture

structure Invocation where
  pc : Nat
  name : String
  types : List Ty
  args : List Nat
  windows : List CallWindow
  edge : Check.Continuation

def Invocation.form (i : Invocation) : Frame.Statement :=
  .effect (.call i.name i.types i.args i.windows) i.edge

private def here (s : Frame.Script) (i : Nat) : Option Invocation :=
  match s.forms[i]? with
  | some (.effect (.call n ts args ws) edge) => some ⟨i,n,ts,args,ws,edge⟩
  | _ => none

def Invocation.between (s : Frame.Script) (first last : String) : Result Invocation := do
  let lo ← Capture.lookup s first
  let hi ← Capture.lookup s last
  let some at_ := (List.range' lo (hi-lo)).findSome? (here s) | throw "missing logical call"
  return at_

def InvocationPlan.call (plan : InvocationPlan) (s : Frame.Script) := Invocation.between s plan.first plan.last

def openedSlot? : Op → Option Nat
  | .openWindow w => some w.dst
  | .pack d _ | .host (.table d ..) => some d
  | .object (.reborrow d _) | .object (.project d ..) | .host (.get d ..) | .host (.shareBytes d ..) => some d
  | .openSlice d .. | .openSpan d .. | .object (.view d _ _ _ ⟨_,.same⟩) | .object (.view d _ _ _ ⟨_,.toBytes⟩) => some d
  | _ => none

/-- A computed receiver precedes the first cut. A full projected
    member is ready immediately after the final projection. -/
def NamedInput.opening? (i : NamedInput) (s : Frame.Script) : Option Nat := do
  let g ← i.grant?
  let (start,stop) := i.opening
  let first ← (Capture.lookup s start).toOption
  let pos ← (Capture.lookup s stop).toOption
  if g.projection?.isSome then guard (pos ≤ (← (Capture.lookup s i.first).toOption))
  guard (pos > first)
  if g.bounds?.isNone then
    guard (s.forms[pos-1]? matches some (.effect (.object (.project ..)) _) |
      some (.effect (.host (.shareBytes ..)) _) |
      some (.effect (.object (.view _ _ _ _ ⟨_,.toBytes⟩)) _))
  return pos-1

def CallOutputs.enterAt (xs : CallOutputs) (s : Frame.Script) (inv : Invocation) : Result Nat :=
  xs.first?.elim (.ok (inv.pc+1)) (Capture.lookup s)

def NamedInput.openedLoan? (arg : NamedInput) (s : Frame.Script) (stop : Nat) : Option Frame.ReadUse := do
  let start ← arg.opening? s
  let .effect op _ ← s.forms[start]? | none
  let dst ← openedSlot? op
  return ⟨dst,dst,start,stop⟩

def outstanding (s : Frame.Script) (calls : Array InvocationPlan) : Result (List Frame.ReadUse) := do
  let mut loans := []
  for site in calls do
    let call ← site.call s
    let start ← Capture.lookup s site.first
    -- An implicit reference to a captured argument opens during call
    -- preparation. Its slot stays live until the worker receives it.
    for i in [start:call.pc] do
      if let some (.effect (.borrow dst src _) _) := s.forms[i]? then
        if call.args.contains dst then loans := ⟨src,dst,i,call.pc⟩ :: loans
    for reply in site.success :: site.failure?.toList do
      let lo ← reply.enterAt s call
      let last ← Capture.lookup s reply.last
      if lo == last then continue
      -- A directly bound loan is live from the call edge through the
      -- publication of its siblings. A field is live once written.
      for r in reply.places do
        if r.held != r.destination then continue
        let .reg dst ← Capture.operand s r.held | continue
        if s.frame.slots[dst]?.any (·.ty.isLoan) && call.args.contains dst then
          loans := ⟨dst,dst,lo-1,last-1⟩ :: loans
      unless s.products.products.isEmpty do
        for i in [lo:last-1] do
          let some (.effect op _) := s.forms[i]? | continue
          match op with
          | .set dst _ | .scalar dst (.copy _) | .move _ dst =>
            if s.frame.slots[dst]?.any (·.placeHome.isSome) then
              loans := ⟨dst,dst,i,last-1⟩ :: loans
          | _ => pure ()
    for arg in site.arguments.inputs do
      if let some src := arg.grant?.bind Grant.producer? then
        let .reg slot ← Capture.operand s src.place | throw "missing returned grant"
        let produced ← Invocation.between s src.first src.last
        loans := ⟨slot,slot,produced.pc,call.pc⟩ :: loans
      if let some loan := arg.openedLoan? s call.pc then loans := loan :: loans
      let some read := arg.read? | continue
      -- A computed view is held from its ready marker through the call.
      unless read.lent?.isSome || (read.access matches some (.loan,_)) || read.first == arg.ready do continue
      let (place,at_) := read.lent?.getD (read.place,read.first)
      let .reg src ← Capture.operand s place | throw "missing loan source"
      let .reg dst ← Capture.operand s arg.actual | throw "missing loan destination"
      let first ← Capture.lookup s at_
      loans := ⟨src,dst,first,call.pc⟩ :: loans
  return loans

theorem Invocation.between_form {s : Frame.Script} (h : between s first last = .ok i) :
    s.forms[i.pc]? = some i.form := by
  unfold between at h
  obtain ⟨_,_,tail⟩ := Result.bind_ok h
  obtain ⟨_,_,h⟩ := Result.bind_ok tail
  split at h
  · rename_i hit
    cases h
    obtain ⟨_,_,found⟩ := List.exists_of_findSome?_eq_some hit
    unfold here at found
    split at found
    · cases found; assumption
    · contradiction
  · contradiction

theorem InvocationPlan.form {plan : InvocationPlan} {s : Frame.Script} (h : plan.call s = .ok i) :
    s.forms[i.pc]? = some i.form := Invocation.between_form h

end Vive.Compiler.Correspondence.Framed
