-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Grants.Path

/-! Identify how each granted argument is supplied in the actual
    call. A lexical descriptor may pass directly. A borrowed one
    has a checked route from its named storage and field path. -/
namespace Vive.Compiler.Correspondence.Framed.Grants
open Core

def windowRoute (src dst size : Nat) : Route := ⟨⟨src,{},src⟩,dst,.window size⟩

inductive Carrier (g : Checked) (q : CheckedProc) (slot : Nat) (path : Core.PlacePath) (dst : Nat) : Option Method → Prop where
  | bridge (size raw : Nat) (bare : path = {}) (first : (windowRoute slot raw size).Valid g q dst)
      (last : (windowRoute raw dst size).Valid g q) : Carrier g q slot path dst (some (.window size))
  | same (held : slot = dst) (root : path = {}) : Carrier g q slot path dst none
  | issued (r : Route) (held : r.slot = slot) (root : r.path = path) (borrowed : r.target = dst)
      (flow : r.Valid g q) (closed : Sealed r g q) : Carrier g q slot path dst (some r.method)

private def source? (dst : Nat) : Instr → Option (Nat × Method)
  | .step (.object (.lend i h n t)) .. => if i = dst then some (h,.elements n t) else none
  | .step (.lendOctets i h) .. => if i = dst then some (h,.dense) else none
  | .step (.object (.view i h a n ⟨layout,.same⟩)) .. => if i = dst then some (h,.view a n layout) else none
  | .step (.openSlice i h a n) .. => if i = dst then some (h,.slice a n) else none
  | .step (.openWindow ⟨i,h,.lit 0,.reg n,none⟩) .. => if i = dst then some (h,.window n) else none
  | _ => none

private def carrier (g : Checked) (q : CheckedProc) (slot : Nat) (path : Core.PlacePath) (dst : Nat) :
    Option {m // Carrier g q slot path dst m} :=
  if same : slot = dst ∧ path = {} then some ⟨none,.same same.1 same.2⟩
  else q.code.toList.findSome? fun ins => do
    let (src,kind) ← source? dst ins
    if let .window n := kind then
      if src != slot then
        if bare : path = {} then
          let first ← (windowRoute slot src n).check g q dst
          let last ← (windowRoute src dst n).check g q
          return ⟨some (.window n),.bridge n src bare first.down last.down⟩
        else none
    let r : Route := ⟨⟨slot,path,src⟩,dst,kind⟩
    let ok ← r.check g q
    let ends ← r.seal g q
    return ⟨some kind,.issued r rfl rfl rfl ok.down ends.down⟩

/-- A view must open the requested interval in its declared layout.
    A slice lent as a view supplies its whole visible interval. -/
def scopedLoan (g : Checked) (q : CheckedProc) (inv : Invocation) (pos slot dst : Nat)
    (mode : Option Method) (want : Option Bounds) : Bool :=
  match mode with
  | some (.view _ _ layout) =>
    want.isSome && decide ((ObjectShape.opening g.records (Check.slotAt q.decl slot).ty
      (Check.slotAt q.decl dst).ty).toOption = some ⟨layout,.same⟩)
  | some (.elements .slice t) =>
    want.isNone && (Check.slotAt q.decl slot).ty == .slice t &&
      (Check.slotAt q.decl dst).ty == .view false t &&
      (g.findProc? inv.name).any fun callee =>
        callee.decl.args[pos]?.any fun formal =>
          callee.decl.args.all fun arg => !arg.roots.contains formal.name
  | _ => true

structure Bound (plan : InvocationPlan) (inv : Invocation) (p : Frame.Order.Program) (q : CheckedProc) (e : Surface.Expr) (x : NamedInput) where
  slot : Nat
  path : Core.PlacePath
  method : Option Method
  pos : Nat
  descriptor : Nat
  window : Option Bounds
  indexed : CarrierOf plan.arguments.scope e x p q inv.pc slot path
  suitable : Suitable inv
  named : Lexical p.script plan.arguments.scope e x
  origin : Addressed p (receiver p.script plan.arguments.scope e x) slot path
  opened : projected p q plan.arguments.scope e x slot descriptor method
  actual : inv.Argument plan.signature x.formal pos descriptor
  route : Carrier p.graph q slot path descriptor method
  request : Extent p q inv.pc (cutStride q slot descriptor method) (interval? e x) window
  scope : scopedLoan p.graph q inv pos slot descriptor method window
  form : accepts method window pos inv

/-- A slice or view opening may use the original operand when the copy
    is redundant. Check that operand's lifetime through the call too. -/
private def delivered (s : Frame.Script) (method : Option Method) (request : Grant) : Grant :=
  let actual (c : Windows.Coordinate) (wanted : Arg) :=
    if c.saved != c.value && (Capture.operand s c.value).toOption == some wanted then
      {c with saved := c.value, copied := c.ready}
    else c
  match method, request.bounds? with
  | some (.slice i n), some (a,b) | some (.view i n _), some (a,b) =>
    {request with bounds? := some (actual a i,actual b n)}
  | _, _ => request

def bind (plan : InvocationPlan) (inv : Invocation) (p : Frame.Order.Program) (q : CheckedProc)
    (e : Surface.Expr) (x : NamedInput) (request : Grant) : Result (Bound plan inv p q e x) := do
  let ⟨⟨slot,path⟩,source⟩ ← locate p (receiver p.script plan.arguments.scope e x)
  let nested ← Grants.source plan.arguments.scope e x request p q inv.pc slot path
  match h : inv.argument plan.signature x.formal with
  | .error why => throw why
  | .ok (pos,dst) =>
    let some ⟨method,issued⟩ := carrier p.graph q slot path dst | throw s!"missing carrier of '{x.actual}' at {dst}"
    let ⟨window,req⟩ ← extent p q inv.pc (cutStride q slot dst method) (interval? e x) (delivered p.script method request)
    if scope : scopedLoan p.graph q inv pos slot dst method window ∧ projected p q plan.arguments.scope e x slot dst method then
      if form : Suitable inv ∧ Lexical p.script plan.arguments.scope e x ∧ accepts method window pos inv then
        return ⟨slot,path,method,pos,dst,window,nested.down,form.1,form.2.1,source,scope.2,Invocation.position h,issued,req,scope.1,form.2.2⟩
    throw s!"different grant to '{x.formal}'"

abbrev Needed (x : Surface.Expr × NamedInput) := x.2.grant?.isSome = true ∨ (range? x.1).isSome = true

def Granted (plan : InvocationPlan) (inv : Invocation) (p : Frame.Order.Program) (q : CheckedProc) (x : Surface.Expr × NamedInput) :=
  Needed x → Nonempty (Bound plan inv p q x.1 x.2)

def inputs (plan : InvocationPlan) (inv : Invocation) (p : Frame.Order.Program) (q : CheckedProc) :
    (xs : List (Surface.Expr × NamedInput)) → Result (PLift (∀ x ∈ xs, Granted plan inv p q x))
  | [] => .ok ⟨by simp⟩
  | x::xs => do
    let tail_ ← inputs plan inv p q xs
    match h : x.2.grant? with
    | none =>
      if seen : (range? x.1).isNone then
        return ⟨List.forall_mem_cons.mpr ⟨(by simp [Granted,Needed,h,Option.isNone_iff_eq_none.mp seen]),tail_.down⟩⟩
      throw "missing grant for a window operand"
    | some w =>
      let ok ← bind plan inv p q _ _ w
      return ⟨List.forall_mem_cons.mpr ⟨fun _ => ⟨ok⟩,tail_.down⟩⟩

abbrev All (plan : InvocationPlan) (inv : Invocation) (p : Frame.Order.Program) (q : CheckedProc) :=
  ∀ pair ∈ plan.arguments.expanded.zip plan.arguments.inputs, Granted plan inv p q pair

def check (plan : InvocationPlan) (inv : Invocation) (p : Frame.Order.Program) (q : CheckedProc) :
    Result (PLift (All plan inv p q)) := inputs plan inv p q _

end Vive.Compiler.Correspondence.Framed.Grants
