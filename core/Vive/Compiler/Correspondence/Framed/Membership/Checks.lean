-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Membership.Patterns
import Vive.Compiler.Correspondence.Framed.Captured

/-! Resolve a membership query and check the test sequence starting
    after the subject and any dynamic bounds have been evaluated. -/
namespace Vive.Compiler.Correspondence.Framed.Collection
open Core Reference
open Frame.Order (Actual Reached Continuation Crosses)

def Style.resolve (script : Frame.Script) : Style String String → Result (Style Arg Nat)
  | .bytes layout => do
    let scope := Check.OperandScope.ofProc (ValueInputs.bodyScope script.frame)
    let layout ← layout.mapM fun b => do
      return Bitmap.mk b.count (← b.payload?.mapM scope.index) (← scope.index b.bit) b.jump
    return .bytes layout
  | .words jump => .ok (.words jump)
  | .bounds lo hi => do return .bounds (← Capture.operand script lo) (← Capture.operand script hi)
  | .constants => .ok .constants

structure Reading (site : Site) (script : Frame.Script) where
  subject : Arg
  style : Style Arg Nat
  pattern : Pattern Arg Nat
  first : Nat
  yes : Nat
  no : Nat
  original : written site.token style = some pattern
  value : Capture.operand script site.subject = .ok subject
  endpoints : site.style.resolve script = .ok style
  at_ : Capture.lookup script site.first = .ok first
  hit : Capture.lookup script site.yes = .ok yes
  miss : Capture.lookup script site.no = .ok no

private def capture (r : Result α) : Result {x // r = .ok x} :=
  match r with
  | .ok x => .ok ⟨x,rfl⟩
  | .error e => .error e

def Site.read (site : Site) (script : Frame.Script) : Result (Reading site script) := do
  let style ← capture (site.style.resolve script)
  match parse : written site.token style.val with
  | none => throw "membership syntax"
  | some pat =>
    let x ← capture (Capture.operand script site.subject)
    let at_ ← capture (Capture.lookup script site.first)
    let yes ← capture (Capture.lookup script site.yes)
    let no ← capture (Capture.lookup script site.no)
    return ⟨x.val,style.val,pat,at_.val,yes.val,no.val,parse,x.property,style.property,at_.property,yes.property,no.property⟩

def Reading.answer (r : Reading site script) (s : Slots) := do
  let x ← readArg s r.subject
  r.pattern.decideAt s x.toNat

def Reading.target (r : Reading site script) (v : Bool) := if v then r.yes else r.no

def Reading.code (r : Reading site script) := r.pattern.branches r.subject r.yes r.no

abbrev Reading.Valid (r : Reading site script) (p : Frame.Order.Program) (q : CheckedProc) :=
  r.pattern.Valid r.subject ∧ r.code.fits p q r.first = true

theorem Reading.Valid.reaches {r : Reading site script} (valid : r.Valid p q) (ans : r.answer s = .ok found)
    (align : Frame.Order.Valid p q) (width : start.size = q.decl.slots.length)
    (at_ : Reached p q r.first pc) (seen : Actual p.graph q policy start pc s log)
    (path : Continuation p.graph q policy pc s log end_ out events) (ret : q.code[end_]? = some (.ret ok)) :
    Crosses p q policy (r.target found) (fun _ => True) pc s log end_ out events := by
  obtain ⟨_,get,choice⟩ := Result.bind_ok ans
  have dest := valid.1.answer (yes := r.yes) (no := r.no) get choice
  obtain ⟨mid,x,sample,loc,_,before,after⟩ := Code.reaches valid.2 dest align width at_ seen path ret
  exact ⟨mid,x,sample,loc,True.intro,before,after⟩

def Site.Correct (site : Site) (p : Frame.Order.Program) (q : CheckedProc) :=
  ∃ r, site.read p.script = .ok r ∧ r.Valid p q

def Site.certify (site : Site) (p : Frame.Order.Program) (q : CheckedProc) : Result (PLift (site.Correct p q)) := do
  match got : site.read p.script with
  | .error e => throw e
  | .ok reading =>
    if ok : reading.Valid p q then return ⟨reading,got,ok⟩
    else throw s!"membership at {site.token.site.line} differs from its declared set"

def all (p : Frame.Order.Program) (q : CheckedProc) : (xs : List Site) → Result (PLift (∀ x ∈ xs, x.Correct p q))
  | [] => .ok ⟨by simp⟩
  | x::xs => do
    let head ← x.certify p q
    let tail ← all p q xs
    return ⟨List.forall_mem_cons.mpr ⟨head.down,tail.down⟩⟩

end Vive.Compiler.Correspondence.Framed.Collection
