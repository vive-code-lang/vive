-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Grants.Borrowing
import Vive.Compiler.Correspondence.Continuations
import Vive.Core.Reference.ElementLoan

/-! An issued byte region must be restored after every consuming
    call on each path that returns from the enclosing procedure.
    A returned child may extend the interval past further uses. -/
namespace Vive.Compiler.Correspondence.Framed.Grants
open Core Reference
open Frame.Order (Continuation Actual Event Performs)

inductive Encoding where
  | dense
  | elements (extent : LoanExtent) (element : Ty)

def Method.encoding? : Method → Option Encoding
  | .dense => some .dense
  | .elements n t => some (.elements n t)
  | .shared | .slice .. | .view .. | .window .. => none

def Encoding.restore (dst holder : Nat) (edit : Bool) : Encoding → Op
  | .dense => .returnOctets dst holder edit
  | .elements n t => .object (.restore holder dst n t edit)

structure Release where
  slot : Nat
  holder : Nat
  method : Encoding
  edit : Bool
  operand : Nat

def Route.closing (r : Route) (q : CheckedProc) (m : Encoding) (operand := r.target) : Release :=
  ⟨r.target,r.holder,m,(Check.slotAt q.decl r.target).ty.isExclusiveView,operand⟩

namespace Release
variable {h : Release} {q : CheckedProc} {pc : Nat}

def op (h : Release) := h.method.restore h.slot h.holder h.edit

def needs (d : Nat) : Op → Bool | .call _ _ args _ => args.contains d | _ => false

def flow (h : Release) : Consumer Bool :=
  ⟨h.operand,false,fun action _ pending => needs h.operand action || (pending && decide (action ≠ h.op)),not⟩

def final (q : CheckedProc) (pc : Nat) := (q.code[pc]? : Option Instr) matches some (.ret _)

def Released (h : Release) (g : Checked) (q : CheckedProc) :=
  ∀ pc mode, h.flow.Seen g q pc mode → final q pc = true → h.flow.ready mode = true

def check (h : Release) (g : Checked) (q : CheckedProc) : Option (PLift (h.Released g q)) :=
  (h.flow.checkAt g q (final q) "unrestored sequence loan").toOption

def Recovered (m : Encoding) (dst holder : Nat) (edit : Bool) (s : Slots) (mem : Memory) (after : Effect) : Prop :=
  match m with
  | .dense => ∃ v, returnOctets s mem dst holder edit = Except.ok (v,after.mem) ∧ after.slots = s.set! holder (some v)
  | .elements extent t => ∃ v, returnOctets s mem dst holder false = Except.ok (v,after.mem) ∧
    (if edit then ∃ (view : ByteView) (item : Reference.Value), readByteView s dst = Except.ok view ∧
      (if view.external then ElementLoan.restore extent t mem.regions[view.region]! v = some item else item = v) ∧
      after.slots = s.set! holder (some item)
     else after.slots = s)

theorem recovery {o : Op} (he : o = h.op) (ran : Performs g d policy s o e tag t) :
    ∃ m eff, runOp policy s m h.op = .ok eff ∧ eff.ok = true ∧ t = eff.slots ∧ e = .primitive m eff ∧
      Recovered h.method h.slot h.holder h.edit s m eff := by
  obtain ⟨i,j,method,edit⟩ := h
  cases ran with
  | primitive raw =>
    rw [he] at raw
    cases method with
    | dense =>
      obtain ⟨⟨v,_⟩,back,done⟩ := Result.bind_ok raw
      cases done
      exact ⟨_,_,raw,rfl,rfl,rfl,v,back,rfl⟩
    | elements n el =>
      obtain ⟨v,ret,tag,same⟩ := ElementLoan.restored raw
      exact ⟨_,_,raw,tag,rfl,rfl,v,ret,same⟩
  | denied may => rw [he] at may; cases method <;> contradiction
  | scheduled got => cases got <;> cases method <;> cases he
  | declined | returned => cases method <;> cases he

def Occurs (h : Release) (g : Checked) (q : CheckedProc) (policy : RunPolicy) (from_ : Nat) (start : Slots)
    (log : List Event) (last : List Event) := ∃ i slots prefix_ y n mem after,
  Continuation g q policy from_ start log i slots prefix_ ∧ q.code[i]? = some (.step h.op y n) ∧
    runOp policy slots mem h.op = .ok after ∧ after.ok = true ∧
    (prefix_++[.primitive mem after]) <+: last ∧ Recovered h.method h.slot h.holder h.edit slots mem after

private theorem Occurs.append (hit : h.Occurs g q policy first s log events) (pref : events <+: last) :
    h.Occurs g q policy first s log last := by
  obtain ⟨i,slots,prior,y,n,mem,eff,path,op,act,ok,prefix_,vals⟩ := hit
  exact ⟨i,slots,prior,y,n,mem,eff,path,op,act,ok,prefix_.trans pref,vals⟩

private theorem reaches (tail_ : Continuation g q policy first s log j t last) (ready : h.flow.Seen g q first true) :
    h.flow.Seen g q j true ∨ h.Occurs g q policy first s log last := by
  induction tail_ with
  | here => exact .inl ready
  | next path step ih =>
    cases step with
    | jump fetch => exact ih.imp_left (·.jump fetch)
    | stay => exact ih
    | localTransfer h => contradiction
    | @act o _ _ _ _ _ _ _ fetch ran =>
      rcases ih with hold|got
      · by_cases e : o = h.op
        · obtain ⟨m,eff,raw,ok,_,rfl,values⟩ := recovery e ran
          exact .inr ⟨_,_,_,_,_,m,eff,path,e ▸ fetch,raw,ok,by simp,values⟩
        · exact .inl (by simpa [flow,e] using hold.act fetch ran)
      · exact .inr (got.append (List.prefix_append ..))

theorem Released.occurs (h : Release) (ok : h.Released g q) (use_ : h.operand ∈ args)
    (run : Actual g q policy init pc slots log) (site : q.code[pc]? = some (.step (.call name_ ts args ws) yes no))
    (done : Performs g q.decl policy slots (.call name_ ts args ws) e tag t)
    (suffix : Continuation g q policy (if tag then yes else no) t (log++[e]) last out events)
    (ret : q.code[last]? = some (.ret status)) : h.Occurs g q policy (if tag then yes else no) t (log++[e]) events := by
  obtain ⟨_,seen⟩ := h.flow.history run
  have prior := seen.act site done
  have ready : h.flow.Seen g q (if tag then yes else no) true := by
    simpa [flow,needs,use_] using prior
  rcases reaches suffix ready with open_|closed
  · have := ok _ _ open_ (by simp [final,ret])
    contradiction
  · exact closed

end Release

def Sealed (r : Route) (g : Checked) (q : CheckedProc) (arg := r.target) :=
  ∀ m, r.method.encoding? = some m →
    let h := r.closing q m arg
    h.Released g q ∧ (h.edit → r.toPlace.bare)

def Route.seal (r : Route) (g : Checked) (q : CheckedProc) (arg := r.target) : Option (PLift (Sealed r g q arg)) :=
  match h : r.method.encoding? with
  | none => some ⟨by simp [Sealed,h]⟩
  | some m => do
    let release := r.closing q m arg
    let ok ← release.check g q
    if bare : release.edit → r.toPlace.bare then
      return ⟨by
        intro enc same
        cases Option.some.inj (same.symm.trans h)
        exact ⟨ok.down,bare⟩⟩
    none

end Vive.Compiler.Correspondence.Framed.Grants
