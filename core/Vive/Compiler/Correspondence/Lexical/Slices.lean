-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Lengths

/-! A projected word span is held in an ordinary place of the
    generated frame. Its provenance records the start and count
    relative to the incoming lexical root. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference

private def State.countEquals (s : State) (count start hi : Term) :
    Result (PLift (Fact s.facts fun v => count.eval v = (Term.binary .sub hi start).eval v)) := do
  if h : start = .lit 0 then
    if let .ok eq := s.same count hi then
      return ⟨fun v seen => by simp [eq.down v seen,h,Term.eval,Core.IR.Bin.eval]⟩
  s.same count (.binary .sub hi start)

def State.wordWindow (s : State) (root : String) (src : Nat) (lo hi : Term) :
    Result (PLift (∀ {v slots width}, s.Valid v slots width → ∃ p child, v.roots root = some (.words p) ∧
      (lo.eval v).toNat ≤ (hi.eval v).toNat ∧
      Span.project p (lo.eval v).toNat ((hi.eval v).toNat - (lo.eval v).toNat) = some child ∧
      slots[src]? = some (some (.span child)))) := do
  let span ← s.interval root lo hi
  match h : s.bank src with
  | .slice n start count =>
    if name : n = root then
      let off ← s.same start lo
      let sz ← s.countEquals count lo hi
      return ⟨fun {v} _ _ hv => by
        have held := hv.bank src
        rw [h,name] at held
        obtain ⟨p,child,eq,sel,seen⟩ := held
        obtain ⟨ok,_⟩ := span.down hv eq
        rw [off.down v hv.facts,sz.down v hv.facts,interval_count lo hi ok] at sel
        exact ⟨p,child,eq,ok,sel,seen⟩⟩
    throw s!"expected a slice of '{root}', found '{n}'"
  | _ => throw "expected a span projection"

private def fits (s : State) (n : String) (x y : Term) :=
  ∀ {v slots width d}, s.Valid v slots width → v.roots n = some d →
    (x.eval v).toNat + (y.eval v).toNat ≤ d.size

private def boundary (s : State) (root : String) (start count hi : Term) :
    Result (PLift (fits s root start count)) := do
  let span ← s.interval root start hi
  let eq ← s.countEquals count start hi
  return ⟨fun {v} _ _ _ valid see => by
    obtain ⟨ok,bound⟩ := span.down valid see
    rw [eq.down v valid.facts,interval_count start hi ok]; omega⟩

private def interval? (s : State) (root : String) (start count : Term) : Terms →
    Result (PLift (fits s root start count))
  | [] => .error "unproved span projection"
  | x::xs =>
    match boundary s root start count x with
    | .ok h => .ok h
    | .error _ => interval? s root start count xs

def Move.openSpan {q : CheckedProc} {s : State} (bounds : Terms)
    (site : q.code[pc]? = some (.step (.openSpan dst src a b) yes no)) : Result (Move q pc s) := do
  let .borrow root .words := s.bank src | throw "expected a root span"
  let port ← s.readWords root src
  let ⟨x,readX⟩ ← s.bank.operand a
  let ⟨y,readY⟩ ← s.bank.operand b
  let fit ← interval? s root x y (bounds ++ s.sizes.map Prod.snd)
  if room : dst < q.decl.slots.length then
    let c := Cell.slice root x y
    let t := {s with bank := s.bank.put dst c}
    return .one (.here yes t) (fun {v} {slots} hv => by
      obtain ⟨p,found,live⟩ := port.down hv
      have fits : (x.eval v).toNat + (y.eval v).toNat ≤ p.size := fit.down hv found
      have ok : ∃ child, Span.project p (x.eval v).toNat (y.eval v).toNat = some child := by
        simp [Span.project,fits]
      obtain ⟨child,selected⟩ := ok
      let val := some (Value.span child)
      have seen : c.holds v (some val) := ⟨p,child,found,selected,rfl⟩
      have read : Reference.readWords slots src = .ok p := by
        simp [Reference.readWords,live,bind,Except.bind,pure,Except.pure]
      exact ⟨slots.set! dst val,⟨hv.facts,Bank.updated hv.bank (by rwa [hv.size]) seen,by simpa using hv.size,hv.measured⟩,
        fun _ _ _ => by
          simp [Node.here,Site.target,Machine.advance,site,runOp,read,selected,val,
            Bank.read hv.bank readX,Bank.read hv.bank readY,bind,Except.bind,pure,Except.pure]⟩)
  throw "destination outside span frame"

end Vive.Compiler.Correspondence.Lexical
