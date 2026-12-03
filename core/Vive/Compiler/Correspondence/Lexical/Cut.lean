-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Geometry
import Vive.Compiler.Correspondence.Lexical.AccessSteps

/-! The two operands of a physical split determine an absolute
    interval in the enclosing root. A redundant length query reads
    the current interval without changing its state. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.IR Core.Reference
namespace Subregion

private def limit (s : State) (start size width : Term) :
    Result (PLift (Fact s.facts fun v => (start.eval v).toNat + (size.eval v).toNat ≤ (width.eval v).toNat)) := do
  if zero : start = .lit 0 then
    let some in_ := s.facts.prove ⟨.atMost,size,width⟩ | throw "unbounded partition prefix"
    return ⟨fun v hv => by simpa [zero,Term.eval,Test.holds,WordRelation.holds] using in_.down v hv⟩
  let end_ := advance start size
  if let some left := s.facts.prove ⟨.atMost,start,end_⟩ then
    if let some right := s.facts.prove ⟨.atMost,end_,width⟩ then
      return ⟨fun v hv => by
        have a := left.down v hv
        have b := right.down v hv
        simp only [end_,Test.holds,WordRelation.holds,advance_eq,UInt64.toNat_add] at a b
        have := (start.eval v).toNat_lt
        have := (size.eval v).toNat_lt
        dsimp; omega⟩
  let sub ← s.same size (.binary .sub width start)
  let some in_ := s.facts.prove ⟨.atMost,start,width⟩ | throw "unbounded partition suffix"
  return ⟨fun v hv => by
    have ok : (start.eval v).toNat ≤ (width.eval v).toNat := in_.down v hv
    dsimp only
    rw [sub.down v hv,interval_count start width ok]; omega⟩

def linked (s : State) (src : Nat) (cut : CallWindow) (cell : Cell) :=
  ∀ {v slots n}, s.Valid v slots n → ∃ parent child, readByteView slots src = .ok parent ∧
    WindowSlice slots cut parent child ∧ cell.holds v (some (some (.byteView child)))

def narrow (s : State) (src : Nat) (cut : CallWindow) : Result {cell // linked s src cut cell} := do
  let ⟨p,covered⟩ ← extent s src
  let ⟨x,off⟩ ← s.bank.operand cut.start
  let ⟨y,width⟩ ← s.bank.operand cut.count
  let fit ← limit s x y p.width
  let lo := advance p.lo x
  let hi := advance p.lo (advance x y)
  return ⟨.piece p.name lo hi,fun {v} _ _ valid => by
    obtain ⟨root,current,orig,base,here⟩ := covered valid
    have small := (p.hi.eval v).toNat_lt
    have ok := base.order
    have bounds := fit.down v valid.facts
    rw [Part.width,interval_count _ _ ok] at bounds
    obtain ⟨d,proj,sub⟩ := base.split (y.eval v).toNat_lt bounds
    refine ⟨current,d,?_,⟨_,_,Bank.read valid.bank off,Bank.read valid.bank width,proj⟩,root,d,orig,?_,rfl⟩
    · simp [readByteView,liveAt,here,bind,Except.bind,pure,Except.pure]
    · have a := advance_nat (v := v.words) x y (by omega)
      have b := advance_nat (v := v.words) p.lo x (by omega)
      have c := advance_nat (v := v.words) p.lo (advance x y) (by rw [a]; omega)
      dsimp only [lo,hi]
      rw [c,b,a]
      exact sub⟩

def reload {q : CheckedProc} (site : q.code[pc]? = some (.step (.len dst src) yes no)) (s : State) :
    Result (Move q pc s) := do
  let ⟨p,covered⟩ ← extent s src
  if room : dst < q.decl.slots.length then
    return .one (.here yes (s.put dst p.width)) (fun {v} {slots} h => by
      obtain ⟨root,b,_,ok,seen⟩ := covered h
      have val := width_eq (p := p) ok
      refine ⟨_,h.put room p.width,fun graph policy mem => ?_⟩
      have run := Access.length_step (policy := policy) (mem := mem) (dst := dst) (d := .bytes b) (held_live seen)
      simp [Machine.advance,site,run,Access.effect,Access.apply,Access.save,Borrow.size,Node.here,Site.target,
        val,bind,Except.bind,pure,Except.pure])
  throw "length slot outside the frame"

end Subregion

end Vive.Compiler.Correspondence.Lexical
