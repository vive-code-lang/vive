-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Deferred
import Vive.Core.Check.Flow.Variadic

/-! The successful source flow traversal supplies the remaining static
    types for protocol words, backing stores and explicit loan endings. -/
namespace Vive.Core.Check.OperandScope
open Result
variable {g : Typing.Env} {c : TransferScope}

private theorem expect (ty : ∀ i, (c.slot i).ty = g.ty i) (ok : expectTy (c.slot i) t = .ok v) : g.ty i = t := by
  unfold expectTy at ok
  rw [ty] at ok
  split at ok <;> first | exact eq_of_beq (by assumption) | contradiction

private theorem checkedWord (ty : ∀ i, (c.slot i).ty = g.ty i) (bound : Within g.slots.size a)
    (ok : readWord c.decl c.slot s a = .ok v) : Word g a := by
  cases a
  · trivial
  obtain ⟨_,hit,_⟩ := bind_ok ok
  exact ⟨bound,expect ty hit⟩

private theorem checkedBank (ty : ∀ i, (c.slot i).ty = g.ty i) (bound : BankIndices g.slots.size op)
    (ok : transfer c pc held s (.bank op) = .ok v) : Typing.HasOperands g (.bank op) := by
  cases op
  case cleanup => exact operands True.intro True.intro
  case save n a =>
    obtain ⟨_,run,_⟩ := bind_ok ok
    obtain ⟨_,use,_⟩ := bind_ok run
    exact operands bound.1 ⟨True.intro,checkedWord ty bound.2 use⟩
  case restore d n =>
    obtain ⟨_,run,_⟩ := bind_ok ok
    obtain ⟨_,type_,_⟩ := bind_ok run
    exact operands ⟨bound.1,expect ty type_⟩ ⟨True.intro,bound.2⟩
  case copy d offset a start count =>
    obtain ⟨_,run,_⟩ := bind_ok ok
    obtain ⟨_,dst,run⟩ := bind_ok run
    obtain ⟨_,src,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨_,uses,_⟩ := bind_ok run
    have all := Flow.AccessFacts.eachM uses
    obtain ⟨hd,ha,ho,hs,hc⟩ := bound
    have wo := checkedWord ty ho (all offset (by simp))
    have ws := checkedWord ty hs (all start (by simp))
    have wc := checkedWord ty hc (all count (by simp))
    exact operands ⟨expect ty dst,expect ty src⟩ ⟨⟨⟨⟨⟨True.intro,hd⟩,wo⟩,ha⟩,ws⟩,wc⟩
  case views i body =>
    obtain ⟨_,run,_⟩ := bind_ok ok
    obtain ⟨_,dst,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    split at run <;> try contradiction
    exact operands ⟨expect ty dst,by assumption⟩ ⟨True.intro,bound⟩

private theorem checkedProtocol (ty : ∀ i, (c.slot i).ty = g.ty i) (bound : ProtocolIndices g.slots.size op)
    (ok : transfer c pc held s (.protocol op) = .ok v) : Typing.HasOperands g (.protocol op) := by
  cases op <;> try exact operands True.intro True.intro
  case sendWord =>
    obtain ⟨_,run,_⟩ := bind_ok ok
    obtain ⟨_,dst,_⟩ := bind_ok run
    exact operands (expect ty dst) ⟨True.intro,bound⟩
  case recvWord =>
    obtain ⟨_,run,_⟩ := bind_ok ok
    split at run <;> try contradiction
    rename_i valid
    rw [ty] at valid
    exact operands (eq_of_beq valid) ⟨True.intro,bound⟩

private theorem checkedEnd (ty : ∀ i, (c.slot i).ty = g.ty i) (args : c.decl.args.length = g.caller.args.length)
    (bound : ∀ i ∈ ids, i < g.slots.size) (ok : transfer c pc held s (.endLoans ids) = .ok v) :
    Typing.HasOperands g (.endLoans ids) := by
  obtain ⟨_,run,_⟩ := bind_ok ok
  obtain ⟨_,scan,_⟩ := bind_ok run
  constructor
  · refine each scan ?_
    intro i prev ack done
    by_cases test : (i ≥ c.decl.args.length && (c.slot i).ty.isLoan) = true <;>
      simp only [test,Bool.false_eq_true,↓reduceIte,pure_bind] at done <;> try contradiction
    split at done <;> try contradiction
    cases done
    exact ⟨⟨_,rfl⟩,by simpa [ty,args] using test⟩
  rw [Flow.AccessFacts.ends]
  simpa using bound

theorem Resolved.check (ready : Resolved g op) (ty : ∀ i, (c.slot i).ty = g.ty i)
    (args : c.decl.args.length = g.caller.args.length) (ok : transfer c pc held s op = .ok v) :
    Typing.HasOperands g op := by
  rcases ready with valid | bound
  · exact valid
  cases op <;> try contradiction
  case bank => exact checkedBank ty bound ok
  case protocol => exact checkedProtocol ty bound ok
  case endLoans => exact checkedEnd ty args bound ok

end Vive.Core.Check.OperandScope
