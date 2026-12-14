-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.Values

/-! A typed integer operation constructs a result in the destination interval. The guard and normalizer handle computed results, and an assignment inherits its operand’s refinement. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

private theorem normalized {d : IntDomain} (free : d.unrestricted)
    (run : some (d.rep.canonical w) = some out) : ∃ n, d.contains n ∧ out = intWord n := by
  refine ⟨d.rep.decode w, ?_, (Option.some.inj run).symm⟩
  have eq : d = .full d.rep := eq_of_beq free
  rw [eq]
  simpa [IntDomain.full,IntDomain.contains] using ObjectCodec.decoded d.rep w

private theorem contains {checked : Bool} (d : IntDomain) (fit : Representable d) (choice : checked ∨ d.unrestricted)
    (run : (if checked && !d.contains x then none else some (intWord (d.rep.decode (intWord x)))) = some out) :
    ∃ n, d.contains n ∧ out = intWord n := by
  split at run <;> try contradiction
  rename_i pass
  cases Option.some.inj run
  rcases choice with guard_|full
  · have allowed : d.contains x := by simpa [guard_] using pass
    rw [IntRep.decode_intWord _ _ (range_of_contains fit allowed)]
    exact ⟨_,allowed,rfl⟩
  exact normalized full (w := intWord x) rfl

private theorem pass {c : Prop} [Decidable c] {x : Option α} (run : (if c then none else x) = some v) : x = some v := by
  split at run <;> first | contradiction | assumption

private theorem calculated {op : IntOp} (fit : Representable op.dst) (choice : op.fn.checked ∨ op.dst.unrestricted)
    (run : op.eval a b = some out) : ∃ n, op.dst.contains n ∧ out = intWord n := by
  cases fn : op.fn <;> simp only [IntOp.eval,fn] at run <;> rw [fn] at choice
  case set | bits | band | bor | xor => exact normalized (choice.resolve_left (by decide)) run
  case div | rem | shiftL | shl | shiftR | shr => exact contains _ fit choice (pass run)
  all_goals exact contains _ fit choice run

private theorem argument {g : Env} {d : IntType} (values : Values g.records g.slots s) (fit : Representable d.storage)
    (valid : g.intArg (.integer d) d.storage true a) (read : readInteger s a = .ok w) : d.storage.contains (d.storage.rep.decode w) := by
  cases a with
  | reg i => exact values.read valid.2 fit valid.1 read
  | lit n => cases read; exact valid.2 rfl

private theorem assigned {g : Env} {d : IntType} (values : Values g.records g.slots s) (fit : Representable d.storage)
    (shape : Scalar g (.integer d) (.integer ⟨.set,src,d.storage⟩ a b)) (read : readInteger s a = .ok raw)
    (run : IntOp.eval ⟨.set,src,d.storage⟩ raw y = some out) : ∃ n, d.storage.contains n ∧ out = intWord n := by
  obtain ⟨_,source,repr,first,_⟩ := shape.2.2
  cases Option.some.inj source
  cases repr
  have legal := argument values fit first read
  change some (intWord (d.storage.rep.decode (intWord (d.storage.rep.decode raw)))) = some out at run
  rw [IntRep.decode_intWord _ _ (range_of_contains fit legal)] at run
  exact ⟨_,legal,(Option.some.inj run).symm⟩

private theorem comparison {op : IntOp} (test : op.fn.compares) (dst : op.dst = .word)
    (run : op.eval a b = some out) : out = 0 ∨ out = 1 := by
  obtain ⟨fn,src,d⟩ := op
  cases dst
  cases fn <;> try contradiction
  all_goals
    simp +decide [IntOp.eval,IntFn.checked] at run
    split at run <;> subst out <;> first | exact .inr rfl | exact .inl rfl

private theorem set_ {fn : IntFn} (ok : fn == .set) : fn = .set := by cases fn <;> first | rfl | contradiction

theorem integer {g : Env} (values : Values g.records g.slots s) (shape : Scalar g t (.integer op a b))
    (read : readInteger s a = .ok raw) (run : op.eval raw y = some out) : Denotes t (integerValue op.dst out) := by
  have ty := shape.1
  split at ty
  · rename_i comp
    obtain ⟨rfl,dst⟩ := ty
    rcases comparison comp dst run with rfl|rfl <;> rw [dst]
    · exact .inl rfl
    exact .inr rfl
  cases t <;> first | trivial | contradiction | skip
  rename_i d
  obtain ⟨fn,src,dst⟩ := op
  have same : d.storage = dst := Option.some.inj ty
  subst dst
  intro fit
  have yes : ∃ n, d.storage.contains n ∧ out = intWord n := by
    by_cases h : fn = .set
    · cases h
      exact assigned values fit shape read run
    exact calculated fit (shape.2.1.imp_right (fun alt => alt.resolve_left (fun ok => h (set_ ok)))) run
  obtain ⟨n,ok,rfl⟩ := yes
  exact ⟨n,ok,rfl⟩

end ViveProofs.Execution.Domains
