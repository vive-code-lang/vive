-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.SystemRules
import ViveProofs.CoreSyntax.Ebnf.Ordinary.Procedure
import ViveProofs.CoreSyntax.Ebnf.ByteLayout
import ViveProofs.CoreSyntax.SystemOp.Valid
import ViveProofs.CoreSyntax.SystemOp.Instruction

/-! Acceptance of system-op is equivalent to a documented command
    with its declared operand roles. Combined with Core resolution
    this assigns precise primitive semantics to each derivation. -/
namespace ViveProofs.CoreSyntax.Ebnf.SystemRules
open Grammar (Rule Rules Supplies)
open Grammar.Rule (token ref)
open SystemOp (Role Family Scalar Decimal Command Form Meaning)
open Types (Each)

theorem decimal_iff : Accepts g (token "DECIMAL-WORD") ws ↔ ∃ w, ws = [w] ∧ Decimal w := by
  have checked (s : String) : vocabulary.token "DECIMAL-WORD" s ↔ Decimal s := by
    change s.toNat?.any (fun n => n < 2^64) ↔ ∃ n, Text.Natural s n ∧ n < 2^64
    simp only [←Text.toNat_iff]
    cases s.toNat? <;> simp
  simp only [token_iff,checked]

private theorem single {p q : String → Prop} :
    ((∃ w, ws = [w] ∧ p w) ∨ ∃ w, ws = [w] ∧ q w) ↔ ∃ w, ws = [w] ∧ (p w ∨ q w) := by
  constructor
  · rintro (⟨w,rfl,h⟩ | ⟨w,rfl,h⟩)
    · exact ⟨w,rfl,.inl h⟩
    · exact ⟨w,rfl,.inr h⟩
  · rintro ⟨w,rfl,h | h⟩
    · exact .inl ⟨w,rfl,h⟩
    · exact .inr ⟨w,rfl,h⟩

theorem role_iff (rules : SystemRules g) (k : Role) (ws : List String) :
    Accepts g (role k) ws ↔ ∃ w, ws = [w] ∧ k.accepts w := by
  cases k
  case name => exact name_iff
  case value =>
    rw [role,reference rules.word,operand,choice,name_iff,word_literal_iff]
    simp only [exists_and_left]
    exact single
  case decimal =>
    rw [role,reference rules.decimal,bank,choice,name_iff,decimal_iff]
    exact single

private theorem extend_iff (rules : SystemRules g) {start : Rule} {pred : String → Prop} (ks : List Role)
    (first : ∀ ts, Accepts g start ts ↔ ∃ hd, ts = [hd] ∧ pred hd) :
    Accepts g (extend start ks) ws ↔ ∃ verb args, ws = verb :: args ∧ pred verb ∧ Each Role.accepts ks args := by
  induction ks generalizing ws start pred with
  | nil =>
    rw [extend,first]
    constructor
    · rintro ⟨v,rfl,p⟩; exact ⟨v,[],rfl,p,.nil⟩
    · rintro ⟨v,_,rfl,p,empty⟩; cases empty; exact ⟨v,rfl,p⟩
  | cons k ks ih =>
    rw [extend,sequence]
    constructor
    · rintro ⟨_,_,rfl,a,b⟩
      obtain ⟨v,rfl,ok⟩ := (first _).mp a
      obtain ⟨_,_,rfl,word,more⟩ := (ih (rules.role_iff k)).mp b
      exact ⟨v,_,rfl,ok,.cons word more⟩
    · rintro ⟨v,_,rfl,ok,words⟩
      cases words with
      | cons x tail =>
        exact ⟨[v],_,rfl,(first _).mpr ⟨v,rfl,ok⟩,(ih (rules.role_iff k)).mpr ⟨_,_,rfl,x,tail⟩⟩

private theorem family (rules : SystemRules g) (f : Family) : Accepts g (group f) ws ↔ f.accepts ws := by
  have cmd (ts) : Accepts g (alternatives f.verbs (List.cons_ne_nil _ _)) ts ↔ ∃ tag, ts = [tag] ∧ tag ∈ f.verbs :=
    by simp only [alternatives_iff,and_comm]
  rw [group,rules.extend_iff _ cmd]
  exact ⟨fun ⟨op,args,eq,ok,valid⟩ => ⟨op,ok,args,eq,valid⟩,
    fun ⟨op,ok,args,eq,valid⟩ => ⟨op,args,eq,ok,valid⟩⟩

private theorem families (rules : SystemRules g) (f : Family) (fs : List Family) :
    Accepts g (collect f fs) ws ↔ ∃ x ∈ f :: fs, x.accepts ws := by
  induction fs generalizing f with
  | nil => simp [collect,rules.family]
  | cons x xs ih => rw [collect,choice,rules.family,ih]; simp

theorem form_iff (rules : SystemRules g) : Accepts g (ref "system-op") ws ↔ Form ws := by
  rw [reference rules.primitive,code,rules.families,SystemOp.form_iff]
  rfl

theorem resolved_iff (rules : SystemRules g) :
    Accepts g (ref "system-op") ws ∧ Vive.Core.Check.resolveOp p s ws = .ok op ↔
      ∃ cmd : Command, ws = cmd.words ∧ cmd.valid ∧ Meaning s cmd op := by
  rw [rules.form_iff]
  constructor
  · rintro ⟨⟨c,rfl,valid⟩,run⟩; exact ⟨c,rfl,valid,(SystemOp.resolve_iff _).mp run⟩
  · rintro ⟨c,rfl,valid,run⟩; exact ⟨⟨c,rfl,valid⟩,(SystemOp.resolve_iff _).mpr run⟩

theorem included (rules : SystemRules g) (forms : Supplies g instructions) (edges : Edges g)
    (c : Command) (valid : c.valid) (edge : Vive.Core.Check.Continuation) (targets : edge = .next ∨ Named true edge) :
    Accepts g (ref "instruction") (c.words ++ edge.words) := by
  have sys : Accepts g (ref "system-op") c.words := rules.form_iff.mpr ⟨c,rfl,valid⟩
  exact primitive_included forms edges edge (forms "primitive" (ref "system-op") (by simp [instructions]) vocabulary sys) targets

theorem admitted (rules : SystemRules g) (forms : Supplies g instructions) (edges : Edges g)
    (c : Command) (names_ : c.named d) (edge : Vive.Core.Check.Continuation) (targets : edge = .next ∨ Named true edge)
    (cut : CoreSyntax.Cut Decode.operand line.words c.words edge.words) (src : line.literalTable = none)
    (checked : Vive.Core.Check.resolveLine p (.ofProc d) labels size pc line none = .ok result) :
    Accepts g (ref "instruction") line.words := by
  obtain ⟨_,meaning,_⟩ := (SystemOp.instruction_iff c cut src).mp checked
  rw [cut.source]
  exact rules.included forms edges c (SystemOp.valid_of_meaning c names_ meaning) edge targets

theorem authored (rules : SystemRules g) (forms : Supplies g instructions) (edges : Edges g)
    (c : Command) (names_ : c.named d) (edge : Vive.Core.Check.Continuation) (targets : edge = .next ∨ Named true edge)
    (cut : CoreSyntax.Cut Decode.operand line.words c.words edge.words) (src : line.literalTable = none)
    (checked : Vive.Core.Check.resolveLine p (.ofProc d) labels size pc line none = .ok result)
    (statement : Vive.Source.statement ws = (mark,line.words)) (valid : ∀ n, mark = some n → Header.Name n) :
    Ordinary.BodyRow g ws := by
  rw [Ordinary.BodyRow,statement]
  exact .inl ⟨valid,.inr (Written.ofTokens (rules.admitted forms edges c names_ edge targets cut src checked))⟩

end ViveProofs.CoreSyntax.Ebnf.SystemRules
