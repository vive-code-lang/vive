-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Syntax.Assembly
import Vive.Source.Word
import Vive.Core.TypeSyntax
import Vive.Frontend.Header
import Vive.Core.IR.CCall
import Vive.Std.GrantSyntax
import ViveProofs.Grammar.Derivation
import ViveProofs.Grammar.Literals.Symbols
import ViveProofs.CoreSyntax.Header.Symbols
import ViveProofs.CoreSyntax.StorageOp.Words
import ViveProofs.Text.Natural

/-! The lexical classes used by complete view programs and control
    edges. The ordinary lexer supplies these tokens without splitting
    punctuation inside an identifier or decimal numeral. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rules Rule)
open Text (Natural)

def vocabulary : Grammar.Vocabulary String where
  literal := (· == ·)
  token kind text := match kind with
    | "NAT" => text.toNat?.isSome
    | "DECIMAL-WORD" => text.toNat?.any (fun n => n < 2^64)
    | "C-SYMBOL" => Vive.Core.Foreign.isCSymbol text
    | "ABI-SCHEMA" => (Vive.Core.typeApplication text).isOk
    | "X86-FEATURE" => (Vive.Core.Assembly.Feature.parse .x86_64 text).isSome
    | "ARM-FEATURE" => (Vive.Core.Assembly.Feature.parse .aarch64 text).isSome
    | "ASM-NAME" | "PERMIT-SEGMENT" => Vive.Identifier.valid text
    | "ASM-CLOBBER" => Vive.Core.Assembly.validClobber text
    | "ASM-TEXT" => true
    | "QUOTED-BYTES" => (Vive.Core.ByteLiterals.decode text).isOk
    | "BE-QUOTED-BYTES" => (Vive.Core.ByteLiterals.decodePacked text).isOk
    | "TARGET-MACRO" => text.startsWith "__" && Vive.Identifier.valid text
    | "CORE-NAME" => Grammar.Lexical.physicalName text
    | "OPERAND-NAME" => decide (StorageOp.OperandName text)
    | "FIELD-PATH" => decide (StorageOp.Path text)
    | "FIELD-REF" => decide (StorageOp.Member text)
    | "LOAN-ROOT" => (Vive.Frontend.Header.lender text).isOk
    | "BYTE-EXTENT" => decide (StorageOp.Extent text)
    | "NEGATIVE-DECIMAL" => decide (StorageOp.Negative text)
    | "GENERIC-NAME" => (Vive.Core.nameArg text).isOk || (Vive.Core.declaredProc text).isOk
    | "TABLE-WORD" => if let .ok (some _) := Vive.Source.tableWord? text then true else false
    | "WORD-LITERAL" => if let .ok (some _) := Vive.Core.wordLiteral? text then true else false
    | "PATH" => text.endsWith ".vive" || text.contains '/'
    | "MODULE" => (text.splitOn ".").all (Vive.Identifier.valid · true)
    | "NL" => text == "\n"
    | "SYMBOL" => Vive.SourceSlots.symbol text
    | "NAME" | "LABEL" => Vive.Identifier.valid text true
    | "TYPE" => ((Vive.Frontend.Header.annotation "" text).bind (fun ann => Vive.Core.TypeExpr.read ann.1)).isOk
    | "TYPE-ARG" => (Vive.Core.TypeExpr.read text).isOk
    | "LAYOUT-TYPE" => (Vive.Core.TypeExpr.read (Vive.SourceSlots.operandLabel text)).isOk
    | "PUBSTATE" => (Vive.Std.GrantSyntax.publication text).isOk
    | "TXNSTATE" => (Vive.Std.GrantSyntax.transaction text).isOk
    | "CUT-CAPABILITY" => text.startsWith "@" && (Vive.Std.Primitives.grantCut? Vive.Std.Library.all [text]).isOk
    | _ => false

abbrev Accepts (g : Rules) := Grammar.Derives g vocabulary

theorem isOk_iff (r : Except ε α) : r.isOk ↔ ∃ x, r = .ok x := by
  cases r <;> simp [Except.isOk, Except.toBool]

theorem token_iff : Accepts g (.token kind) ws ↔ ∃ w, ws = [w] ∧ vocabulary.token kind w := by
  constructor
  · intro h; cases h with | token ok => exact ⟨_,rfl,ok⟩
  · rintro ⟨_,rfl,ok⟩; exact .token ok

theorem literal_iff : Accepts g (.literal s) ws ↔ ws = [s] := by
  constructor
  · intro h
    cases h with
    | literal e => rw [eq_of_beq e]
  · rintro rfl; exact .literal (beq_self_eq_true s)

theorem numeral_token (read : String → Vive.Core.Result (Option UInt64)) (num : String → Nat → Prop)
    (tok : ∀ s, vocabulary.token k s = (if let .ok (some _) := read s then true else false))
    (ok : ∀ s w, read s = .ok (some w) ↔ num s w.toNat) :
    Accepts g (.token k) ws ↔ ∃ s w, ws = [s] ∧ num s (UInt64.toNat w) := by
  have lex (s : String) : vocabulary.token k s ↔ ∃ w, num s (UInt64.toNat w) := by
    simp only [tok,←ok]
    rcases read s with _ | (_ | _) <;> simp
  simp only [token_iff,lex,exists_and_left]

theorem number_iff : Accepts g (.token "NAT") ws ↔ ∃ text n, ws = [text] ∧ Natural text n := by
  constructor
  · intro h
    cases h with
    | token t =>
      obtain ⟨n,read⟩ := Option.isSome_iff_exists.mp t
      exact ⟨_,n,rfl,(Text.toNat_iff _).mp read⟩
  · rintro ⟨t,n,rfl,val⟩
    exact .token (Option.isSome_iff_exists.mpr ⟨n,(Text.toNat_iff t).mpr val⟩)

theorem symbol_iff : Accepts g (.token "SYMBOL") ws ↔ ∃ text, ws = [text] ∧ Header.Symbol text := by
  constructor
  · intro h
    cases h with | token t => exact ⟨_,rfl,Header.symbol_iff.mp t⟩
  · rintro ⟨text,rfl,h⟩
    exact .token (Header.symbol_iff.mpr h)

theorem name_iff : Accepts g (.token "NAME") ws ↔ ∃ text, ws = [text] ∧ Header.Name text := by
  constructor
  · intro h
    cases h with | token t => exact ⟨_,rfl,(Grammar.Lexical.name_iff _ true).mp t⟩
  · rintro ⟨text,rfl,h⟩
    exact .token ((Grammar.Lexical.name_iff _ true).mpr h)

theorem reference (found : g.lookup n = some term) : Accepts g (.ref n) ws ↔ Accepts g term ws := by
  constructor
  · intro d
    cases d with
    | ref hit body =>
      cases Option.some.inj (hit.symm.trans found)
      exact body
  · exact .ref found

theorem choice : Accepts g (.alt a b) ws ↔ Accepts g a ws ∨ Accepts g b ws := by
  constructor
  · intro h; cases h with
    | left a => exact .inl a
    | right b => exact .inr b
  · rintro (a | b)
    · exact .left a
    · exact .right b

def alternatives : (ws : List String) → ws ≠ [] → Rule
  | [], h => (h rfl).elim
  | [x], _ => .literal x
  | x::y::ys, _ => .alt (.literal x) (alternatives (y::ys) (by simp))

theorem alternatives_iff {names : List String} {nonempty : names ≠ []} :
    Accepts g (alternatives names nonempty) ws ↔ ∃ n ∈ names, ws = [n] := by
  induction names with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp [alternatives,literal_iff]
    | cons y ys =>
      rw [alternatives,choice,ih,literal_iff]
      simp

theorem sequence : Accepts g (.seq a b) ws ↔ ∃ xs ys, ws = xs ++ ys ∧ Accepts g a xs ∧ Accepts g b ys := by
  constructor
  · intro h; cases h with | seq x y => exact ⟨_,_,rfl,x,y⟩
  · rintro ⟨_,_,rfl,a,b⟩; exact .seq a b

theorem series {P : α → Prop} {emit : α → List String}
    (one : ∀ ws, Accepts g shape ws ↔ ∃ a, P a ∧ ws = emit a) :
    Accepts g (Rule.many shape) ws ↔ ∃ xs, (∀ x ∈ xs, P x) ∧ ws = List.flatMap emit xs := by
  constructor
  · intro h
    generalize eq : Rule.many shape = t at h
    induction h with
    | nil => exact ⟨[],by simp,rfl⟩
    | more first _ _ ih =>
      cases eq
      obtain ⟨a,ok,rfl⟩ := (one _).mp first
      obtain ⟨tail,all,rfl⟩ := ih rfl
      exact ⟨a::tail,List.forall_mem_cons.mpr ⟨ok,all⟩,by simp⟩
    | _ => cases eq
  · rintro ⟨xs,all,rfl⟩
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      obtain ⟨ok,rest⟩ := List.forall_mem_cons.mp all
      rw [List.flatMap_cons]
      exact .more ((one _).mpr ⟨x,ok,rfl⟩) (ih rest)

theorem keyword : Accepts g (.seq (.literal s) right) ws ↔ ∃ rest, ws = s :: rest ∧ Accepts g right rest := by
  rw [sequence]
  simp only [literal_iff]
  exact ⟨fun ⟨_,ys,eq,rfl,rest⟩ => ⟨ys,eq,rest⟩, fun ⟨ys,eq,rest⟩ => ⟨[s],ys,eq,rfl,rest⟩⟩

theorem number_first : Accepts g (.seq (.token "NAT") right) ws ↔
    ∃ text n rest, ws = text :: rest ∧ Natural text n ∧ Accepts g right rest := by
  rw [sequence]
  simp only [number_iff]
  constructor
  · rintro ⟨_,_,rfl,⟨t,n,rfl,val⟩,d⟩; exact ⟨t,n,_,rfl,val,d⟩
  · rintro ⟨t,n,_,rfl,val,d⟩; exact ⟨[t],_,rfl,⟨t,n,rfl,val⟩,d⟩

theorem optional : Accepts g (.optional shape) ws ↔ ws = [] ∨ Accepts g shape ws := by
  constructor
  · intro h
    cases h with
    | absent => exact .inl rfl
    | present d => exact .inr d
  · rintro (rfl | shape)
    · exact .absent
    · exact .present shape

private theorem token_first {g k right ws} {P : String → Prop}
    (id : ∀ xs, Accepts g (.token k) xs ↔ ∃ n, xs = [n] ∧ P n) :
    Accepts g (.seq (.token k) right) ws ↔
      ∃ n rest, ws = n :: rest ∧ P n ∧ Accepts g right rest := by
  rw [sequence]
  simp only [id]
  constructor
  · rintro ⟨_,_,rfl,⟨t,rfl,val⟩,d⟩; exact ⟨t,_,rfl,val,d⟩
  · rintro ⟨t,_,rfl,val,d⟩; exact ⟨[t],_,rfl,⟨t,rfl,val⟩,d⟩

theorem coreName_first : Accepts g (.seq (.token "CORE-NAME") right) ws ↔
    ∃ name rest, ws = name :: rest ∧ Grammar.Lexical.PhysicalName name ∧ Accepts g right rest :=
  token_first (fun _ => by simp only [token_iff,vocabulary,Grammar.Lexical.physical_iff])

theorem operandName_iff : Accepts g (.token "OPERAND-NAME") ws ↔ ∃ text, ws = [text] ∧ StorageOp.OperandName text := by
  simp only [token_iff,vocabulary,decide_eq_true_eq]

theorem operandName_first : Accepts g (.seq (.token "OPERAND-NAME") right) ws ↔
    ∃ name rest, ws = name :: rest ∧ StorageOp.OperandName name ∧ Accepts g right rest :=
  token_first fun _ => operandName_iff

theorem name_first : Accepts g (.seq (.token "NAME") right) ws ↔
    ∃ name rest, ws = name :: rest ∧ Header.Name name ∧ Accepts g right rest :=
  token_first fun _ => name_iff

theorem symbol_first : Accepts g (.seq (.token "SYMBOL") right) ws ↔
    ∃ name rest, ws = name :: rest ∧ Header.Symbol name ∧ Accepts g right rest :=
  token_first fun _ => symbol_iff

end ViveProofs.CoreSyntax.Ebnf
