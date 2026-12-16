-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Ordinary.Typed
import ViveProofs.CoreSyntax.Ebnf.ProcedureLine
import ViveProofs.CoreSyntax.Ebnf.Frame
import ViveProofs.CoreSyntax.Ebnf.Framed
import ViveProofs.CoreSyntax.Body.Label

/-! A physical source procedure whose clauses and instructions
    belong to the ordinary vocabulary derives from the linked
    procedure production, including labels, newlines and end. -/
namespace ViveProofs.CoreSyntax.Ebnf.Ordinary
open Grammar (Rules)
open Grammar.Rule (token ref)
open Vive.Source (Signature Declaration Line statement)
open Header (Name)

def Admissible (s : Signature) :=
  (∀ f ∈ s.entry, Allowed f) ∧ (∀ w ∈ s.ok.fields, ResultWord w) ∧ ∀ w ∈ s.err.fields, ResultWord w

abbrev UnwindRow (ws : List String) :=
  ws.head? = some "unwind" ∧ ws.tail ≠ [] ∧ ∀ n ∈ ws.tail, CoreSyntax.StorageOp.OperandName n

def BodyRow (g : Rules) (ws : List String) :=
  let (mark,body) := statement ws
  (∀ n, mark = some n → Name n) ∧ (body = [] ∨ Written g (ref "instruction") body) ∨ UnwindRow ws

private def labelWords (mark : Option String) := (mark.map (· ++ ":")).toList

private theorem full (h : Body.Statement ws mark body) : ws = labelWords mark ++ body := by
  cases h with
  | marked found => exact congrArg (· :: body) (congrArg String.mk found)
  | _ => rfl

private theorem printed (ok : ∀ n, mark = some n → Name n) : Written g (.optional label) (labelWords mark) := by
  cases mark with
  | none => exact Written.absent
  | some n => exact (Written.packed ((Packed.name (ok n rfl)).seq (Packed.lit ":"))).present

theorem labeled (valid : ∀ n, (statement ws).1 = some n → Name n)
    (body_ : (statement ws).2 = [] ∨ Written g t (statement ws).2) :
    Written g (.seq (.optional label) (.seq (.optional t) (.token "NL"))) (ws ++ ["\n"]) := by
  cases h : statement ws with
  | mk mark body =>
    rw [h] at valid body_
    have name_ := printed (g := g) valid
    have command : Written g (.optional t) body := by
      rcases body_ with rfl | ok
      · exact .absent
      · exact ok.present
    rw [full (Body.statement_iff.mp h),List.append_assoc]
    exact name_.seq (command.seq Written.nl)

theorem unwindRow (found : g.lookup "unwind-row" = some unwind) (h : UnwindRow ws) :
    Written g (ref "unwind-row") (ws ++ ["\n"]) := by
  obtain ⟨head,more,names⟩ := h
  cases ws with
  | nil => simp at head
  | cons cmd tail =>
    cases head
    cases tail with
    | nil => exact (more rfl).elim
    | cons first rest =>
      obtain ⟨key,keys⟩ := List.forall_mem_cons.mp names
      have operand n (valid : CoreSyntax.StorageOp.OperandName n) : Written g (token "OPERAND-NAME") [n] :=
        .ofTokens (operandName_iff.mpr ⟨n,rfl,valid⟩)
      exact .ref found ((Written.lit "unwind").seq ((operand _ key).seq
        ((Written.many fun n mem => operand n (keys n mem)).seq Written.nl)))

theorem Syntax.row (s : Syntax g) (src : BodyRow g ws) : Written g (ref "line") (ws ++ ["\n"]) := by
  refine .ref s.rules.line ?_
  rcases src with row | order
  · exact (labeled row.1 row.2).left
  · exact (unwindRow s.rules.unwind order).right

theorem Syntax.body (s : Syntax g) (lines : ∀ ws ∈ rows, BodyRow g ws) : Written g block (FrameRules.block rows) := by
  have all : ∀ ws ∈ rows.map FrameRules.printed, Written g (ref "line") ws := by
    intro ws hit
    obtain ⟨w,mem,rfl⟩ := List.mem_map.mp hit
    exact s.row (lines _ mem)
  exact Written.nl.seq ((Written.repeated all).seq ((Written.lit "end").seq Written.nl))

theorem Syntax.clauses (s : Syntax g) (header : (c : Segments).Forms sig) (allowed : Admissible sig) :
    Written g args c.words := by
  obtain ⟨_,_,_,items,yes,no,rfl⟩ := header
  have a := s.entry items allowed.1
  have b := s.outputs yes allowed.2.1
  have d := s.outputs no allowed.2.2
  have end_ := Written.authority (g := g) (Header.authority? c.no)
  unfold args Segments.words
  rw [←Header.suffix c.no]
  exact a.seq ((Written.lit "ok").seq (b.seq ((Written.lit "err").seq (d.seq end_))))

theorem Syntax.derives (s : Syntax g) (p : ProcedureLine) (valid : Name p.name) (spec : p.args.Forms sig)
    (ok : Admissible sig) (lines : ∀ ws ∈ rows, BodyRow g ws) :
    Written g (ref "procedure") (Vive.Source.sourceHeader (p.words "proc") ++ FrameRules.block rows) := by
  have rest := s.clauses spec ok
  have modifiers := (Written.flag "cold" p.cold).seq ((Written.flag "deadlock_free" p.deadlockFree).seq rest)
  have head := (Written.lit "proc").seq ((Written.name valid).seq modifiers)
  have showPub : Written g visibility (if p.hidden then [] else ["pub"]) := by
    cases p.hidden
    · exact ((Written.lit "pub").seq Written.absent).present
    · exact Written.absent
  have raw : Written g (ref "raw-header") (Vive.Source.sourceHeader (p.words "proc")) := by
    refine .ref s.rules.rawHeader ?_
    have out := showPub.seq head
    cases h : p.hidden <;>
      simpa [ProcedureLine.words,ProcedureLine.start,Header.modifiers,ProcedureLine.visibility,h,
        Vive.Source.sourceHeader,Vive.Source.usesPublicMarker,List.append_assoc] using out
  exact .ref s.rules.procedure (raw.left.seq (s.body lines))

def words (d : Declaration) := Vive.Source.sourceHeader d.header.words ++ FrameRules.block (d.body.toList.map Line.words)

theorem Syntax.physical (s : Syntax g) (prefix_ : ProcedureLine.Prefix "proc" d.header.words)
    (read : Declaration.parseProcedure d = .ok p) (known : Name p.name) (form : Admissible p.frame)
    (body_ : ∀ row ∈ d.body.toList, BodyRow g row.words) : Written g (ref "procedure") (words d) := by
  obtain ⟨line,head,_,name_,_,frame⟩ := (ProcedureLine.line_iff _ (.inl rfl)).mp ⟨prefix_,read⟩
  unfold words
  rw [←head]
  apply s.derives _ (name_ ▸ known) frame form
  intro ws mem
  obtain ⟨r,hit,rfl⟩ := List.mem_map.mp mem
  exact body_ r hit

end ViveProofs.CoreSyntax.Ebnf.Ordinary
