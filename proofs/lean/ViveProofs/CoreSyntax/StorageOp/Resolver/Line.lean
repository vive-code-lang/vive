-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Decode.Words
import ViveProofs.CoreSyntax.StorageOp.Resolver.Complete
import ViveProofs.CoreSyntax.Physical.Tables.Checked

/-! The complete instruction decoder interprets a prepared
    call or a physical row with its own control and edges.
    A literal table supplies its checked width and contents. -/
namespace ViveProofs.CoreSyntax.StorageOp.Resolver
open Vive.Core
open Check (OperandScope Continuation resolveLine)
open Decode (Labels Label Control Connected operand)
open CoreSyntax.Physical.Tables (Ready)

def Action (rs : List Record) (s : OperandScope) (words : List String) (op : Op) (types : Option (List Ty)) : Option WordTable → Prop
  | none => (¬Decode.Layout words ∧ Meaning rs s words op) ∨
    ∃ q : Vive.Source.LayoutQuery, ∃ dst arg, words = [q.op,dst,arg] ∧ Decode.Measurement rs s types q dst arg op
  | some t => ∃ name i, words = ["table.lookup",name] ∧ Ready t ∧ SystemOp.Typed s name .word i ∧ op = .lookup i t

theorem action_iff : Decode.Primitive p s ws op types table ↔ Action p.records s ws op types table := by
  cases table <;> simp only [Decode.Primitive,Action,CoreSyntax.Physical.Tables.check_iff,SystemOp.typed_iff]
  constructor
  · intro read
    by_cases query : Decode.Layout ws
    · obtain ⟨q,dst,arg,rfl⟩ := query
      exact .inr ⟨q,dst,arg,rfl,(Decode.layout_iff q).mp read⟩
    rw [Decode.ordinary query,resolve_iff] at read
    exact .inl ⟨query,read⟩
  · rintro (⟨plain,m⟩ | ⟨q,_,_,rfl,m⟩)
    · rwa [Decode.ordinary plain,resolve_iff]
    · exact (Decode.layout_iff q).mpr m

def Step (rs : List Record) (s : OperandScope) (labels : Labels) (size pc : Nat) (line : Line) (ins : Instr) :=
  ∃ words op edge, Cut operand line.words words edge.words ∧
    Action rs s words op line.resolvedCall line.literalTable ∧ Connected labels size pc op edge ins

def Instruction (rs : List Record) (s : OperandScope) (labels : Labels) (size pc : Nat) (line : Line)
    (prepared : Option (Op × Continuation)) (ins : Instr) :=
  match prepared with
  | some (op,edge) => Connected labels size pc op edge ins
  | none => Control (Label labels) line.words ins ∨ (¬Decode.Direct line.words ∧ Step rs s labels size pc line ins)

theorem instruction_iff :
    Decode.Resolution p s labels size pc line call ins ↔ Instruction p.records s labels size pc line call ins := by
  rcases call with _ | ⟨op,edge⟩ <;> simp only [Decode.Resolution,Instruction,Decode.TextStep,Step,action_iff]

theorem line_iff : resolveLine p s labels size pc line call = .ok ins ↔
    Instruction p.records s labels size pc line call ins :=
  Decode.resolveLine_iff.trans instruction_iff

theorem line_refused_iff : (∃ err, resolveLine p s labels size pc line call = .error err) ↔
    ¬∃ ins, Instruction p.records s labels size pc line call ins := by
  simp only [←line_iff]
  cases resolveLine p s labels size pc line call <;> simp

end ViveProofs.CoreSyntax.StorageOp.Resolver
