-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Header.Assembly
import ViveProofs.CoreSyntax.Embedded.Inventory
import ViveProofs.CoreSyntax.Header.Dispatch

/-! The owner of an embedded frame is the previous Core procedure
    header, parsed before entering the braced block. Nominal type
    substitution preserves the header's physical location. -/
namespace ViveProofs.CoreSyntax.Embedded
open Vive.Source (Declaration)
open Vive.Source.Rows (Row)
open Vive.Source.Bodies (Context)
open Vive.Surface.Frame (TypeNames)
open Vive.Core.Result (bind_ok)

def location (d : Declaration) := (d.header.number,d.header.column,d.header.file)

private theorem unchanged (types : TypeNames) (d : Declaration) :
    location (types.declaration d) = location d := by
  simp only [Vive.Surface.Frame.TypeNames.declaration,Id.run,pure_bind]
  repeat' first | rfl | split

private theorem unparsed (types : TypeNames) (d : Declaration) (empty : d.procedure = none) :
    (types.declaration d).procedure = none := by
  simp only [Vive.Surface.Frame.TypeNames.declaration,empty,Id.run,pure_bind]
  repeat' first | rfl | exact empty | split

def draft (types : TypeNames) (line : Vive.Source.Line) := types.declaration {header := line}

def Parsed (types : TypeNames) (line : Vive.Source.Line) (d : Declaration) :=
  ∃ p, Header.Declared (draft types line).header.words p ∧
    d = types.declaration {draft types line with procedure := some p}

/-- A physical header's line tokens yield the exact retained
    declaration when read in the loader's nominal environment. -/
def Owner (ctx : Context) (r : Row) (d : Declaration) :=
  ∃ ws, Unicode.Sentence r.slice.toString.toList ws ∧ Parsed ctx.calls.nominals (File.located ctx.file r ws) d

theorem Owner.location (h : Owner ctx r d) :
    d.header.number = r.number ∧ d.header.column = 1 ∧ d.header.file = ctx.file := by
  obtain ⟨ws,_,p,_,rfl⟩ := h
  let input : Declaration := {header := File.located ctx.file r ws}
  let types := ctx.calls.nominals
  have eq := unchanged types {types.declaration input with procedure := some p}
  have old := unchanged types input
  exact ⟨congrArg Prod.fst (eq.trans old),congrArg (Prod.fst ∘ Prod.snd) (eq.trans old),
    congrArg (Prod.snd ∘ Prod.snd) (eq.trans old)⟩

private theorem opened (read : Vive.Source.Blocks.State.header s types line = .ok t) (clear : s.current = none)
    (found : t.current = some d) (procedure : d.procedure.isSome) : Parsed types line d := by
  have start : (draft types line).procedure = none := unparsed types {header := line} rfl
  simp only [Vive.Source.Blocks.State.header] at read
  split at read
  case h_1 | h_2 =>
    obtain ⟨_,_,read⟩ := bind_ok read
    cases read
    change s.current = some d at found
    rw [clear] at found
    contradiction
  case h_3 =>
    obtain ⟨p,header,ok⟩ := bind_ok read
    cases ok
    exact ⟨p,(Header.declared_iff start).mp header,(Option.some.inj found).symm⟩
  case h_4 =>
    obtain ⟨_,_,read⟩ := bind_ok read
    cases read
    cases Option.some.inj found
    change (draft types line).procedure.isSome = true at procedure
    rw [start] at procedure
    contradiction
  case h_6 =>
    obtain ⟨p,header,ok⟩ := bind_ok read
    cases ok
    exact ⟨p,Header.assembly_declared header,(Option.some.inj found).symm⟩
  case h_5 =>
    cases read
    cases Option.some.inj found
    change (draft types line).procedure.isSome = true at procedure
    rw [start] at procedure
    contradiction
  case h_7 =>
    cases read
    change s.current = some d at found
    rw [clear] at found
    contradiction

private theorem physical (read : File.PhysicalStep ctx r s t)
    (found : t.blocks.current = some d) (procedure : d.procedure.isSome) (empty : d.body.isEmpty) :
    s.blocks.current = some d ∨ Owner ctx r d := by
  obtain ⟨ws,blocks,words,read,rfl⟩ := read
  simp only [Vive.Source.Blocks.State.add] at read
  split at read
  · cases read
    exact .inl found
  obtain ⟨_,_,read⟩ := bind_ok read
  cases eq : s.blocks.current with
  | none =>
    simp only [eq] at read words
    obtain ⟨_,done,read⟩ := bind_ok read
    cases read
    exact .inr ⟨ws,words,opened done eq found procedure⟩
  | some prior =>
    simp only [eq] at read
    split at read
    · obtain ⟨_,_,read⟩ := bind_ok read
      cases read
      cases found
    · cases read
      cases Option.some.inj found
      simp at empty

private theorem closed (p : Payload ctx r last s d mode dest code t) : t.blocks.current = none := by
  unfold Payload at p
  split at p
  · obtain ⟨_,_,p⟩ := p
    split at p
    · cases p; rfl
    · obtain ⟨_,_,rfl⟩ := p; rfl
  · obtain ⟨_,rfl⟩ := p; rfl

private theorem instructions_size (roles text indent file c) (body : Array Vive.Source.Line) :
    body.size ≤ (Vive.Source.AssemblyText.read roles text indent file c body).2.size := by
  unfold Vive.Source.AssemblyText.read
  generalize Vive.Source.AssemblyText.quoteBraces body = braces
  fun_induction Vive.Source.AssemblyText.readRows roles braces text indent file c body
  all_goals rw [Vive.Source.AssemblyText.readRows]; simp_all +zetaDelta only [↓reduceDIte,↓reduceIte,Bool.false_eq_true,Nat.le_refl]
  rename_i ih
  apply Nat.le_trans _ ih
  split <;> simp

theorem step_owner (event : File.Event text ctx r s t skip) (found : t.blocks.current = some d)
    (proc : d.procedure.isSome) (empty : d.body.isEmpty) (prior : ¬d.isTypedAssembly) :
    s.blocks.current = some d ∨ Owner ctx r d := by
  unfold File.Event at event
  split at event
  · exact physical event.1 found proc empty
  · obtain ⟨_,_,_,_,_,_,_,_,payload,_⟩ := event
    rw [closed payload] at found
    contradiction
  · rename_i owner chosen
    dsimp only at event
    split at event
    · contradiction
    rename_i roles foundRoles
    have length := instructions_size roles text (Vive.Source.AssemblyText.width r.slice) ctx.file r.after (roles.start ctx.file r.number owner.body)
    obtain ⟨_,added,rfl,_⟩ := event
    cases Option.some.inj found
    have := Array.isEmpty_iff_size_eq_zero.mp empty
    dsimp only at this
    omega
  · exact .inl ((logical event).2 d found prior)
  · exact .inl (by rwa [(declarations ctx _ event.1).2] at found)
  all_goals first
    | obtain ⟨rfl,_⟩ := event; exact .inl found
    | obtain ⟨_,_,rfl,_⟩ := event; exact .inl found

theorem Recorded.owner (record : Recorded text ctx rows index item i start) :
    ∃ j row state, i ≤ j ∧ rows[j]? = some row ∧ Written text ctx row state index item ∧
      (start.blocks.current = some item.1 ∨ ∃ k head, k < j ∧ rows[k]? = some head ∧ Owner ctx head item.1) := by
  induction record with
  | write key _ w => exact ⟨_,_,_,Nat.le_refl _,key,w,.inl w.owner.1⟩
  | earlier key event _ ih =>
    obtain ⟨j,r,s,bound,at_,w,prior⟩ := ih
    refine ⟨j,r,s,by omega,at_,w,?_⟩
    rcases prior with active | opened
    · rcases step_owner event active w.owner.2.1 w.owner.2.2 w.physical with same | origin
      · exact .inl same
      · exact .inr ⟨_,_,by omega,key,origin⟩
    · exact .inr opened

/-- Two increasing indices in one source inventory, linking the
    procedure's parsed header to its later embedded body. -/
def Pair (text : String) (ctx : Context) (index : Nat) (item : Item) :=
  ∃ (i j : Nat) (head row : Row) (state : Vive.Source.Bodies.State), i < j ∧ (Vive.Source.Rows.all text)[i]? = some head ∧
    (Vive.Source.Rows.all text)[j]? = some row ∧ Owner ctx head item.1 ∧ Written text ctx row state index item

theorem pair (run : File.Grouped text ctx shapes module saved) (keep : ctx.retain = true)
    (hit : saved.frames[index]? = some item) : Pair text ctx index item := by
  obtain ⟨j,r,s,_,block,write,origin⟩ := (recorded run keep hit).owner
  rcases origin with empty | ⟨i,h,before,head,decl⟩
  · cases empty
  rw [Array.getElem?_toList] at head block
  exact ⟨i,j,h,r,s,before,head,block,decl,write⟩

end ViveProofs.CoreSyntax.Embedded
