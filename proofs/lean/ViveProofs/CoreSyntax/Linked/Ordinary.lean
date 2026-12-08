-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Linked.Program
import ViveProofs.CoreSyntax.Resolved.Header
import ViveProofs.CoreSyntax.Body.Position

/-! Each ordinary procedure in a successfully linked module has a
    typed worker. Both its signature and its ordered, located body
    derive from that single source declaration. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Source (Declaration Procedure)
open Vive.Core (Proc ProcedureName problemAt)
open Vive.Frontend (Vocabulary Inputs parseModule procedure locatedLine rawSignature decorate)
open Vive.Frontend.Inputs (classify ordinary)
open Header (bind_iff)

inductive Physical : List String → Prop where
  | exported : Physical ("proc" :: rest)
  | local_ : Physical ("private" :: "proc" :: rest)
  | policy : Physical ("policy" :: "proc" :: rest)

theorem physical_iff (path : String) (form : Physical (d : Declaration).header.words) :
    classify path d = .ok item ↔
      ∃ src, d.procedure = some src ∧ d.body.isEmpty = false ∧ Inputs.Item.proc (ordinary path d src) = item := by
  have yes : d.words.head? = some "proc" := by
    unfold Declaration.words
    generalize d.header.words = ws at form ⊢
    cases form <;> rfl
  unfold classify
  dsimp only
  rw [if_pos (beq_iff_eq.mpr yes)]
  cases d.procedure <;> cases d.body.isEmpty
  all_goals first
    | change (Except.error (_ : String) = .ok item ↔ _)
    | change (Except.ok (ε := String) _ = .ok item ↔ _)
  all_goals simp

theorem expands_ordinary (v : Vocabulary) :
    v.expand (ordinary path d src) = .ok [ordinary path d src] := rfl

def Contract (v : Vocabulary) (file : Inputs) (d : Declaration) (src : Procedure) (n : ProcedureName) (p : Proc) :=
  Resolved.Contract v.types.resolve file.imports (locatedLine file.path d.header).location
    file.path src.name d.isPrivate src.frame n p

def entry (v : Vocabulary) (f : Inputs) (d : Declaration) (src : Procedure) (header : Proc) :=
  let p := decorate (v.scoped f.path (ordinary f.path d src)) header
  {p with args := Vive.Frontend.Header.resultOrigins src.frame p.args}

def BodyRead (v : Vocabulary) (f : Inputs) (d : Declaration) (src : Procedure) (head result : Proc) :=
  Vive.Frontend.Body.read v.types.resolve v.records v.fields (locatedLine f.path d.header).location
    (entry v f d src head) (d.body.map (locatedLine f.path)) = .ok result

def Typed (v : Vocabulary) (f : Inputs) (d : Declaration) (src : Procedure) (p : Proc) :=
  ∃ n h, Contract v f d src n h ∧ BodyRead v f d src h p

@[simp] theorem problem_iff : problemAt loc run = .ok x ↔ run = .ok x := by
  cases run <;> simp [problemAt,Except.mapError]

theorem typed_iff (v : Vocabulary) (file : Inputs) : read v file (ordinary file.path d src) = .ok p ↔
    Typed v file d src p := by
  simp only [read,Vocabulary.scoped,procedure,rawSignature,ordinary,pure_bind,Bool.false_eq_true,if_false,
    bind_iff,pure,Except.pure,Except.ok.injEq,problem_iff,Resolved.read_iff]
  unfold Typed Contract BodyRead entry ordinary
  simp only [exists_const,exists_eq_left',true_and]
  constructor
  · rintro ⟨h,⟨n,a⟩,b⟩; exact ⟨n,h,a,b⟩
  · rintro ⟨n,h,a,b⟩; exact ⟨h,⟨n,a⟩,b⟩

theorem emits_iff (form : Physical (d : Declaration).header.words) : Emits v f d p ↔
    ∃ src, d.procedure = some src ∧ d.body.isEmpty = false ∧ Typed v f d src p := by
  constructor
  · rintro ⟨root,r,input,⟨rs,ex,mem⟩,run⟩
    obtain ⟨src,stored,body,eq⟩ := (physical_iff _ form).mp input
    cases eq
    rw [expands_ordinary] at ex
    cases ex
    rw [List.mem_singleton.mp mem] at run
    exact ⟨src,stored,body,(typed_iff ..).mp run⟩
  · rintro ⟨src,stored,body,typed⟩
    let raw := ordinary f.path d src
    exact ⟨raw,raw,(physical_iff _ form).mpr ⟨src,stored,body,rfl⟩,⟨[raw],rfl,by simp⟩,(typed_iff ..).mpr typed⟩

theorem Plan.physical (plan : Plan ms files v out) (unit_ : m ∈ ms) (row : d ∈ m.declarations.toList)
    (form : Physical d.header.words) :
    ∃ f src p, parseModule m = .ok f ∧ d.procedure = some src ∧ p ∈ out.program.procs ∧ Typed v f d src p := by
  obtain ⟨f,parsed⟩ := (mapped _ _ plan.sources).1 _ unit_
  obtain ⟨item,hit⟩ := classified parsed row
  obtain ⟨src,decl,_,rfl⟩ := (physical_iff _ form).mp hit
  have loc := (inventory parsed).1
  rw [loc] at hit
  obtain ⟨f',rs,read,accepted,workers⟩ := plan.each unit_ row hit
  cases Except.ok.inj (parsed.symm.trans read)
  rw [expands_ordinary] at accepted
  cases accepted
  obtain ⟨p,member,typed⟩ := workers _ List.mem_cons_self
  rw [←loc] at typed
  exact ⟨f,src,p,parsed,decl,member,(typed_iff ..).mp typed⟩

end ViveProofs.CoreSyntax.Linked
