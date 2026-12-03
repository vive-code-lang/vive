-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Linked.Classification

/-! Carry an explicit fault in a linked program back to its
    module, typed declaration and original body row. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Source (Module Declaration Procedure statement)
open Vive.Core (Proc Line)
open Vive.Frontend (Vocabulary Inputs parseModule parseLinked locatedLine)

structure FaultOrigin (modules : List Module) (scope : Vocabulary) (p : Proc) (pc : Nat) (row : Line) where
  unit : Module
  member : unit ∈ modules
  file : Inputs
  parsed : parseModule unit = .ok file
  declaration : Declaration
  authored : declaration ∈ unit.declarations.toList
  form : Physical declaration.header.words
  source : Procedure
  header : declaration.procedure = some source
  typed : Typed scope file declaration source p
  index : Nat
  line : Vive.Source.Line
  site : AtPC scope file declaration p index pc row
  selected : declaration.body[index]? = some line
  location : row.location = (locatedLine file.path line).location
  explicit_ : (statement line.words).2 = ["fault"]

theorem Plan.fault (plan : Plan ms files v out) (published : p ∈ out.program.procs)
    (hit : p.body[pc]? = some row) (op : row.words = ["fault"]) : Nonempty (FaultOrigin ms v p pc row) := by
  obtain ⟨m,member,f,parse,d,at_,emit⟩ := plan.members.mp published
  have form := emit.physical (.of_hit hit op)
  obtain ⟨src,metadata,_,typed⟩ := (emits_iff form).mp emit
  obtain ⟨i,ln,site,selected,address,cmd⟩ := typed.fault hit op
  exact ⟨⟨m,member,f,parse,d,at_,form,src,metadata,typed,i,ln,site,selected,address,cmd⟩⟩

theorem parseLinked_fault (read : parseLinked ms = .ok out) (published : p ∈ out.program.procs)
    (hit : p.body[pc]? = some row) (op : row.words = ["fault"]) :
    ∃ files v, Plan ms files v out ∧ Nonempty (FaultOrigin ms v p pc row) := by
  obtain ⟨fs,v,plan⟩ := parseLinked_iff.mp read
  exact ⟨fs,v,plan,plan.fault published hit op⟩

end ViveProofs.CoreSyntax.Linked
