-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations.Items
import ViveProofs.Parser.Frames.Procedure
import ViveProofs.Parser.Frames.ValueType
import ViveProofs.Parser.Declarations.Module

/-! A value declaration backed by a physical procedure. The lexical
    body elaborator supplies the lowered instructions. Its chosen
    header, argument modes and result shape remain fixed by the
    physical declaration read from the original cursor. -/
namespace ViveProofs.Parser.Frames
open Vive.Surface (Cursor Token Site Decl DeclValue FunctionType ParamDecl valueSignature?)
open Vive.Surface.Frame (Declaration State elaborate)
open Vive.Surface.Parser (framedFunction)
open Declarations (except_bind_ok)
open Grammar.Lexical (name_iff)

def source (decl : Declaration) : Vive.Source.Declaration := {header := decl.header, procedure := some decl.procedure}

def project (line : Vive.Source.Line) (proc : Vive.Source.Procedure) (sig : FunctionType)
    (body : Array Vive.Source.Line) : Token × DeclValue :=
  let site := Site.atPosition line.number line.column
  let params := (sig.params.zip sig.modes).map fun ((n,ty),mode) =>
    {name := site.token n, mode, type := some (.named (site.token ty.spelling)) : ParamDecl}
  (site.token proc.name,.function {params,result := some (.named (site.token sig.result.spelling)),body := .framed proc body})

private theorem first (x : Vive.Source.Declaration) (xs : Array Vive.Source.Declaration) : (#[x] ++ xs)[0]! = x := by
  rw [getElem!_pos (#[x] ++ xs) 0 (by simp; omega)]
  simp

theorem lower_iff (decl : Declaration) : decl.lower path file = .ok d ↔
    ∃ state, elaborate path file (source decl) {tokens := decl.body, logical := default} = .ok state ∧ state.procedureBody (source decl) = d := by
  simp [Declaration.lower,Vive.Surface.Frame.lower,source,except_bind_ok,pure,Except.pure,first]

theorem preserve (d : Vive.Source.Declaration) (state : State) :
    (state.procedureBody d).header = d.header ∧ (state.procedureBody d).procedure = d.procedure := by
  by_cases l : state.locals.isEmpty <;> by_cases m : state.matchGuards.isEmpty <;>
    simp [State.procedureBody,Id.run,l,m]

private theorem guarded (p : Prop) [Decidable p] : (∃ x, guard p = some (x : Unit)) ↔ p := by
  by_cases h : p <;> simp [guard,h]

theorem value_iff :
    (∃ d, valueSignature? unit = some d ∧ (d.name,d.value) = v) ↔
    ∃ proc sig, unit.procedure = some proc ∧ Grammar.Lexical.Name proc.name ∧ ValueType proc.frame sig ∧
      project unit.header proc sig unit.body = v := by
  simp [valueSignature?,Option.bind_eq_some,guarded,name_iff,valueFunction_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨_,⟨p,link,name,sig,shape,rfl⟩,eq⟩
    exact ⟨p,link,name,sig,shape,eq⟩
  · rintro ⟨p,link,name,sig,shape,eq⟩
    exact ⟨_,⟨p,link,name,sig,shape,rfl⟩,eq⟩

inductive Framed (path : String) (s : Cursor) : Token × DeclValue → Cursor → Prop
  | parsed (proc : Procedure (some path) s decl t)
      (lower : elaborate path (some path) (source decl) {tokens := decl.body, logical := default} = .ok state)
      (name : Grammar.Lexical.Name decl.procedure.name) (shape : ValueType decl.procedure.frame sig) :
      Framed path s (project decl.header decl.procedure sig (state.procedureBody (source decl)).body) t

private theorem projected (decl : Declaration) (state : State) :
    (∃ d, valueSignature? (state.procedureBody (source decl)) = some d ∧ (d.name,d.value) = v) ↔
    ∃ sig, Grammar.Lexical.Name decl.procedure.name ∧ ValueType decl.procedure.frame sig ∧
      project decl.header decl.procedure sig (state.procedureBody (source decl)).body = v := by
  rw [value_iff,(preserve _ _).1,(preserve _ _).2]
  simp [source]

private theorem framed_raw (live : Live s) : Reads (framedFunction path) s v t ↔
    ∃ decl state, Procedure (some path) s decl t ∧
      elaborate path (some path) (source decl) {tokens := decl.body, logical := default} = .ok state ∧
      ∃ d, valueSignature? (state.procedureBody (source decl)) = some d ∧ (d.name,d.value) = v := by
  simp only [framedFunction,reads_bind,reads_peek,procedure_iff live,lift_iff,lower_iff,and_assoc,exists_and_left,exists_eq_left']
  constructor
  · rintro ⟨f,u,p,raw,⟨state,lower,rfl⟩,result⟩
    split at result
    · rename_i d projected
      obtain ⟨eq,rfl⟩ := (reads_pure _).mp result
      exact ⟨f,p,state,lower,d,projected,eq⟩
    · simp at result
  · rintro ⟨decl,p,state,lower,d,sig,rfl⟩
    refine ⟨decl,t,p,_,⟨state,lower,rfl⟩,?_⟩
    rw [sig]
    rfl

theorem framed_iff (live : Live s) : Reads (framedFunction path) s v t ↔ Framed path s v t := by
  rw [framed_raw live]
  simp only [projected]
  constructor
  · rintro ⟨decl,state,proc,lower,sig,name,shape,rfl⟩
    exact .parsed proc lower name shape
  · rintro ⟨proc,lower,name,shape⟩
    exact ⟨_,_,proc,lower,_,name,shape,rfl⟩

theorem Framed.span (h : Framed path s v t) : Span s t := by cases h with | parsed proc => exact proc.span

end ViveProofs.Parser.Frames
