-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Composed.Reader

/-! A selected definition keeps its own physical row numbers, while
    every synthesized arithmetic marker belongs to the invocation. -/
namespace ViveProofs.Parser.Family.Composed
open Vive.Source (ArithmeticMode)
open Vive.Surface.Frame (Codes DeclarationFamily FamilyBody ExpandedRow)
open Vive.Surface.Frame.FamilyOutput (Buffer namedSelection)
open Vive.Surface.Frame.DeclarationFamily (Use)
open Vive.Surface.Frame.Substitution renaming Bindings → ScopeMap

def Copy (path : String) (body : FamilyBody) (env : ScopeMap) (i : Nat) (row : ExpandedRow) :=
  Assembly.Outcome path {number:=line body i, caller:=env} body.rows[i]! body.indent (Vive.Surface.Frame.Assembly.bindings body.literal body.indent i env) "" (.ok row)

theorem copy_iff {body : FamilyBody} : body.expandRow path i env = .ok r ↔ Copy path body env i r := Assembly.expandLine_iff

theorem Copy.origin (h : Copy path body env i r) : r.origin.file = none ∧ r.origin.number = line body i :=
  Assembly.origin (copy_iff.mpr h)

def recorded (path : String) (r : ExpandedRow) :=
  {r with origin := {r.origin with file := some path}}

def definition (f : DeclarationFamily) : FamilyBody :=
  ⟨f.firstLine-1,f.firstLine-1+f.body.size,f.indent,f.body,f.literal⟩

def provider (codes : Codes) (path : String) (n : Nat) : Rules where
  writer := {
    codes, path, mask := fun _ => false, check := Vive.Surface.Frame.Collection.validate path, site := some n
    put := fun _ body env i s => do
      let row ← body.expandRow path i env
      return s.add (recorded path row)}
  accepts := Collection.Clean
  piece body env i _ rows := ∃ r, Copy path body env i r ∧ rows = [recorded path r]
  check := Collection.validate_iff
  emit := by
    intro b env i s t
    constructor
    · intro h
      obtain ⟨row,src,done⟩ := Vive.Core.Result.bind_ok h
      cases done
      exact ⟨_,⟨row,copy_iff.mp src,rfl⟩,Output.flow_iff.mp rfl⟩
    · rintro ⟨_,⟨row,src,rfl⟩,flow⟩
      simp only [copy_iff.mpr src,bind,Except.bind]
      exact congrArg Except.ok (Output.flow_iff.mpr flow)

def Expanded (codes : Codes) (u : Use) (n : Nat) (prior : ArithmeticMode) (rows : List ExpandedRow) :=
  ∃ body final,
    Trace (provider codes u.family.file n) (.rows (definition u.family) u.bindings 0 none) u.family.arithmetic body ∧
    Output.current u.family.arithmetic body final ∧ rows = Output.enclosed n prior u.family.arithmetic final (u.after?.getD prior) body

theorem expanded_iff : namedSelection codes u n s = .ok t ↔
    ∃ rows, Expanded codes u n s.arithmetic rows ∧ Output.Flow s rows t := by
  apply Output.enclosed_iff (run := perform (provider codes u.family.file n)
    (.rows (definition u.family) u.bindings 0 none) (s.selectMode n u.family.arithmetic))
  intro mid
  rw [perform_iff,Output.switch_mode]

end ViveProofs.Parser.Family.Composed
