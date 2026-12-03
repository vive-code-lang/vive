-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Address
import ViveProofs.Diagnostics.Admission

/-! VC-018. Transport a primary error from expansion to the original
   source, through module selection and the compiler's concurrent
   admission. The message includes the entire parser category and
   reason, which may itself contain a path or a separator. -/
namespace ViveProofs.Diagnostics.Expansion
open Vive.Source
open Vive.Surface.Frame (Expansion ExpandedRow)

/-- The generated module and its source map enumerate the same rows. -/
theorem rows (input : Array ExpandedRow) :
    (Expansion.pack input).source = String.intercalate "\n" (input.toList.map ExpandedRow.text) ∧
      (Expansion.pack input).sites.size = input.size := by simp [Expansion.pack]

theorem site (input : Array ExpandedRow) (i : Nat) :
    (Expansion.pack input).site? (i+1) = input[i]?.map (·.origin) := by
  simp [Expansion.pack,Expansion.site?]

theorem declaration_header (e : Expansion) (decl : Declaration) :
    (locateDeclaration e decl).header = e.locate decl.header := rfl

theorem declaration_line (e : Expansion) (decl : Declaration) (i : Nat) :
    (locateDeclaration e decl).body[i]? = decl.body[i]?.map e.locate := by
  simp [locateDeclaration]

/-- Expansion also runs before type and signature checking. If the
    header parser rejects a generated token, the reported location
    comes from that token's source-map entry. -/
theorem header (expanded : expandFrame file raw families = .ok (some e))
    (bad : frameHeaders e.source file exports types = Vive.Surface.failAt (file.getD "<source>") at_ code why)
    (site : e.site? at_.line = some orig) :
    prepareFrame raw file families exports types =
      Vive.Surface.failAt ((orig.file <|> file).getD "<source>")
        {at_ with line := orig.number, column := orig.column at_.column} code why := by
  simp only [prepareFrame,expanded,bad,Address.surface e file at_ site,bind,Except.bind]
  rfl

/-- After successful body expansion, lowering remaps every declaration,
    header and instruction in its original order. -/
theorem parsed (exp : prepared.expansion = some e)
    (read_ : coreBodies e.source file imports prepared false = .ok (m,retained)) :
    parseCore raw file imports (some prepared) =
      .ok {m with declarations := m.declarations.map (locateDeclaration e)} := by
  simp [parseCore,exp,read_,Except.mapError,bind,Except.bind,pure,Except.pure]

/-- The body reader's rejection returns through the actual parser. -/
theorem rejected (exp : prepared.expansion = some e)
    (bad : coreBodies e.source file imports prepared false = .error msg) :
    parseCore raw file imports (some prepared) = .error (e.locateError file msg) := by
  simp [parseCore,exp,bad,Except.mapError,bind,Except.bind,pure,Except.pure]

theorem captured (ordinary : files.frames[path]? = none) (physical : files.surfaceModules[path]? = none)
    (env : files.frameImports[path]? = some imports) (saved : files.preparedFrames[path]? = some prepared)
    (expanded : prepared.expansion = some e)
    (bad : coreBodies e.source (some path) imports prepared false = .error msg) :
    moduleCheck files (path,raw) = .error (e.locateError (some path) msg) := by
  simp [moduleCheck,Files.moduleAt,ordinary,physical,env,saved,rejected expanded bad,bind,Except.bind]

private theorem precedes (before : List α) (prior : before.mapM f = .ok results) (bad : f x = .error msg) :
    FirstError f (before ++ x :: after) before.length msg := by
  induction before generalizing results with
  | nil => exact .here bad
  | cons a xs ih =>
    rw [List.mapM_cons] at prior
    obtain ⟨_,one,rest⟩ := Vive.Core.Result.bind_ok prior
    obtain ⟨_,ok,_⟩ := Vive.Core.Result.bind_ok rest
    exact .next one (ih ok)

/-- The primary error emitted for a generated token reaches the public
    compiler from the first failing file with its category and cause.
    Its file, row and column refer to the same source map used to emit
    successful instructions. -/
theorem fromFiles (snapshot : files.texts = before ++ (path,raw) :: after)
    (prior : before.mapM (moduleCheck files) = .ok results)
    (ordinary : files.frames[path]? = none) (physical : files.surfaceModules[path]? = none)
    (env : files.frameImports[path]? = some imports) (saved : files.preparedFrames[path]? = some prepared)
    (expanded : prepared.expansion = some e) (site : e.site? at_.line = some orig)
    (bad : coreBodies e.source (some path) imports prepared false = Vive.Surface.failAt path at_ code why) :
    Vive.Compiler.fromFiles files configure =
      Vive.Surface.failAt (orig.file.getD path)
        {at_ with line := orig.number, column := orig.column at_.column} code why := by
  have err := captured (raw := raw) ordinary physical env saved expanded bad
  have issue := (Address.surface (α := Module) e (some path) at_ site code why)
  have path_eq : (orig.file <|> some path).getD "<source>" = orig.file.getD path := by cases orig.file <;> rfl
  rw [path_eq] at issue
  unfold Vive.Surface.failAt
  apply (fromFiles_error_iff files configure).mpr
  refine ⟨.module before.length,Rejected.module ?_⟩
  rw [snapshot]
  exact precedes before prior (err.trans issue)

end ViveProofs.Diagnostics.Expansion
