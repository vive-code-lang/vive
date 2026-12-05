-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Preprocessor.Projection

/-!
The function-level optimizer directive covers GCC before version 14. The two recurrence loops each carry the Clang or GCC 14+ directive. Splitting the original text preserves the precise placement of all three conditional directives.
-/

namespace Vive.C.Views.Region.Ordered

open Preprocessor

def oldGcc := "!defined(__clang__) && __GNUC__ < 14"
def clang := "defined(__clang__)"
def newGcc := "__GNUC__ >= 14"
def noVectorFn := "__attribute__((optimize(\"no-tree-loop-vectorize\")))"
def noVectorClang := "#pragma clang loop vectorize(disable) interleave(disable)"
def noVectorGcc := "#pragma GCC novector"

def functionDirective := "#if " ++ oldGcc ++ "\n" ++ noVectorFn ++ "\n#endif"
def loopDirective := "#if " ++ clang ++ "\n" ++ noVectorClang ++ "\n#elif " ++ newGcc ++ "\n" ++ noVectorGcc ++ "\n#endif"

def older : Scalar.Tokens := [.symbol "!",.name "defined",.symbol "(",.name "__clang__",.symbol ")",.symbol "&&",
  .name "__GNUC__",.symbol "<",.number 14]
def recent : Scalar.Tokens := [.name "__GNUC__",.symbol ">=",.number 14]

deriving instance DecidableEq for Projection.Control

structure Encoding : Prop where
  before14 : Preprocessor.tokenize oldGcc = some older
  since14 : Preprocessor.tokenize newGcc = some recent
  startFn : Projection.control ("#if " ++ oldGcc) = some (.expression oldGcc)
  startLoop : Projection.control ("#if " ++ clang) = some (.expression clang)
  otherLoop : Projection.control ("#if " ++ newGcc) = some (.expression newGcc)
  functionText : Projection.grammar.special noVectorFn = false
  clangText : Projection.grammar.special noVectorClang = false
  gccText : Projection.grammar.special noVectorGcc = false

private def confirm (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

def encoding : Option (PLift Encoding) := do
  let ⟨before14⟩ ← confirm (Preprocessor.tokenize oldGcc = some older)
  let ⟨since14⟩ ← confirm (Preprocessor.tokenize newGcc = some recent)
  let ⟨startFn⟩ ← confirm (Projection.control ("#if " ++ oldGcc) = some (.expression oldGcc))
  let ⟨startLoop⟩ ← confirm (Projection.control ("#if " ++ clang) = some (.expression clang))
  let ⟨otherLoop⟩ ← confirm (Projection.control ("#if " ++ newGcc) = some (.expression newGcc))
  let ⟨functionText⟩ ← confirm (Projection.grammar.special noVectorFn = false)
  let ⟨clangText⟩ ← confirm (Projection.grammar.special noVectorClang = false)
  let ⟨gccText⟩ ← confirm (Projection.grammar.special noVectorGcc = false)
  return ⟨before14,since14,startFn,startLoop,otherLoop,functionText,clangText,gccText⟩

structure Marked where
  forms : Encoding
  pre : String
  fn : String
  first : String
  last : String

def Marked.fill (m : Marked) (f loop : String) :=
  m.pre ++ f ++ m.fn ++ loop ++ m.first ++ loop ++ m.last

def Marked.original (m : Marked) := m.fill functionDirective loopDirective
def Marked.mark (m : Marked) := m.fill "ordered_function" "ordered_loop"

def markers (s : String) : Option {m : Marked // m.original = s} := do
  let [a,rest] := s.splitOn functionDirective | none
  let [b,c,d] := rest.splitOn loopDirective | none
  guard ((s.splitOn "ordered_function").length == 1 && (s.splitOn "ordered_loop").length == 1)
  let ⟨form⟩ ← encoding
  let m := Marked.mk form a b c d
  if hit : m.original = s then return ⟨m,hit⟩
  none

end Vive.C.Views.Region.Ordered
