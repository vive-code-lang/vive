-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Statement.Render
import Vive.Core.Native.Emitter

namespace Vive.Core.Native

def quotePath (path : String) : String :=
  (path.foldl append "\"").push '"'
where
  append (out : String) (c : Char) : String :=
    match c with
    | '\\' | '"' | '?' => (out.push '\\').push c
    | '\r' => out ++ "\\r"
    | '\n' => out ++ "\\n"
    | _ => out.push c

/-- Keep synthetic adapters out of the preceding procedure's line table. -/
def generatedSource := "#line 1 \"<vive-generated>\""

def Emitter.directive (e : Emitter) (location : String) : String := Id.run do
  let some d := e.debugInfo | return ""
  let some (file,line) := sourceLine? location | return generatedSource
  return "#line " ++ toString line ++ " " ++ quotePath (d.sourcePath file)

def Emitter.atPC (e : Emitter) (pc : Nat) (stmt : C.Statement) : C.Statement :=
  if e.debugInfo.isNone then stmt else
    .located (e.directive e.proc.decl.body[pc]!.location) stmt

/-- Prologues and cleanup have the declaration site. Executable blocks
    carry the sites of their original checked instructions. -/
def Emitter.sourceFunction (e : Emitter) (declaration : String)
    (prelude blocks exits : List C.Statement) : String :=
  if e.debugInfo.isNone then C.function declaration (prelude ++ blocks ++ exits)
  else
    let site := e.directive e.proc.decl.location
    let lines := prelude.map (.located site ·) ++ blocks ++ exits.map (.located site ·)
    C.Statement.locateText site declaration ++ " {\n" ++ C.Statement.renderLines lines ++
      "\n" ++ site ++ "\n}\n" ++ generatedSource

def Emitter.sourceHelper (e : Emitter) (code : String) (pc : Option Nat := none) : String :=
  if e.debugInfo.isNone then code else
    let site := pc.elim e.proc.decl.location (fun i => e.proc.decl.body[i]!.location)
    C.Statement.locateText (e.directive site) code ++ "\n" ++ generatedSource

end Vive.Core.Native
