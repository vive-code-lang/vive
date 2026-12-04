-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Threaded.Syntax

/-! Preambles, iteration bounds, return sites, and epilogues
accepted by the recursive destructor reader. -/
namespace Vive.C.Resources.Threaded

def label (id : Nat) (suffix_ : String) := "s" ++ toString id ++ "_" ++ suffix_
def returnTo (n : Nat) := "resume_" ++ toString n

def Mode.field (m : Mode) (key : String) := "((" ++ m.kind.cType ++ " *)frame)->" ++ key
def Mode.count (m : Mode) := m.field (if m = .dense then "len" else "cap")
def Mode.code (m : Mode) := m.field (if m = .dense then "cap" else "len")

def head := "(size_t start, void *frame) { void *up = NULL, *base, *child; size_t index, phase, resume = 0; switch (start) {"

def Mode.enter (m : Mode) (id : Nat) :=
  let data := m.field "data"
  let empty := if m = .sparse then "if (!" ++ m.code ++ ") " ++ m.count ++ " = 0;" else ""
  label id "enter" ++ ": base = " ++ data ++ ";" ++ empty ++ data ++ " = up; " ++ m.code ++ " = resume;"

def Mode.step (m : Mode) (id : Nat) :=
  let i := m.count
  let skip := if m = .sparse then
    "while (" ++ i ++ " && !" ++ m.field "used" ++ "[" ++ i ++ " - 1]) --" ++ i ++ ";"
    else ""
  label id "next" ++ ":" ++ skip ++ "if (!" ++ i ++ ") goto " ++ label id "finish" ++
    "; index = --" ++ i ++ "; phase = 0;"

def Mode.restore (m : Mode) (elem : String) (path : Path) :=
  let addr := if path.isEmpty then "child" else "((unsigned char *)child - offsetof(" ++ elem ++ ", " ++ path.render ++ "))"
  "index = " ++ m.count ++ "; base = ((" ++ elem ++ " *)" ++ addr ++ ") - index;"

def Mode.leave (m : Mode) (id : Nat) :=
  let data := m.field "data"
  let alias := m.kind.cType
  "goto " ++ label id "next" ++ "; " ++ label id "finish" ++ ": child = frame; up = " ++ data ++
    "; resume = " ++ m.code ++ "; " ++ data ++ " = base; " ++ alias ++ "_free((" ++ alias ++
    " *)frame); if (!up) return; frame = up; switch (resume) {"

end Vive.C.Resources.Threaded
