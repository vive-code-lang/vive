-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Threaded.Syntax
import Vive.C.Resources.Traversal

/-! Preambles, iteration bounds, return sites, and epilogues
accepted by the recursive destructor reader. -/
namespace Vive.C.Resources.Threaded

def label (id : Nat) (suffix_ : String) := "s" ++ toString id ++ "_" ++ suffix_
def returnTo (n : Nat) := "resume_" ++ toString n

def Mode.field (m : Mode) (key : String) := "((" ++ m.cType ++ " *)frame)->" ++ key
def Mode.count (m : Mode) := if m.isCell then "0" else m.field (if m = .dense then "len" else "cap")
def Mode.code (m : Mode) := m.field (if m = .dense then "cap" else "len")

def head := "(size_t start, void *frame) { void *up = NULL, *base, *child; size_t index, phase, resume = 0; switch (start) {"

private def few (n : Nat) := toString n ++ " <= _Alignof(void *)"
private def extra (n : Nat) := "[" ++ toString n ++ " > _Alignof(void *)]"
private def mask := "(_Alignof(void *) - (uintptr_t)1)"

private def pack (m : Mode) (n : Nat) :=
  let data := m.field "data"
  let bits := m.field "link"
  if n ≤ 1 then data ++ " = up;"
  else bits ++ "[0] = (uintptr_t)up | (" ++ few n ++ " ? resume : 0); if (!(" ++ few n ++ ")) " ++
    bits ++ extra n ++ " = resume;"

private def unpack (m : Mode) (n : Nat) :=
  let data := m.field "data"
  let bits := m.field "link"
  if n ≤ 1 then "up = " ++ data ++ "; resume = 0;"
  else "up = (void *)(" ++ bits ++ "[0] & ~" ++ mask ++ "); resume = " ++ few n ++
    " ? (" ++ bits ++ "[0] & " ++ mask ++ ") : " ++ bits ++ extra n ++ ";"

def Mode.enter (m : Mode) (id : Nat) :=
  let data := m.field "data"
  let beginning := label id "enter" ++ ": base = " ++ data ++ ";"
  if let .cell _ routes := m then beginning ++ pack m routes else
    let empty := if m = Mode.sparse then "if (!" ++ m.code ++ ") " ++ m.count ++ " = 0;" else ""
    beginning ++ empty ++ data ++ " = up; " ++ m.code ++ " = resume;"

def Mode.step (m : Mode) (id : Nat) :=
  if m.isCell then "index = 0;" else
  let i := m.count
  let skip := if m = Mode.sparse then
    "while (" ++ i ++ " && !" ++ m.field "used" ++ "[" ++ i ++ " - 1]) --" ++ i ++ ";"
    else ""
  label id "next" ++ ":" ++ skip ++ "if (!" ++ i ++ ") goto " ++ label id "finish" ++
    "; index = --" ++ i ++ "; phase = 0;"

def Mode.restore (m : Mode) (elem : String) (path : Path) :=
  let addr := if path.isEmpty then "child" else "((unsigned char *)child - offsetof(" ++ elem ++ ", " ++ path.render ++ "))"
  "index = " ++ m.count ++ "; base = ((" ++ elem ++ " *)" ++ addr ++ ") - index;"

private def dispatch := "if (!up) return; frame = up; switch (resume) {"

def Mode.leave (m : Mode) (id : Nat) :=
  if let .cell _ n := m then "child = frame;" ++ unpack m n ++ cellFree "base" ++ dispatch else
  let data := m.field "data"
  let alias := m.cType
  "goto " ++ label id "next" ++ "; " ++ label id "finish" ++ ": child = frame; up = " ++ data ++
    "; resume = " ++ m.code ++ "; " ++ data ++ " = base; " ++ alias ++ "_free((" ++ alias ++
    " *)frame);" ++ dispatch

end Vive.C.Resources.Threaded
