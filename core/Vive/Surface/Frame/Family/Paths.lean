-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Cells

/-! A place remains a single cell through nested substitutions. Restore
    its selector delimiters before reading a static or runtime expression. -/
namespace Vive.Surface.Frame

/-- A bare member of a fragment can also be the name of a static
    binder. Its inaccessible identity alone may bind the member. -/
def privateMember (t : Token) := t.role matches .member _

namespace Selector

/-- Keep identifier characters, the private prefix and a marked index
    together. Field, index and code qualifiers form separate tokens. -/
def inName (c : Char) :=
  c.isAlphanum || c == '_' || c == '-' || c == '#' || c == '`' || c == '@'

def joined (x y : Char) := inName x && inName y

def words (s : String) := (s.toList.splitBy joined).map String.mk

end Selector

/-- Each part carries the position of the substituted name. Give the
    last part its width to preserve adjacency to the next token. -/
def selectorParts (t : Token) : List Token :=
  if Family.pathCell t.text then
    let words := Selector.words t.text
    let count := words.length
    words.mapIdx fun i text => {t with text, width := if i+1 == count then t.width else 0}
  else if privateMember t then [{t with role := .ordinary}]
  else [t]

private def selected (ts : Array Token) :=
  ts.any fun t => privateMember t || Family.pathCell t.text

/-- An initializer or a condition contains no trailing source marker. -/
def selectOperands (ts : Array Token) :=
  if selected ts then (ts.toList.flatMap selectorParts).toArray else ts

/-- A complete body retains its marker and the original end position. -/
def selectPaths (ts : Array Token) : Array Token :=
  if selected ts then
    match ts.back? with
    | none => ts
    | some marker => (ts.pop.toList.flatMap selectorParts).toArray.push marker
  else ts

end Vive.Surface.Frame
