-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.HeaderKinds
import Vive.Source.LineLexer
import Vive.Source.Rows.Indented

/-! A code family can end on its header, at a dedent, or at an explicit
    marker. Discovery and member collection share these boundaries. -/
namespace Vive.Source

def catalogHead (row : Substring) := (RowHead.after? row "pub").getD row

def catalogWords (row : Substring) := (lineTokens row).drop (RowHead.begins row ["pub"]).toNat

def codesHead (row : Substring) := RowHead.begins row ["codes"] || RowHead.begins row ["pub","codes"]

def staticTable (row : Substring) := RowHead.begins (catalogHead row) ["static","table"]

def staticCodes (row : Substring) := RowHead.begins (catalogHead row) ["static","codes"]

/-- A generated token table selects and substitutes rows before the
    ordinary literal-table reader captures its published cells. -/
def generatedTable (row : Substring) :=
  staticTable row && (lineTokens row).getLast? == some "="

def projectedCollection (row : Substring) := staticCodes row || generatedTable row

/-- An unindented closing marker. Most rows are data or instructions
    and need no tokenization to rule out the marker. -/
@[inline] def codeEnd (row : Substring) := row.front == 'e' && lineTokens row == ["end"]

/-- Split options from an inline vocabulary or an indented schema.
    A lookup's own name and key column may themselves be named `columns`. -/
private def optionCount (words : List String) : Nat :=
  let c := match words.drop 2 with
    | "c" :: symbol :: _ => if symbol.startsWith "VIVE_CODES_" then 4 else 3
    | _ => 2
  match words.drop c with
    | "lookup" :: _ :: "by" :: _ :: _ => c+4
    | "lookup" :: _ :: _ => c+2
    | _ => c

def codeParts (words : List String) : List String × List String :=
  let n := optionCount words
  let tail := words.drop n
  if tail.head? == some "columns" then (words.take n,tail)
  else words.span (· != "=")

inductive Catalog where
  | block
  | row (options : List String) (first : String) (rest : List String)
  | layout (options schema : List String)

def catalog (words : List String) : Catalog :=
  match codeParts words with
  | (opts, ["="]) => .layout opts []
  | (opts, "=" :: first :: rest) => .row opts first rest
  | (opts, fields@("columns" :: _ :: _)) => .layout opts fields
  | _ => .block

def Catalog.isInline : Catalog → Bool
  | .row .. => true
  | _ => false

def Catalog.schema? : Catalog → Option (List String)
  | .layout _ fields => some fields
  | _ => none

/-- Static projections with no indented schema consume rows through
    an explicit marker. Ordinary code families can also fit on one row. -/
@[inline] def catalogAt? (row : Substring) : Option Catalog :=
  if staticCodes row then
    let form := catalog (catalogWords row).tail!
    some (if form.schema?.isSome then form else .block)
  else if codesHead row then some (catalog (catalogWords row))
  else none

def codeGroup (row : Substring) := catalogAt? row matches some .block

@[inline] def codeBoundary (layout : Bool) (row : Substring) :=
  if layout then Rows.topLevel row else codeEnd row

/-- At the left margin, a member of a code family may look like an import. -/
@[inline] def codeRegion (inside : Bool) (row : Substring) : Bool :=
  if inside then !codeEnd row else codeGroup row

inductive Catalog.Position where
  | outside
  | member
  | terminator

/-- An explicit end belongs to the block. A dedent starts the next declaration. -/
@[inline] def Catalog.position (form : Option Catalog) (row : Substring) : Position :=
  match form with
  | some .block => if codeBoundary false row then .terminator else .member
  | some (.layout ..) => if codeBoundary true row then .outside else .member
  | _ => .outside

/-- Keep ordinary catalog members literal during template processing.
    The data of a static projection is handled by its own selector. -/
@[specialize] def Catalog.literalRows (lines : Array α) (text : α → String)
    (hidden : Std.HashSet Nat) : List Nat := Id.run do
  let mut body : Option Catalog := none
  let mut members := []
  for h : i in [:lines.size] do
    if hidden.contains (i+1) then continue
    let row := (text lines[i]).toSubstring
    match Catalog.position body row with
    | .member => members := (i+1) :: members
    | .terminator => body := none
    | .outside =>
      body := if codesHead row then some (catalog (catalogWords row)) else none
  return members

end Vive.Source
