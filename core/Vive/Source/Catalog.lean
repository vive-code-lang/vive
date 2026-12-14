-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.HeaderKinds
import Vive.Source.TypeGroups
import Vive.Source.LineLexer
import Vive.Source.Rows.Indented

/-! A code family ends on its header or at a dedent.
    Discovery and member collection share these boundaries. -/
namespace Vive.Source

def catalogTokens (row : Substring) := (lineTokens row).drop (RowHead.begins row ["pub"]).toNat

/-- Projected headers keep their token spellings until they are emitted
    as declarations. A code family binds the name inside backticks. -/
def bindCatalogName : List String → List String
  | "codes" :: name :: tail => "codes" :: memberName name :: tail
  | words => words

def catalogWords (row : Substring) := bindCatalogName (catalogTokens row)

def codesHead (row : Substring) := RowHead.begins row ["codes"] || RowHead.begins row ["pub","codes"]

def Headers.numericTableHead (row : Substring) : Bool :=
  (RowHead.after? (RowHead.bare row) "table").isSome

private def staticHead? (row : Substring) := RowHead.after? (RowHead.bare row) "static"

def staticTable (row : Substring) := (staticHead? row).any fun head => (RowHead.after? head "table").isSome

/-- A trailing assignment on a static table selects generated rows. -/
def tableProjection (row : Substring) := (lineTokens row).getLast? == some "="

def projectedCollection (row : Substring) := (staticHead? row).any fun head =>
  (RowHead.after? head "codes").isSome || (RowHead.after? head "table").isSome && tableProjection row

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
  | row (options : List String) (first : String) (rest : List String)
  | layout (options schema : List String)

def catalog (words : List String) : Catalog :=
  match codeParts words with
  | (opts, "=" :: first :: rest) => .row opts first rest
  | (opts, fields@("columns" :: _ :: _)) =>
    if fields.any (·.contains ':') then .layout opts fields else .layout words []
  | _ => .layout words []

def Catalog.isInline : Catalog → Bool
  | .row .. => true
  | _ => false

def Catalog.schema? : Catalog → Option (List String)
  | .layout _ fields@(_ :: _) => some fields
  | _ => none

end Vive.Source
