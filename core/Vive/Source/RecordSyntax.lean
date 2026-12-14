-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.SourceSlots.Names
import Vive.Source.TypeGroups

/-! The physical syntax shared by nominal declaration admission
    and Surface field projection. -/
namespace Vive.Source

/-- Decode one protected name. Qualified paths and quoted punctuation
    keep their spelling for the reader of the enclosing form. -/
def labelName (word : String) :=
  if word.front != '`' then word else
    let n := memberName word
    if Identifier.valid n true then n else word

/-- A substituted selection may contain several protected components. -/
@[inline] def labelPath (name : String) :=
  if name.contains '`' then ".".intercalate ((name.splitOn ".").map labelName) else name

/-- Separate source publication from the physical product's permissions.
    `opaque Name` alone declares a host-owned type. -/
def nominalHeader (words : List String) : Bool × List String :=
  let published := words.head? == some "pub"
  let head := if published then words.drop 1 else words
  let fields := match head with
    | "opaque" :: "record" :: _ :: _ | "opaque" :: "variant" :: _ :: _
    | "opaque" :: "mobile" :: "record" :: _ :: _ | "opaque" :: "mobile" :: "variant" :: _ :: _ => "private" :: head.drop 1
    | _ => head
  (published,fields)

/-- Record modifiers shared by declaration admission and field projection. -/
def recordModifiers (source : List String) : Bool × Bool × List String :=
  let (isPrivate, words) := match source with
    | "sealed" :: rest | "private" :: rest => (true, rest)
    | rest => (false, rest)
  match words with
  | "mobile" :: rest => (isPrivate, true, rest)
  | rest => (isPrivate, false, rest)

/-- Split the optional borrow origin and derivations from the record's
    field declarations. Both the checked frontend and Surface place lookup
    consume this spelling. -/
structure RecordMembers where
  anchor : Option String := none
  viaField : Option String := none
  paired : Option (String × String) := none
  fields : List String
  derives : List String := []
  reprC : Bool := false
  alignment : Option String := none
  allocator : Option (String × String) := none
  disposer : Option String := none
  peer : Option String := none
  deriving Inhabited

def peerFilename (s : String) : Bool := s.endsWith ".vive" && Identifier.valid (s.dropRight 5) true

def peerPath (origin filename : String) :=
  match (System.FilePath.mk origin).parent with
  | some dir => (dir / filename).toString
  | none => filename

namespace RecordMembers

def peerFile (words : List String) : Option String × List String :=
  match words with
  | "open" :: "in" :: file :: fields =>
    if peerFilename file then
      (some file, fields)
    else (none, words)
  | _ => (none, words)

def representation : List String → Bool × List String
  | "repr" :: "C" :: rest => (true, rest)
  | rest => (false, rest)

def align : List String → Option String × List String
  | "align" :: n :: rest => (some n, rest)
  | rest => (none, rest)

def allocate : List String → Option (String × String) × List String
  | "allocator" :: "c" :: create :: release :: rest => (some (create, release), rest)
  | rest => (none, rest)

/-- Keep physical provider names distinct from encoded storage policies. -/
def cDisposer (s : String) := !(s.startsWith "via:" || s.startsWith "fp:")

def dispose (words : List String) (workerName : String → String := id) : Option String × List String :=
  match words with
  | "dispose" :: "c" :: symbol :: rest =>
    if cDisposer symbol then (some symbol,rest) else (none,words)
  | "dispose" :: "via" :: worker :: rest =>
    let worker := workerName worker
    if SourceSlots.symbol worker then (some ("via:" ++ worker),rest) else (none,words)
  | "dispose" :: "clobbers_fp" :: "c" :: symbol :: rest =>
    if cDisposer symbol then (some ("fp:" ++ symbol),rest) else (none,words)
  | "dispose" :: "clobbers_fp" :: "via" :: worker :: rest =>
    let worker := workerName worker
    if SourceSlots.symbol worker then (some ("fp:" ++ ("via:" ++ worker)),rest) else (none,words)
  | _ => (none,words)

def origins : List String → Option String × Option String × Option (String × String) × List String
  | "anchored" :: root :: "via" :: field :: rest => (some root, some field, none, rest)
  | "anchored" :: root :: rest => (some root, none, none, rest)
  | "paired" :: lhs :: rhs :: rest => (none, none, some (lhs,rhs), rest)
  | rest => (none, none, none, rest)

/-- The first bare name must be distinct from header syntax and markers.
    After it, only the permissions delimiter interrupts a group. -/
def bare (x : String) (first : Bool) : Bool :=
  Identifier.valid (memberName x) true && (x != "derive" &&
    (!first || !["read","order","repr","align","allocator","anchored","paired","vtable"].contains x))

def isMarker (x : String) := x == "read" || x == "order"

/-- Complete an untyped final group in a product row. Markers can be
    names once a bare field starts a group. -/
def defaultGroup (ty : String) (first : Bool) : List String → List String
  | [] => []
  | [name] => [if bare name first then name ++ ":" ++ ty else name]
  | name :: rest => name :: defaultGroup ty (!bare name first) rest

/-- Keep the original markers before the first field and repeat them
    before each subsequent field. Neither markers nor names cross a type. -/
def expand (flags names : List String) : List String → Option (List String)
  | [] => if names.isEmpty then some [] else none
  | x :: xs =>
    if bare x names.isEmpty then expand flags (x :: names) xs
    else if isMarker x then
      if names.isEmpty then (expand (x :: flags) [] xs).map (x :: ·) else none
    else do
      let ty ← (x.splitOn ":")[1]?
      let rest ← expand [] [] xs
      let before := names.reverse.flatMap fun n => (memberName n ++ ":" ++ ty) :: flags.reverse
      return before ++ x :: rest

section

-- Keep the spelling operation abstract while deriving the selection equations.
attribute [local irreducible] memberName

/-- Separate explicit selections from typed storage, keeping the original
    member list available to the source reader. -/
def collectSelections : List String → Option (String × List String) →
    Option (List String × List (String × String))
  | [], none => some ([], [])
  | child :: "(" :: rest, none => collectSelections rest (some (child, []))
  | ")" :: ty :: rest, some (child, keys) => do
    guard (!keys.isEmpty && ty.startsWith ":")
    let (fields, paths) ← collectSelections rest none
    let child := memberName child
    return ((child ++ ty) :: fields, keys.reverse.map (memberName ·,child) ++ paths)
  | key :: rest, some (child, keys) => do
    guard (Identifier.valid (memberName key) true || (key == "*" && keys.isEmpty && rest.head? == some ")"))
    collectSelections rest (some (child, key :: keys))
  | word :: rest, none => do
    let (fields, paths) ← collectSelections rest none
    return (word :: fields, paths)
  | [], some _ => none

theorem openSelection (child : String) (rest : List String) :
    collectSelections (child :: "(" :: rest) none = collectSelections rest (some (child,[])) := by
  rw [collectSelections]

end

def selections (words : List String) : List String × List (String × String) :=
  if words.contains "(" then (collectSelections words none).getD (words, []) else (words, [])

def selectors (m : RecordMembers) := (selections m.fields).2

def productFields (m : RecordMembers) : List String :=
  let fields := (selections m.fields).1
  -- Do not reinterpret a malformed disposer clause as a group of fields.
  let clause := fields.head? == some "dispose" && fields[1]?.any (["c","via","clobbers_fp"].contains ·)
  if !clause && fields.any (bare · true) then (expand [] [] fields).getD fields else fields

end RecordMembers

/-- Read the layout prefix before binding a disposal worker. -/
@[inline] def layoutOptions (source : List String) : RecordMembers × List String :=
  let (peer, source) := RecordMembers.peerFile source
  let (reprC, source) := RecordMembers.representation source
  let (alignment, source) := RecordMembers.align source
  let (allocator, source) := RecordMembers.allocate source
  ({peer, reprC, alignment, allocator, fields := []}, source)

@[inline] def recordOptions (source : List String) (workerName : String → String := id) : RecordMembers × List String :=
  let (layout, source) := layoutOptions source
  let (disposer, source) := RecordMembers.dispose source workerName
  ({layout with disposer}, source)

def recordMembers (source : List String) (workerName : String → String := id) : RecordMembers :=
  let (options, source) := recordOptions source workerName
  let (anchor, viaField, paired, body) := RecordMembers.origins source
  let (fields, derives) := body.span (· != "derive")
  {options with anchor, viaField, paired, fields, derives}

end Vive.Source
