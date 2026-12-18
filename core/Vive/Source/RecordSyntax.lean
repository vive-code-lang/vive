-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.SourceSlots.Names
import Vive.Source.TypeGroups
import Vive.Source.Delimited

/-! The physical syntax shared by nominal declaration admission
    and Surface field projection. -/
namespace Vive.Source

/-- A Surface identifier may contain a hyphen only when the whole component is quoted. -/
def validMember (word : String) :=
  if word.front == '`' then Identifier.valid (memberName word) true
  else Identifier.valid word

/-- Check each Surface component before decoding the delimiters. -/
def validMemberPath (path : String) :=
  if path.contains '`' then (path.splitOn ".").all validMember else Identifier.validPath path

/-- Decode one protected name. Qualified paths and quoted punctuation
    keep their spelling for the reader of the enclosing form. -/
def labelName (word : String) :=
  if word.front != '`' then word else
    let n := memberName word
    if Identifier.valid n true then n else word

/-- A catalog or field carries its decoded label. Restore punctuation
    when the label becomes a whole source operand. -/
def spellLabel (name : String) :=
  if name.contains '-' then "`" ++ name ++ "`" else name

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

/-- Keep the authored worker until the caller has checked the layout names. -/
def dispose (words : List String) (workerName : String → String := id) : Option String × List String :=
  match words with
  | "dispose" :: "c" :: symbol :: rest =>
    if cDisposer symbol then (some symbol,rest) else (none,words)
  | "dispose" :: "via" :: worker :: rest =>
    if SourceSlots.symbol (workerName worker) then (some ("via:" ++ worker),rest) else (none,words)
  | "dispose" :: "clobbers_fp" :: "c" :: symbol :: rest =>
    if cDisposer symbol then (some ("fp:" ++ symbol),rest) else (none,words)
  | "dispose" :: "clobbers_fp" :: "via" :: worker :: rest =>
    if SourceSlots.symbol (workerName worker) then (some ("fp:" ++ ("via:" ++ worker)),rest) else (none,words)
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

/-- Scan the preceding names only when the final field can also be
    a marker or a layout option. -/
def defaultGroup (ty : String) (first : Bool) (words : List String) : List String :=
  match words.getLast? with
  | none => words
  | some name =>
    if bare name true || bare name false && !(words.dropLast.foldl (fun start w => !bare w start) first) then
      words.dropLast ++ [name ++ ":" ++ ty]
    else words

/-- Keep the original markers before the first field and repeat them
    before each subsequent field. Names, flags and output are reversed. -/
def expand (flags names words : List String) : Option (List String) :=
  read flags names words []
where
  read (flags names : List String) : List String → List String → Option (List String)
    | [], rev => if names.isEmpty then some rev.reverse else none
    | x :: xs, rev =>
      if bare x names.isEmpty then read flags (x :: names) xs rev
      else if isMarker x then
        if names.isEmpty then read (x :: flags) [] xs (x :: rev) else none
      else do
        let ty ← (slotField? x false).bind Prod.snd
        let before := names.flatMap fun n => flags ++ [memberName n ++ ":" ++ ty]
        read [] [] xs (x :: before ++ rev)

section

-- Keep the spelling operation abstract while deriving the selection equations.
attribute [local irreducible] memberName

/-- Separate explicit selections from typed storage, keeping the original
    member list available to the source reader. -/
def collectSelections (words : List String) (inside : Option (String × List String)) :=
  read words inside [] []
where
  read : List String → Option (String × List String) → List String → List (String × String) →
      Option (List String × List (String × String))
    | [], none, fields, paths => some (fields.reverse, paths.reverse)
    | child :: "(" :: rest, none, fields, paths => read rest (some (child, [])) fields paths
    | ")" :: ty :: rest, some (child, keys), fields, paths => do
      guard (!keys.isEmpty && ty.startsWith ":")
      let child := memberName child
      read rest none ((child ++ ty) :: fields) (keys.map (memberName ·,child) ++ paths)
    | key :: rest, some (child, keys), fields, paths => do
      guard (Identifier.valid (memberName key) true || (key == "*" && keys.isEmpty && rest.head? == some ")"))
      read rest (some (child, key :: keys)) fields paths
    | word :: rest, none, fields, paths => read rest none (word :: fields) paths
    | [], some _, _, _ => none

theorem openSelection (child : String) (rest : List String) :
    collectSelections (child :: "(" :: rest) none = collectSelections rest (some (child,[])) := by
  rw [collectSelections,collectSelections.read]
  rfl

end

def selections (words : List String) : List String × List (String × String) :=
  if words.contains "(" then (collectSelections words none).getD (words, []) else (words, [])

def selectors (m : RecordMembers) := (selections m.fields).2

def product (m : RecordMembers) : List String × List (String × String) :=
  let selected := selections m.fields
  let fields := selected.1
  -- Do not reinterpret a malformed disposer clause as a group of fields.
  let clause := fields.head? == some "dispose" && fields[1]?.any (["c","via","clobbers_fp"].contains ·)
  let slots := if !clause && fields.any (bare · true) then (expand [] [] fields).getD fields else fields
  (slots,selected.2)

def productFields (m : RecordMembers) := m.product.1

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
