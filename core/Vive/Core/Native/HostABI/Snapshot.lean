-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Object
import Vive.Core.Native.HostABI.Adapters

/-! A snapshot transports a closed value between native calls. Its carrier
    is vacant until a successful publication. Only shared inputs see it. -/
namespace Vive.Core.Native.HostABI.Snapshot

def admits (records : List Record) (t : Ty) : Bool :=
  (t.useParams records .duplicate).isSome && (t.useParams records .forget).isSome &&
  headerValue records t true

def type? (l : Layout) (s : Slot) : Option Ty := do
  let t ← if s.live then do
    let .ref t := s.ty | none
    pure t
  else pure s.ty
  guard ((t matches .named .. | .array ..) && !l.isPublicObject t)
  return t

private def label (t : Ty) := Naming.exposed (Naming.typeLabel t)
def carrier (t : Ty) := "vv_snapshot_" ++ label t

def parameter (t : Ty) (shared : Bool) (name : String) : Parameter :=
  let cv := if shared then "const " else ""
  .wrapped (cv ++ carrier t ++ " *") (cv ++ "vv_val_" ++ label t) name

def state (l : Layout) (t : Ty) : String :=
  let name := carrier t
  let key := "VV_DECL_" ++ name
  String.intercalate "\n" [
    "#ifndef " ++ key, "#define " ++ key,
    "typedef struct { " ++ l.ctype t ++ " value; uint8_t ready; } " ++ name ++ ";",
    "#endif",""]

def declarations (p : Checked) (l : Layout) (roots : List Ty) : Result (List String) := do
  if roots.isEmpty then return []
  let l := {l with namePrefix := "vv_", separate := true}
  for t in roots do
    unless admits p.records t do
      throw s!"'{t.spelling}' needs repr C or a copyable, forgettable value without loans at an object boundary"
  let mut out := #[]
  for t in ← headerTypes p roots do
    if !(t matches .named .. | .array ..) then continue
    let d ← if l.isPublicObject t then objectDeclaration p l t true else headerProduct p l t
    out := out.push d
  for t in roots do out := out.push (state l t)
  let types := roots.map fun t => s!"using vv_val_{label t} = ::vive::snapshot<{carrier t}>;"
  return out.toList ++ [wrappedDeclarations types]

def objects (p : Checked) (l : Layout) (byValue : Bool) (roots : List Ty) (args : List (Slot × Nat)) :
    Result (List String × List String) := do
  if roots.isEmpty then return ← Object.declarations p l args
  if byValue then throw "an opaque value uses the status ABI"
  let snapshots ← declarations p l roots
  let (cs,rs) ← Object.declarations p l (args.filter fun (s,_) => (type? l s).isNone)
  return (cs ++ snapshots,rs)

/-- At the C boundary, check only the active arm. Public products use
    their ordinary scalar checks. Inactive union members are unreadable. -/
private partial def validate (p : Checked) (t : Ty) (x refuse : String) (depth : Nat) : List String := Id.run do
  if t.isScalar then return Object.checks (.scalar t) x refuse depth true
  if let .array n elem := t then
    let i := s!"i{depth}"
    let body := validate p elem s!"{x}.data[{i}]" refuse (depth+1)
    if body.isEmpty then return []
    return [s!"for (size_t {i}=0; {i}<{n}; ++{i}) " ++ "{ " ++ String.intercalate " " body ++ " }"]
  let .named name args := t | return []
  let r := (p.records.find? (·.name == name)).get!
  let fields := (r.fieldsAt args).zipIdx.map fun (f,i) => validate p f.ty s!"{x}.f{i}" refuse depth
  if r.cases.isEmpty then return fields.flatten
  let mut cases := [s!"if ({x}.tag >= {r.cases.length}) {refuse}"]
  let mut remaining := fields
  for ((_,size),ordinal) in r.cases.zipIdx do
    let checks := (remaining.take size).flatten
    remaining := remaining.drop size
    unless checks.isEmpty do
      cases := (s!"if ({x}.tag == {ordinal}) " ++ "{ " ++ String.intercalate " " checks ++ " }") :: cases
  return cases.reverse

def inputChecks (p : Checked) (t : Ty) (i : Nat) (failure : String) : List String :=
  let refuse := "return " ++ failure ++ ";"
  s!"  if (!x{i}->ready) {refuse}" :: validate p t s!"x{i}->value" refuse 0

def localArg (l : Layout) (s : Slot) (i : Nat) (byValue : Bool) : List String :=
  match type? l s with
  | none => if s.live then [] else [s!"  {l.ctype s.ty} x{i};"]
  | some t =>
    if !s.live then [s!"  {carrier t} x{i}; x{i}.ready = 1;"]
    else if byValue then [] else [s!"  {l.ctype s.ty} r{i} = &x{i}->value;"]

def argument (i : Nat) (live byValue : Bool) : String :=
  if !live then s!"&x{i}.value" else if byValue then s!"&x{i}->value" else s!"&r{i}"

end Vive.Core.Native.HostABI.Snapshot
