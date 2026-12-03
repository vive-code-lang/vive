-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Search.Syntax

/-!
# The optional forward-search prefix

The preprocessor chooses either the ordinary loop guard or a memchr
prefix followed by the same guard. The prefix skips the consecutive
nonmatching bytes, records the last one and advances the cursor.
The first byte is tested before the library call on the remaining span.
-/
namespace Vive.C.Views.Search

namespace Fast

def condition := "#if defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)\n"

def render (f : Fast) := String.intercalate "\n" [
  f.label ++ ": {", s!"uint64_t end = {f.limit};",
  s!"if (end > {f.data}.len) end = {f.data}.len;",
  s!"if ({f.index} < end) " ++ "{",
  s!"const uint8_t *data = {f.data}.data + {f.index}; const size_t count = (size_t)(end-{f.index});",
  s!"size_t n = count; if ({f.seek} <= UINT8_MAX) " ++ "{ " ++
    s!"if (*data == (uint8_t){f.seek}) n=0; else " ++ "{ " ++
    s!"const uint8_t *hit = (const uint8_t *)(memchr)(data+1,(int){f.seek},count-1); " ++
    "if (hit) n = (size_t)((uintptr_t)hit - (uintptr_t)data); } }",
  "if (n) { " ++ s!"{f.last} = data[n-1]; {f.index} += n;" ++ " }","}","}"]

private def name (line intro_ : String) : Option String := do
  guard (line.startsWith intro_)
  let id := String.mk ((line.drop intro_.length).toList.takeWhile fun c => c.isAlphanum || c == '_')
  guard (Scalar.Lexer.identifier id)
  return id

private def fields (fast : String) : Option (Fast × String) := do
  let [label,limit,data,index,_,seek,last,_,_,test] := fast.splitOn "\n" | none
  let f : Fast := ⟨← name label "", ← name limit "uint64_t end = ", ← name data "if (end > ",
    ← name index "if (", ← name seek "size_t n = count; if (", ← name last "if (n) { "⟩
  return (f,test)

def branches (fast slow : String) : Option Fast := do
  let (f,test) ← fields fast
  if fast = f.render ++ "\n" ++ test ∧ slow = f.label ++ ": " ++ test then some f else none

theorem branches_read (hit : branches fast slow = some f) :
    ∃ test, fast = f.render ++ "\n" ++ test ∧ slow = f.label ++ ": " ++ test := by
  obtain ⟨⟨a,test⟩,_,got⟩ := Option.bind_eq_some.mp hit
  dsimp only at got
  split at got <;> try contradiction
  rename_i ok
  cases Option.some.inj got
  exact ⟨test,ok⟩

def split? (src : String) : Option (String × Option Fast) := do
  match src.splitOn condition with
  | [_] => return (src,none)
  | [before,body] =>
    let [fast,rest] := body.splitOn "\n#else\n" | none
    let [slow,after_] := rest.splitOn "\n#endif" | none
    return (before ++ slow ++ after_,some (← branches fast slow))
  | _ => none

/-- The distance to the first byte equal to the sought word, or the
    count on an exhausted span. This includes the leading byte test. -/
def skip (src : Views.Descriptor) (heap : Views.Heap) (key : UInt64) (start count : Nat) : Option Nat :=
  if key.toNat > 255 then some count else go 0 count
where
  go (offset : Nat) : Nat → Option Nat
    | 0 => some offset
    | n+1 => do
      let b ← src.load? heap (start+offset).toUInt64
      if b.toUInt64 == key then return offset
      go (offset+1) n

private def word (vars : Views.Vars) (slots : Views.Slots) (id : String) : Option UInt64 := do
  Views.readWord slots (← Views.word? vars (.name id))

def run (p : Fast) (vars : Views.Vars) (f : Views.Frame) : Option Views.Frame := do
  let d ← Views.getView vars f.slots (.name p.data)
  let bound ← word vars f.slots p.limit
  let index ← word vars f.slots p.index
  let end_ := min d.len.toNat bound.toNat
  if index.toNat ≥ end_ then return f
  let needle ← word vars f.slots p.seek
  let n ← skip d f.heap needle index.toNat (end_-index.toNat)
  if n = 0 then return f
  let b ← d.load? f.heap (index.toNat+n-1).toUInt64
  let slots ← Views.putWord vars f.slots (.name p.last) b.toUInt64
  let next ← Views.putWord vars slots (.name p.index) (index+n.toUInt64)
  return {f with slots := next}

end Fast

end Vive.C.Views.Search
