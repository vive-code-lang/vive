-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Decisions

/-! S-FRAME-001. The tested place is read once. Literal intervals
    admit an inclusive upper bound after excluding the empty interval.
    Quoted sets are partitioned into groups of 64 values. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Site)

inductive Interval where
  | empty
  | through (last : Nat)
  | after (before last : Nat)

abbrev below (x hi : Nat) (inclusive : Bool) := if inclusive then x ≤ hi else x < hi

def interval (lo hi : Nat) (inclusive : Bool) : Interval :=
  let last := if inclusive then hi else hi-1
  if below lo hi inclusive then
    if lo = 0 then .through last else .after (lo-1) last
  else .empty

def Interval.contains (x : Nat) : Interval → Prop
  | .empty => False
  | .through n => x ≤ n
  | .after a b => a < x ∧ x ≤ b

theorem interval_iff (x lo hi : Nat) (inclusive : Bool) :
    (interval lo hi inclusive).contains x ↔ lo ≤ x ∧ below x hi inclusive := by
  cases inclusive <;> simp only [interval, Bool.false_eq_true, ↓reduceIte] <;>
    split <;> (try split) <;> simp_all [Interval.contains, below] <;> omega

def mask (chunk : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys =>
    if y / 64 = chunk then (1 <<< (y % 64)) ||| mask chunk ys else mask chunk ys

/-- The selector and shift test exactly the written values, including
    duplicates, zero, and the bit at the end of each group. -/
theorem mask_iff (x : Nat) (values : List Nat) :
    (mask (x/64) values).testBit (x%64) = true ↔ x ∈ values := by
  induction values with
  | nil => simp [mask]
  | cons y ys ih =>
    by_cases eq : y/64 = x/64
    · have rem : y%64 = x%64 ↔ x = y := by omega
      simp [mask, eq, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, rem, ih]
    · have ne : x ≠ y := by omega
      simp [mask, eq, ne, ih]

inductive Members where
  | words (values : List Expr)
  | bounds (lo hi : Input) (inclusive : Bool)
  | bytes (values : List Nat)

def members? (kind : String) (args : List Input) : Option (Input × Members) := do
  let x :: rest := args | none
  match kind, rest with
  | "in []", vals => return (x, .words (vals.map Input.term))
  | kind, [lo, hi] => return (x, .bounds lo hi (← Surface.inclusiveRange? kind))
  | "in bytes", [lit] =>
    let .name t := lit.term | none
    let data ← (Core.ByteLiterals.decode t.text).toOption
    return (x, .bytes (data.toList.map UInt8.toNat))
  | _, _ => none

private def memberTest (site : Site) (fixed : Bool) :
    Read (String → String → String → Core.Check.Continuation → Read Unit) := do
  unless fixed do return fun op x y edge => effect site op [x,y] edge
  let pred ← temporary "bool"
  let word ← temporary
  return fun op x y edge => do
    let (x,y) ← if op == "eq" then pure (x,y) else integerOperands site x y
    effect site ("int." ++ op) [pred,x,y]
    effect site "bool-word" [word,pred]
    effect site "eq" [word,"1"] edge

private def testSet (site : Site) (signed : Bool) (x : String) (members : List String)
    (yes : String) (edge : Core.Check.Continuation) : Read Unit := do
  let some last := members.getLast? | effect site "lt" [x,"0"] edge
  let test ← memberTest site signed
  for w in members.dropLast do
    let next ← label
    test "eq" x w (.branch yes next)
    mark site next
  test "eq" x last edge

private def groupMask (site : Site) (x dst : String) (data : List Nat) (last : Nat) : Read String := do
  if last == 0 then return toString (mask 0 data)
  let join ← label
  for i in [:last] do
    let continue_ ← label
    effect site "lt" [x, toString (64*(i+1))] (.otherwise continue_)
    effect site "set" [dst, toString (mask i data)]
    goto site join
    mark site continue_
  effect site "set" [dst, toString (mask last data)]
  mark site join
  return dst

private def record (site : Collection.Site) : Read Unit :=
  modify fun s => {s with program := {s.program with members := s.program.members.push site}}

private def memberScope : Read Surface.Frame.StaticWord.Scope := do
  let ctx ← read
  return ctx.calls.memberScope ctx.source.environment.shapes ctx.localCalls.contains
    (ctx.source.body.logical.arithmetic.word == .wrapping)

private def query (token : Expr) (subject : String) (style : Collection.Style String String) (yes no : String) : Read Unit := do
  record ⟨token,subject,style,← checkpoint token.site,yes,no,← memberScope⟩

private def targets (hit : Option String) (no : String) (empty : Bool) : Read (String × Core.Check.Continuation) := do
  let some yes := hit | return (← label, .otherwise no)
  let yes := if empty then no else yes
  return (yes, .branch yes no)

private def bytes (token : Expr) (site : Site) (x : String) (data : List Nat) (hit : Option String)
    (miss : String) : Read Unit := do
  let first ← checkpoint token.site
  let (yes,edge) ← targets hit miss data.isEmpty
  let count := data.foldl (fun n x => max n (x/64+1)) 0
  let layout ← if data.length ≤ count then do
    testSet site false x (data.map toString) yes edge
    pure none
  else do
    effect site "lt" [x, toString (64*count)] (.otherwise miss)
    let bit ← temporary
    let bitmap ← groupMask site x bit data (count-1)
    effect site "shr" [bit, bitmap, x]
    effect site "and" [bit, bit, "1"]
    effect site "lt" ["0",bit] edge
    pure (some (Collection.Bitmap.mk count bit))
  if hit.isNone then mark site yes
  record ⟨token,x,.bytes layout,first,yes,miss,{}⟩

private def memberWord (subject : Input) : Read String := do
  let x ← subject.numberInput (expected := if Surface.Frame.negativeAtom subject.term then none else some "word")
  if (← typeOf x).any (← read).source.environment.shapes.fixedInteger then
    let out ← temporary
    effect subject.term.site "int.bits" [out,x]
    return out
  return x

private def inputs (subject : Input) (terms : List Expr) : Read (Bool × String × List String) := do
  let signed := !terms.isEmpty && (← read).source.environment.shapes.signedInteger (← subject.numberType)
  let x ← if signed then subject.numberInput else memberWord subject
  let scope ← memberScope
  let list : List Int ← liftM <| terms.mapM (Surface.Frame.StaticWord.setMember scope "")
  if !signed && list.any (· < 0) then throw "expected a signed set subject"
  return (signed,x,list.map toString)

def Members.test (token : Expr) (site : Site) (subject : Input) (members : Members)
    (hit : Option String) (no : String) : Read Unit := do
  match members with
  | .words ws =>
    let (signed,x,ws) ← inputs subject ws
    let (yes,edge) ← targets hit no ws.isEmpty
    unless signed do query token x .words yes no
    testSet site signed x ws yes edge
    if hit.isNone then mark site yes
  | .bytes data =>
    Framed.bytes token site (← memberWord subject) data hit no
  | .bounds low high inclusive =>
    let shapes := (← read).source.environment.shapes
    if let some (lo,hi) ← shapes.constantBounds? low.term high.term subject.numberType then
      let x ← memberWord subject
      let limits := interval lo hi inclusive
      let (yes,edge) ← targets hit no (limits matches .empty)
      query token x .constants yes no
      match limits with
      | .empty => effect site "lt" [x,"0"] edge
      | .through b => effect site "le" [x,toString b] edge
      | .after a b =>
        effect site "lt" [toString a,x] (.otherwise no)
        effect site "le" [x,toString b] edge
      if hit.isNone then mark site yes
      return
    let (yes,edge) ← targets hit no false
    let types ← #[subject,low,high].mapM Input.numberType
    let peer? := shapes.intervalPeer? #[subject.term,low.term,high.term] types
    let vs ← inputValues [subject,low,high] fun i arg => do
      let some peer := peer? | memberWord arg
      if i > 0 && Surface.Frame.integerAtom arg.term then return ← arg.number subject none
      if Surface.Frame.contextualInteger arg.term || types[i]! == "bool" then
        return ← arg.readAs (some (← temporary peer))
      arg.numberInput
    let (x,lo,hi) := (vs[0]!,vs[1]!,vs[2]!)
    if peer?.isNone then query token x (.bounds lo hi) yes no
    let test ← memberTest site peer?.isSome
    test "le" lo x (.otherwise no)
    test (if inclusive then "le" else "lt") x hi edge
    if hit.isNone then mark site yes

def Members.decision (token : Expr) (site : Site) (subject : Input) (members : Members) : Decision := fun ctx => do
  let (yes,no) := successors ctx
  members.test token site subject (some yes) no

end Vive.Compiler.Correspondence.Framed
