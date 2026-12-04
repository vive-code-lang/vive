-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Types
import Vive.C.Views.Memory
import Vive.C.Scalar.Worker

namespace Vive.C.Views
open Scalar (Place Tokens Expr)

structure Variable where
  name : String
  mode : Mode
  word32 : Bool := false
  alias : Option String := none
  deriving DecidableEq, Repr

def Variable.place (v : Variable) : Place :=
  if v.mode.pointer then .deref (.name v.name) else .name v.name

abbrev Vars := List Variable
def namedAt (vars : Vars) (i : Nat) := vars[i]?.any fun v => !v.name.isEmpty

def index? (vars : Vars) (p : Place) := ((vars.map Variable.place).idxOf? p).filter (namedAt vars)

theorem named_index (hit : index? vars p = some i) : namedAt vars i := (Option.filter_eq_some.mp hit).2

def word32 (vars : Vars) (i : Nat) := vars[i]?.any Variable.word32

def number? (vars : Vars) (p : Place) : Option Nat :=
  if p matches .field .. then none else
  (index? vars p).filter fun i => vars[i]?.any (·.mode.kind == .word)

def loan? (vars : Vars) (p : Place) : Option Nat :=
  (index? vars p).filter fun i => vars[i]?.any (·.mode.kind == .loan)

def word? (vars : Vars) (p : Place) := (number? vars p).filter (!word32 vars ·)

def view? (vars : Vars) (p : Place) (store := false) : Option Nat :=
  (index? vars p).filter fun i => vars[i]?.any fun v =>
    match v.mode.kind with
    | .bytes edit => !store || edit
    | .word | .loan => false

theorem named_number (h : number? vars p = some i) : namedAt vars i := by
  unfold number? at h
  split at h <;> try contradiction
  exact named_index (Option.filter_eq_some.mp h).1

theorem named_word (h : word? vars p = some i) : namedAt vars i :=
  named_number (Option.filter_eq_some.mp h).1

namespace Parser

private def param (ts : Tokens) : Option (Variable × Tokens) := do
  if let some (v,tail) := Scalar.Parser.variable? .restricted ts then
    guard (v.ty == .u64)
    return ({name := v.name, mode := ⟨.word,v.pointer⟩},tail)
  let tail := match ts with | .name "const" :: rest => rest | _ => ts
  let .name ty :: rest := tail | none
  if ty.startsWith "vv_ref_" then
    let .name id :: rest := rest | none
    guard (Scalar.Lexer.identifier id)
    return ({name := id, mode := ⟨.loan,false⟩, alias := some ty},rest)
  let edit := ty == descriptor true
  guard (edit || ty == descriptor false)
  let (pointer,rest) := match rest with
    | .symbol "*" :: .name "restrict" :: rest | .symbol "*" :: .name "VV_RESTRICT" :: rest => (true,rest)
    | .symbol "*" :: rest => (true,rest)
    | _ => (false,rest)
  let .name id :: rest := rest | none
  guard (Scalar.Lexer.identifier id)
  return ({name := id, mode := ⟨.bytes edit,pointer⟩},rest)

private def automatic : Tokens → Option (Variable × Tokens)
  | .name "uint32_t" :: .name id :: ts => do
    guard (Scalar.Lexer.identifier id)
    return ({name := id, mode := ⟨.word,false⟩, word32 := true},ts)
  | ts => param ts

private def locals : Nat → Tokens → Vars × Tokens
  | 0,ts => ([],ts)
  | n+1,ts => match automatic ts with
    | some (v,.symbol ";" :: tail) =>
      if v.mode.pointer then ([],ts) else
      let (more,tail) := locals n tail
      (v::more,tail)
    | _ => ([],ts)

def declarations : Scalar.Parser.Declarations Variable where
  signature
    | .name "bool" :: ts => Scalar.Parser.functionHeadWith param ts
    | _ => none
  locals ts := locals ts.length ts
  name := Variable.name
end Parser

inductive Value where
  | word (value : UInt64)
  | loan (localSlot : Option Nat) (captured : UInt64)
  | view (value : Descriptor)
  deriving DecidableEq, Repr

abbrev Slots := Array (Option Value)

def readWord (s : Slots) (i : Nat) := match s[i]? with
  | some (some (.word n)) => some n
  | _ => none

/-- In the allocating frame a reference reads the addressed object.
    A suspended caller pins its object throughout the invocation. -/
def deref (s : Slots) (i : Nat) : Option UInt64 :=
  match s[i]? with
  | some (some (.loan (some home) _)) => readWord s home
  | some (some (.loan none x)) => some x
  | _ => none

def capture (vars : Vars) (s : Slots) (dst src : Place) : Option Slots := do
  let pos ← loan? vars dst
  let home ← word? vars src
  let value ← readWord s home
  guard (pos < s.size)
  return s.set! pos (some (.loan (some home) value))

def Value.inherit : Value → Value
  | .loan _ x => .loan none x
  | v => v

def inherit (s : Slots) := s.map (Option.map Value.inherit)

@[simp] theorem inherit_size (s : Slots) : (inherit s).size = s.size := by simp [inherit]

def readView (s : Slots) (i : Nat) := match s[i]? with
  | some (some (.view d)) => some d
  | _ => none

def getView (vars : Vars) (s : Slots) (p : Place) (edit := false) := (view? vars p edit).bind (readView s)

def convert (word32 : Bool) (x : UInt64) := if word32 then x.toUInt32.toUInt64 else x

def putWord (vars : Vars) (s : Slots) (target : Place) (word : UInt64) : Option Slots := do
  let i ← number? vars target
  guard (i < s.size)
  return s.set! i (some (.word (convert (word32 vars i) word)))

def integerCell (x : UInt64) (word32 : Bool := false) : Scalar.Cell :=
  ⟨if word32 then .u32 else .u64,some (x.toNat : Int),true⟩

/-- The scalar evaluator reads a word variable or the size_t member
    of a descriptor. Reads require an initialized slot. -/
def lookup (vars : Vars) (s : Slots) : Scalar.Lookup
  | .outer (.field p "len") => (getView vars s p).map (fun d => integerCell d.len)
  | .outer p => do
    if let some i := number? vars p then return integerCell (← readWord s i) (word32 vars i)
    let .deref base := p | none
    return integerCell (← deref s (← loan? vars base))
  | .temp _ => none

def toWord (v : Scalar.Number) := (Scalar.CType.u64.convert v.val).toNat.toUInt64

def value (get : Scalar.Lookup) (e : Expr) := (e.eval get).map toWord

def test (get : Scalar.Lookup) (e : Expr) := (e.eval get).map (·.val != 0)

end Vive.C.Views
