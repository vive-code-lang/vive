-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Types
import Vive.C.Views.Memory
import Vive.C.Scalar.Worker

namespace Vive.C.Views
open Scalar (Place Tokens Expr)

structure Variable where
  name : String
  mode : Mode
  deriving DecidableEq, Repr

def Variable.place (v : Variable) : Place :=
  if v.mode.pointer then .deref (.name v.name) else .name v.name

abbrev Vars := List Variable
def index? (vars : Vars) (p : Place) := (vars.map Variable.place).idxOf? p

def word? (vars : Vars) (p : Place) : Option Nat :=
  if p matches .field .. then none else
  (index? vars p).filter fun i => vars[i]?.any (·.mode.kind == .word)

def view? (vars : Vars) (p : Place) (store := false) : Option Nat :=
  (index? vars p).filter fun i => vars[i]?.any fun v =>
    match v.mode.kind with
    | .bytes edit => !store || edit
    | .word => false

namespace Parser

private def param (ts : Tokens) : Option (Variable × Tokens) := do
  if let some (v,tail) := Scalar.Parser.variable? .restricted ts then
    guard (v.ty == .u64)
    return (⟨v.name,⟨.word,v.pointer⟩⟩,tail)
  let tail := match ts with | .name "const" :: rest => rest | _ => ts
  let .name ty :: rest := tail | none
  let edit := ty == descriptor true
  guard (edit || ty == descriptor false)
  let (pointer,rest) := match rest with
    | .symbol "*" :: .name "restrict" :: rest | .symbol "*" :: .name "VV_RESTRICT" :: rest => (true,rest)
    | _ => (false,rest)
  let .name id :: rest := rest | none
  guard (Scalar.Lexer.identifier id)
  return (⟨id,⟨.bytes edit,pointer⟩⟩,rest)

private def locals : Nat → Tokens → Vars × Tokens
  | 0,ts => ([],ts)
  | n+1,ts => match param ts with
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
  | view (value : Descriptor)
  deriving DecidableEq, Repr

abbrev Slots := Array (Option Value)

def readWord (s : Slots) (i : Nat) := match s[i]? with
  | some (some (.word n)) => some n
  | _ => none

def readView (s : Slots) (i : Nat) := match s[i]? with
  | some (some (.view d)) => some d
  | _ => none

def getView (vars : Vars) (s : Slots) (p : Place) (edit := false) := (view? vars p edit).bind (readView s)

def putWord (vars : Vars) (s : Slots) (target : Place) (word : UInt64) : Option Slots := do
  let i ← word? vars target
  guard (i < s.size)
  return s.set! i (some (.word word))

private def integer (x : UInt64) : Scalar.Cell := ⟨.u64,some (x.toNat : Int),true⟩

/-- The scalar evaluator reads a word variable or the size_t member
    of a descriptor. Reads require an initialized slot. -/
def lookup (vars : Vars) (s : Slots) : Scalar.Lookup
  | .outer (.field p "len") => (getView vars s p).map (integer ∘ Descriptor.len)
  | .outer p => ((word? vars p).bind (readWord s)).map integer
  | .temp _ => none

def toWord (v : Scalar.Number) := (Scalar.CType.u64.convert v.val).toNat.toUInt64

def value (get : Scalar.Lookup) (e : Expr) := (e.eval get).map toWord

def test (get : Scalar.Lookup) (e : Expr) := (e.eval get).map (·.val != 0)

end Vive.C.Views
