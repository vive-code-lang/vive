-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Execution
import Vive.C.Views.Types
import Vive.C.Views.Memory
import Vive.C.Scalar.Function

namespace Vive.C.Views
open Scalar (Place Tokens Expr)

structure Variable where
  name : String
  mode : Mode
  word32 : Bool := false
  alias : Option String := none
  deriving DecidableEq, Repr

def Variable.place (v : Variable) : Place := .declared v.name v.mode.pointer

abbrev Vars := List Variable
def namedAt (vars : Vars) (i : Nat) := vars[i]?.any fun v => !v.name.isEmpty

def index? (vars : Vars) (p : Place) :=
  (p.index? vars Variable.name (·.mode.pointer)).filter (namedAt vars)

theorem named_index (hit : index? vars p = some i) : namedAt vars i := (Option.filter_eq_some.mp hit).2

abbrev Wide (vars : Vars) := ∀ v ∈ vars, v.word32 = false

def word32 (vars : Vars) (i : Nat) := vars[i]?.any Variable.word32

def number? (vars : Vars) (p : Place) : Option Nat :=
  if p matches .field .. then none else
  (index? vars p).filter fun i => vars[i]?.any (·.mode.kind == .word)

def loan? (vars : Vars) (p : Place) : Option Nat :=
  (index? vars p).filter fun i => vars[i]?.any (·.mode.kind == .loan)

/-- A private Boolean local has a direct place. -/
def flag? (vars : Vars) : Place → Option Nat
  | p@(.name _) => (index? vars p).filter fun i => vars[i]?.any (·.mode.kind == .flag)
  | _ => none

/-- Integer and Boolean assignments can both change a tracked slot. -/
@[simp, inline] abbrev scalar? (vars : Vars) (p : Place) := number? vars p <|> flag? vars p

def word? (vars : Vars) (p : Place) := (number? vars p).filter (!word32 vars ·)

def view? (vars : Vars) (p : Place) (store := false) : Option Nat :=
  (index? vars p).filter fun i => vars[i]?.any fun v =>
    match v.mode.kind with
    | .bytes edit => !store || edit
    | _ => false

theorem named_number (h : number? vars p = some i) : namedAt vars i := by
  unfold number? at h
  split at h <;> try contradiction
  exact named_index (Option.filter_eq_some.mp h).1

theorem named_word (h : word? vars p = some i) : namedAt vars i :=
  named_number (Option.filter_eq_some.mp h).1

namespace Parser

private def binding (local_ : Bool) (ts : Tokens) : Option (Variable × Tokens) := do
  if let some (v,tail) := Scalar.Parser.variable? .restricted ts then
    let kind ← match v.ty with
      | .u64 | .u32 => some Kind.word
      | .boolean => if local_ then some .flag else none
      | _ => none
    return ({name := v.name,mode := ⟨kind,v.pointer⟩,word32 := v.ty == .u32},tail)
  let tail := match ts with | .name "const" :: rest => rest | _ => ts
  let .name ty :: rest := tail | none
  if ty.startsWith "vv_ref_" then
    let ((id,_),rest) ← Scalar.Parser.declarator .valueOnly rest
    return ({name := id, mode := ⟨.loan,false⟩, alias := some ty},rest)
  let edit := ty == descriptor true
  guard (edit || ty == descriptor false)
  let ((id,pointer),rest) ← Scalar.Parser.declarator .restricted rest
  return ({name := id, mode := ⟨.bytes edit,pointer⟩},rest)

def declarations : Scalar.Parser.Declarations Variable where
  signature
    | .name "bool" :: ts => Scalar.Parser.functionHeadWith (binding false) ts
    | _ => none
  locals := Scalar.Parser.localDeclsWith fun ts => (binding true ts).filter fun (v,_) => !v.mode.pointer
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
  let numeric := number? vars target
  let i ← scalar? vars target
  guard (i < s.size)
  let bits := if numeric.isSome then word else if word == 0 then 0 else 1
  return s.set! i (some (.word (convert (word32 vars i) bits)))

def integerCell (x : UInt64) (word32 : Bool := false) : Scalar.Cell :=
  ⟨if word32 then .u32 else .u64,some (x.toNat : Int),true⟩

/-- Read a scalar object or a descriptor length from an initialized slot. -/
def lookup (vars : Vars) (s : Slots) : Scalar.Lookup
  | .outer (.field p "len") => (getView vars s p).map (fun d => integerCell d.len)
  | .outer p => do
    if let some i := number? vars p then return integerCell (← readWord s i) (word32 vars i)
    if let some i := flag? vars p then return ⟨.boolean,some (← readWord s i).toNat,true⟩
    let .deref base := p | none
    return integerCell (← deref s (← loan? vars base))
  | .temp i => (readWord s (vars.length+i)).map (fun n => integerCell n)

def toWord (v : Scalar.Number) := (Scalar.CType.u64.convert v.val).toNat.toUInt64

def value (get : Scalar.Lookup) (e : Expr) := (e.eval get).map toWord

def test (get : Scalar.Lookup) (e : Expr) := (e.eval get).map (·.val != 0)

end Vive.C.Views
