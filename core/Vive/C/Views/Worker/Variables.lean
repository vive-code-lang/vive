-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.MemberNames
import Vive.C.Scalar.Execution
import Vive.C.Views.Types
import Vive.C.Views.Memory
import Vive.C.Scalar.Function
import Vive.Analysis.Indexed.Tables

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

/-- Preserve first-declaration lookup when checking a complete call. -/
def Vars.positions (vars : Vars) :
    {table : Std.HashMap Place Nat // ∀ p : Place, p.index? vars Variable.name (·.mode.pointer) = table[p]?} :=
  ⟨Analysis.Indexed.firstPositions vars Variable.place,by
    intro p
    rw [Place.index?_eq,List.idxOf?,List.findIdx?_map,Analysis.Indexed.firstPositions_eq]
    rfl⟩

def index? (vars : Vars) (p : Place) :=
  (p.index? vars Variable.name (·.mode.pointer)).filter (namedAt vars)

theorem named_index (hit : index? vars p = some i) : namedAt vars i := (Option.filter_eq_some.mp hit).2

abbrev Wide (vars : Vars) := ∀ v ∈ vars, v.word32 = false

def word32 (vars : Vars) (i : Nat) := vars[i]?.any Variable.word32

/-- Resolve a direct variable or an addressed formal of the given kind. -/
@[inline] def typed? (vars : Vars) (p : Place) (kind : Kind) :=
  (index? vars p).filter fun i => vars[i]?.any (·.mode.kind == kind)

@[simp] theorem typed_field : typed? vars (.field base member) kind = none := rfl

def number? (vars : Vars) (p : Place) := typed? vars p .word
def fixed? (vars : Vars) (p : Place) :=
  (index? vars p).filter fun i => vars[i]?.any (fun v => v.mode.kind matches .fixed _)

def repAt (vars : Vars) (i : Nat) :=
  match vars[i]?.map (·.mode.kind) with
  | some (.fixed r) => r
  | _ => Core.IntDomain.word.rep

def aggregate? (vars : Vars) (p : Place) := typed? vars p .aggregate
def loan? (vars : Vars) (p : Place) := typed? vars p .loan
def flag? (vars : Vars) (p : Place) := typed? vars p .flag

/-- Integer and Boolean assignments can both change a tracked slot. -/
@[simp, inline] abbrev scalar? (vars : Vars) (p : Place) := number? vars p <|> flag? vars p <|> fixed? vars p

def word? (vars : Vars) (p : Place) := (number? vars p).filter (!word32 vars ·)

def view? (vars : Vars) (p : Place) (store := false) : Option Nat :=
  (index? vars p).filter fun i => vars[i]?.any fun v =>
    match v.mode.kind with
    | .bytes edit => !store || edit
    | _ => false

/-- Each mapped operand came from a position in the parsed fragment. -/
theorem assigned {f : α → Option β} {ps : List α} (mapped : ps.mapM f = some ids) (here : i ∈ ids) :
    ∃ p ∈ ps, f p = some i := by
  induction ps generalizing ids with
  | nil => cases mapped; cases here
  | cons p ps ih =>
    rw [List.mapM_cons] at mapped
    obtain ⟨j,hit,rest⟩ := Option.bind_eq_some.mp mapped
    obtain ⟨tail,more,same⟩ := Option.bind_eq_some.mp rest
    cases Option.some.inj same
    rcases List.mem_cons.mp here with eq | h
    · exact ⟨p,.head _,eq ▸ hit⟩
    · obtain ⟨q,pos,found⟩ := ih more h
      exact ⟨q,.tail _ pos,found⟩

theorem placed {f : α → Option β} {ps : List α} (mapped : ps.mapM f = some ids) (i) (here : i ∈ ids) :
    ∃ p, f p = some i :=
  (assigned mapped here).imp (fun _ h => h.2)

theorem named_number (h : number? vars p = some i) : namedAt vars i :=
  named_index (Option.filter_eq_some.mp h).1

theorem named_word (h : word? vars p = some i) : namedAt vars i :=
  named_number (Option.filter_eq_some.mp h).1

namespace Parser

private def binding (ts : Tokens) : Option (Variable × Tokens) := do
  if let some (v,tail) := Scalar.Parser.variable? .restricted ts then
    let kind ← match v.ty with
      | .u64 | .u32 => some Kind.word
      | .boolean => some .flag
      | .fixed r => some (.fixed r)
      | _ => none
    return ({name := v.name,mode := ⟨kind,v.pointer⟩,word32 := v.ty == .u32},tail)
  let tail := match ts with | .name "const" :: rest => rest | _ => ts
  let .name ty :: rest := tail | none
  let kind := unscoped ty
  if kind.startsWith "vv_ref_" then
    let ((id,_),rest) ← Scalar.Parser.declarator .valueOnly rest
    return ({name := id, mode := ⟨.loan,false⟩, alias := some ty},rest)
  if kind.startsWith "vv_type_" || kind.startsWith "type_" then
    let ((id,ptr),rest) ← Scalar.Parser.declarator .restricted rest
    return ({name := id,mode := ⟨.aggregate,ptr⟩,alias := some ty},rest)
  let edit := ty == descriptor true
  guard (edit || ty == descriptor false)
  let ((id,pointer),rest) ← Scalar.Parser.declarator .restricted rest
  return ({name := id, mode := ⟨.bytes edit,pointer⟩},rest)

def declarations : Scalar.Parser.Declarations Variable where
  signature
    | .name "bool" :: ts => Scalar.Parser.functionHeadWith binding ts
    | _ => none
  locals := Scalar.Parser.localDeclsWith fun ts => (binding ts).filter fun (v,_) => !v.mode.pointer
  name := Variable.name
end Parser

inductive Field where
  | word (n : UInt64)
  | fields (values : List Field)
  deriving Repr

namespace Field
mutual
  def equal : Field → Field → Bool
    | .word a,.word b => a == b
    | .fields xs,.fields ys => members xs ys
    | _,_ => false
  def members : List Field → List Field → Bool
    | [],[] => true
    | x::xs,y::ys => equal x y && members xs ys
    | _,_ => false
end

private theorem same (a b : Field) : equal a b ↔ a = b := by
  induction a using Field.rec (motive_2 := fun xs => ∀ ys, members xs ys = true ↔ xs = ys) generalizing b
  case nil ys => cases ys <;> dsimp only [members] <;> simp
  case cons _ _ _ _ ys => cases ys <;> dsimp only [members] <;> simp_all
  all_goals cases b <;> dsimp only [equal] <;> simp_all

instance : DecidableEq Field := fun a b => decidable_of_iff (equal a b) (same a b)
end Field

inductive Value where
  | word (value : UInt64)
  | aggregate (values : List Field)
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
  let bits := if numeric.isSome then word
    else if (flag? vars target).isSome then (if word == 0 then 0 else 1)
    else (repAt vars i).canonical word
  return s.set! i (some (.word (convert (word32 vars i) bits)))

def integerCell (x : UInt64) (word32 : Bool := false) : Scalar.Cell :=
  ⟨if word32 then .u32 else .u64,some (x.toNat : Int),true⟩

/-- Read a scalar object or a descriptor length from an initialized slot. -/
def lookup (vars : Vars) (s : Slots) : Scalar.Lookup
  | .outer (.field p "len") => (getView vars s p).map (fun d => integerCell d.len)
  | .outer p => do
    if let some i := number? vars p then return integerCell (← readWord s i) (word32 vars i)
    if let some i := flag? vars p then return ⟨.boolean,some (← readWord s i).toNat,true⟩
    if let some i := fixed? vars p then
      let r := repAt vars i
      return ⟨.fixed r,some (r.decode (← readWord s i)),true⟩
    let .deref base := p | none
    return integerCell (← deref s (← loan? vars base))
  | .temp i => (readWord s (vars.length+i)).map (fun n => integerCell n)

def toWord (v : Scalar.Number) := (Scalar.CType.u64.convert v.val).toNat.toUInt64

def value (get : Scalar.Lookup) (e : Expr) := (e.eval get).map toWord

def test (get : Scalar.Lookup) (e : Expr) := (e.eval get).map (·.val != 0)

end Vive.C.Views
