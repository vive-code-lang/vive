-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ByteLayout
import Vive.Core.IR.Integer
import Vive.HostView.IR
import Vive.IEEE.Format

/-! Types shared by the source reader, procedure signatures and checked instructions. -/
namespace Vive.Core

/-- The available IEEE precisions in order of increasing width. -/
def floatPrecisions : List IEEE.Precision := [.binary32, .binary64]

/-- A named interval has word storage but no width for bit operations.
    A named integer inherits its declared representation. -/
inductive IntType where
  | structural (domain : IntDomain)
  | fixed (name : String) (rep : IntRep)
  | interval (name : String) (lo hi : Int)
  deriving Inhabited, Repr, DecidableEq, Hashable

namespace IntType

def name? : IntType → Option String
  | .structural _ => none
  | .fixed n _ | .interval n .. => some n

def storage : IntType → IntDomain
  | .structural d => d
  | .fixed _ rep => .full rep
  | .interval _ lo hi => ⟨⟨lo < 0, .u64⟩,lo,hi⟩

/-- Check the exact inclusive bounds in the selected word storage. -/
def bounded (name : String) (lo hi : Int) : Result IntType := do
  let d := IntType.interval name lo hi
  if lo > hi then throw s!"empty domain '{name}'"
  let rep := d.storage.rep
  unless rep.lower ≤ lo && hi ≤ rep.upper do throw s!"domain '{name}' exceeds {rep.spelling} storage"
  return d

def spelling : IntType → String
  | .structural d => d.spelling
  | .fixed n _ | .interval n .. => n

end IntType

inductive Ty where
  | integer (scalar : IntType)
  | array (count : Nat) (elem : Ty)
  | view (writable : Bool) (elem : Ty)
  | packedBytes (writable : Bool) (layout : PackedFormat)
  | host (kind : HostView.Kind)
  | boolean | word | octet | fp (p : IEEE.Precision) | owner | span | bytes | mutbytes | var (name : String) | named (name : String) (args : List Ty)
  | cell (elem : Ty) | buf (elem : Ty) | slots (elem : Ty) | compact (elem : Ty)
  | ref (elem : Ty) | slice (elem : Ty)
  | destinations (elem : Ty) | destination (elem : Ty)
  | arrayPrefix (count : Nat) (elem : Ty)
with
  /-- Cache the complete structural hash at construction, including nominal
      arguments shared between instances. Equality still compares the fields. -/
  @[computed_field] hashCode : Ty → UInt64
    | .integer d => mixHash 0 (hash d)
    | .array n e => mixHash (mixHash 1 (hash n)) e.hashCode
    | .view w e => mixHash (mixHash 2 (hash w)) e.hashCode
    | .packedBytes w f => mixHash (mixHash 3 (hash w)) (hash f)
    | .host h => mixHash 4 (hash h)
    | .boolean => 5 | .word => 6 | .octet => 7
    | .fp p => if p == .binary32 then 8 else 9
    | .owner => 10 | .span => 11 | .bytes => 12 | .mutbytes => 13
    | .var n => mixHash 14 (hash n)
    | .named n args => args.foldl (fun h a => mixHash h a.hashCode) (mixHash 15 (hash n))
    | .cell e => mixHash 16 e.hashCode | .buf e => mixHash 17 e.hashCode
    | .slots e => mixHash 18 e.hashCode | .compact e => mixHash 19 e.hashCode
    | .ref e => mixHash 20 e.hashCode | .slice e => mixHash 21 e.hashCode
    | .destinations e => mixHash 22 e.hashCode | .destination e => mixHash 23 e.hashCode
    | .arrayPrefix n e => mixHash (mixHash 24 (hash n)) e.hashCode
  deriving Repr, Inhabited

namespace Ty

-- Reduce constructor equality to equality of each field. Deciding the
-- simplified proposition via an iff keeps the result reducible by the kernel.
local macro "decideFields" a:ident b:ident elem:ident args:ident : tactic =>
  `(tactic|
    cases $a:ident <;> cases $b:ident <;>
      refine @decidable_of_iff _ _ (by conv => rhs; simp; rfl) ?_ <;>
      repeat' first
        | infer_instance
        | refine @instDecidableAnd _ _ ?_ ?_
        | exact $elem:ident _ _
        | exact $args:ident _ _)

mutual
  private def decideEq (a b : Ty) : Decidable (a = b) :=
    withPtrEqDecEq a b fun _ => by decideFields a b decideEq decideArgs

  private def decideArgs (xs ys : List Ty) : Decidable (xs = ys) :=
    withPtrEqDecEq xs ys fun _ => by decideFields xs ys decideEq decideArgs
end

instance : DecidableEq Ty := decideEq

/-- The type inside a unary constructor. Nominal arguments are handled separately. -/
@[inline,simp] def inner? : Ty → Option Ty
  | .view _ t | .array _ t | .arrayPrefix _ t | .destinations t | .destination t | .cell t
  | .buf t | .slots t | .compact t | .ref t | .slice t => some t
  | _ => none

/-- Rebuild a unary type after matching its child. -/
@[inline,simp] abbrev withInner (ty value : Ty) : Ty :=
  match ty with
  | .array n _ => .array n value
  | .arrayPrefix n _ => .arrayPrefix n value
  | .view w _ => .view w value
  | .slice _ => .slice value
  | .ref _ => .ref value
  | .buf _ => .buf value
  | .cell _ => .cell value
  | .slots _ => .slots value
  | .compact _ => .compact value
  | .destination _ => .destination value
  | .destinations _ => .destinations value
  | _ => ty

theorem inner_lt (h : inner? t = some u) : sizeOf u < sizeOf t := by
  cases t <;> simp [inner?] at h
  all_goals subst u; simp <;> omega

instance : Hashable Ty := ⟨Ty.hashCode⟩

/-- Substituting arguments preserves this outer shape of a receiver. -/
def headHash (t : Ty) : UInt64 :=
  hash (match t with | .named n _ => Ty.named n [] | e => e.withInner .word)

def intDomain? : Ty → Option IntDomain
  | .word => some .word | .octet => some .octet | .integer i => some i.storage
  | _ => none

/-- An open parameter carries the integer requirement to its applications. -/
abbrev admitsInteger (t : Ty) := t.intDomain?.isSome || (t matches .var _)

def ofIntDomain (d : IntDomain) : Ty :=
  if d == .octet then .octet else .integer (.structural d)

end Ty

/-- A slice of host text or records has its own checked representation.
    Apply the same rule when substituting for a symbolic element. -/
def Ty.sharedSlice : Ty → Ty
  | .host (.record n) => .host (.slice (.record n))
  | .host .text => .host (.slice .text)
  | other => .slice other

/-- Substitute parameters simultaneously. Inserted arguments stay in the
    caller's scope. Only alias expansion reclassifies the slice carrier. -/
def Ty.subst (t : Ty) (bindings : List (String × Ty)) (expand := false) : Ty := match t with
  | .var n => (bindings.lookup n).getD t
  | .named n args => .named n (args.map (fun a => a.subst bindings expand))
  | .view _ e | .array _ e | .arrayPrefix _ e | .destinations e | .destination e
  | .cell e | .buf e | .slots e | .compact e | .ref e => t.withInner (e.subst bindings expand)
  | .slice e =>
    let elem := e.subst bindings expand
    match expand with | false => .slice elem | true => .sharedSlice elem
  | other => other

theorem Ty.subst_empty (t : Ty) : t.subst [] = t := by
  induction t using Ty.rec (motive_2 := fun xs => xs.map (·.subst []) = xs)
  all_goals simp_all [Ty.subst]

/-- Ordinary substitution with no bindings can return the original type. -/
@[inline] private def Ty.substIfBound (t : Ty) (bindings : List (String × Ty)) (expand : Bool) : Ty :=
  match bindings, expand with
  | [], false => t
  | _, _ => t.subst bindings expand

@[csimp] private theorem Ty.subst_eq_ifBound : @Ty.subst = Ty.substIfBound := by
  funext t bindings expand
  cases bindings <;> cases expand <;> simp [Ty.substIfBound, Ty.subst_empty]

/-- Atomic spellings can encode internal identities when the type is
    embedded in a native symbol. Diagnostics use the source vocabulary. -/
structure Ty.Spellings where
  integer : IntType → String := IntType.spelling
  nominal : String → String := id
  parameter : String → String := id
  host : HostView.Kind → String := HostView.Kind.spelling

@[specialize] def Ty.spell (style : Ty.Spellings) : Ty → String
  | .packedBytes w f => (if w then "mutbytes" else "bytes") ++ "<" ++ f.spelling ++ ">"
  | .boolean => "bool" | .host h => style.host h
  | .integer d => style.integer d
  | .fp p => p.spelling
  | .word => "word" | .octet => "u8" | .owner => "owner" | .span => "span"
  | .bytes => "bytes" | .mutbytes => "mutbytes" | .var n => style.parameter n
  | .named n [] => style.nominal n
  | .named n args => style.nominal n ++ "<" ++ String.intercalate "," (args.map fun t => Ty.spell style t) ++ ">"
  | .view w e => (if w then "mutview" else "view") ++ "<" ++ Ty.spell style e ++ ">"
  | .array n e => s!"array<{Ty.spell style e},{n}>"
  | .arrayPrefix n e => s!"array<array<{Ty.spell style e},{n}>,prefix>"
  | .destinations e => "destinations<" ++ Ty.spell style e ++ ">"
  | .destination e => "destination<" ++ Ty.spell style e ++ ">"
  | .cell e => "cell<" ++ Ty.spell style e ++ ">"
  | .buf e => "buffer<" ++ Ty.spell style e ++ ">"
  | .slots e => "slots<" ++ Ty.spell style e ++ ">"
  | .compact e => "compact<" ++ Ty.spell style e ++ ">"
  | .ref e => "ref<" ++ Ty.spell style e ++ ">"
  | .slice e => "slice<" ++ Ty.spell style e ++ ">"

def Ty.spelling (t : Ty) := Ty.spell {} t

/-- The type observed through one shared reference or directly in a place. -/
def Ty.referent : Ty → Ty
  | .ref t => t
  | t => t

/-- Plain scalars may be overwritten and carry no disposal obligation. -/
def Ty.isScalar : Ty → Bool
  | .boolean | .word | .octet | .integer _ | .fp _ => true
  | _ => false

def Ty.hostElement? : Ty → Option Ty
  | .host (.slice e) => some (.host e.type)
  | .slice .bytes => some .bytes
  | _ => none

def Ty.isHostBorrow : Ty → Bool
  | .host _ => true
  | _ => false

/-- Preserve the storage descriptor when a typed window crosses the C boundary. -/
def Ty.bytesOf (writable : Bool) : Option PackedFormat → Ty
  | none => if writable then .mutbytes else .bytes
  | some fmt => .packedBytes writable fmt

def Ty.packedFormat? : Ty → Option PackedFormat
  | .packedBytes _ fmt => some fmt
  | _ => none

def Ty.byteCarrier : Ty → Ty
  | .packedBytes w _ => Ty.bytesOf w none
  | t => t

/-- Each range counts octets, including typed u8 at alignment one. -/
def Ty.octetCarrier : Ty → Ty
  | .view w .octet => Ty.bytesOf w none
  | t => t.byteCarrier

/-- Byte views borrow external storage for the duration of their call. -/
def Ty.isByteView : Ty → Bool
  | .packedBytes .. => true
  | .bytes | .mutbytes => true
  | _ => false

/-- Public input views have a fixed-width element representation at the C boundary. -/
def Ty.isMemoryView (t : Ty) : Bool := t == .span || t.isByteView

def Ty.isLoanDescriptor (t : Ty) := t.isByteView || (t matches .slice _)

def Ty.isTypedView (t : Ty) := t matches .view ..

def Ty.isWindow (t : Ty) := t.isByteView || t.isTypedView

/-- Word spans and byte-backed descriptors can lend their storage for a call. -/
def Ty.isView (t : Ty) := t.isMemoryView || t.isTypedView

def Ty.isExclusiveView (t : Ty) := t matches .mutbytes | .view true _ | .packedBytes true _

def Ty.isSharedView (t : Ty) := t.isView && !t.isExclusiveView

def Ty.isLoan : Ty → Bool
  | .packedBytes .. => true
  | .view .. | .ref _ | .slice _ | .span | .bytes | .mutbytes => true
  | _ => false

def Ty.isBorrowed : Ty → Bool
  | .packedBytes .. => true
  | .host _ => true
  | .span | .bytes | .mutbytes | .view .. | .ref _ | .slice _ => true
  | _ => false

/-- Borrowed slots own no storage. Abstract type parameters may own storage. -/
def Ty.owns : Ty → Bool
  | .packedBytes .. => false
  | .host _ | .boolean | .word | .octet | .integer _ | .fp _ | .span | .bytes | .mutbytes | .view .. | .ref _ | .slice _ => false
  | _ => true

end Vive.Core
