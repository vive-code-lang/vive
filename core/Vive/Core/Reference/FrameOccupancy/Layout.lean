-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.CaseFields
import Vive.Core.Reference.FrameOccupancy.Weights
import Vive.Core.Reference.Operands

namespace Vive.Core.Reference

/-- The interpretation of descriptors in a physical typing judgment.
    The unrestricted interpretation specifies representation alone.
    At execution, an interpretation identifies the host text, regions
    available to ordinary byte views and the element type of each pool. -/
class Resources where
  text : ByteView → Prop
  bytes : Nat → Prop
  pool : Nat → Ty → Prop

instance Resources.unrestricted : Resources := ⟨fun _ => True, fun _ => True, fun _ _ => True⟩

/-- Immutable octets are carried by the descriptor itself. External
    descriptors must use a region admitted by this interpretation. -/
def Resources.admits [r : Resources] : ByteRegion → Prop
  | .stored i => r.bytes i
  | .immutable _ => True

@[simp] theorem Resources.admits_all (k : ByteRegion) : @Resources.admits unrestricted k := by
  cases k <;> trivial

structure Resources.Extension (r s : Resources) : Prop where
  text : ∀ {v}, r.text v → s.text v
  bytes : ∀ {i}, r.bytes i → s.bytes i
  pool : ∀ {i t}, r.pool i t → s.pool i t

theorem Resources.Extension.admits (h : r.Extension s) {k : ByteRegion} :
    @Resources.admits r k → @Resources.admits s k := by
  cases k <;> first | exact h.bytes | exact id

theorem Resources.Extension.refl (r : Resources) : r.Extension r := ⟨id, id, id⟩

theorem Resources.Extension.trans {r s t : Resources} (h : r.Extension s) (k : s.Extension t) : r.Extension t :=
  ⟨fun x => k.text (h.text x), fun x => k.bytes (h.bytes x), fun x => k.pool (h.pool x)⟩

theorem Resources.unrestrict (r : Resources) : r.Extension unrestricted :=
  ⟨fun _ => True.intro, fun _ => True.intro, fun _ => True.intro⟩

end Vive.Core.Reference

namespace Vive.Core.Reference.FrameOccupancy.Composition

/-- One layer of a Reference value. Child types remain nominal, so recursive
    declarations need no finite depth cutoff. -/
inductive Layout where
  | value | word | octet | fp (p : IEEE.Precision) | owner | text | bytes | span | opaque
  | reference (elem : Ty)
  | pool (elem : Ty)
  | slice (elem : Ty)
  | product (fields : List Ty)
  | choice (tags : List (List Ty))
  | buffer (elem : Ty)
  | indexed (elem : Ty)
  | cell (elem : Ty)
  | cursor (elem : Ty)
  | arrayPrefix (count : Nat) (elem : Ty)
  deriving DecidableEq, Repr

/-- Only the full octet domain has its own Reference constructor. -/
def Layout.integer (d : IntDomain) : Layout := if d == .octet then .octet else .word

def layout (records : List Record) : Ty → Layout
  | .word | .boolean | .destination _ => .word
  | .octet => .octet
  | .integer d => .integer d.storage
  | .fp p => .fp p
  | .owner => .owner
  | .destinations t => .pool t
  | .host .text => .text
  | .host (.record n) => .reference (.named n [])
  | .host (.slice e) => .slice (.host e.type)
  | .span => .span
  | .ref t => .reference t
  | .slice t => .slice t
  | .bytes | .mutbytes | .packedBytes .. | .view .. => .bytes
  | .arrayPrefix n elem => .arrayPrefix n elem
  | .array n elem => .product (List.replicate n elem)
  | .buf t => .buffer t
  | .slots t => .indexed t
  | .cell t => .cell t
  | .compact t => .cursor t
  | .named name args =>
    match records.find? (·.name == name) with
    | none => .value
    | some r =>
      if r.isHostOwned then .opaque
      else if r.cases.isEmpty then .product ((r.fieldsAt args).map (·.ty))
      else .choice (r.payloadTypes args)
  | _ => .value

/-- The transfer of an aggregate must keep every nested descriptor and
    product shape, including occupied cells of sparse storage. A vacant
    collection can hold any valid element type. -/
inductive Shaped [Resources] (records : List Record) : Layout → Value → Prop where
  | value : Shaped records .value v
  | word : Shaped records .word (.word w)
  | octet : Shaped records .octet (.octet w)
  | fp : Shaped records (.fp p) (.fp p bits)
  | opaque : Shaped records .opaque (.opaque family token)
  | pool (issued : Resources.pool i t := by trivial) : Shaped records (.pool t) (.opaque "destinations" i)
  | owner : Shaped records .owner (.owner i cells)
  | span : Shaped records .span (.span cells)
  | reference (item : Shaped records (layout records t) v) : Shaped records (.reference t) (.reference v)
  | slice (items : ∀ v ∈ xs, Shaped records (layout records t) v) (bounds : lo ≤ hi ∧ hi ≤ xs.size) :
      Shaped records (.slice t) (.slice xs lo hi)
  | text (issued : Resources.text v) : Shaped records .text (.byteView v)
  | bytes (available : Resources.admits v.region := by apply Resources.admits_all) : Shaped records .bytes (.byteView v)
  | product (size : ts.length = vs.length)
      (fields : ∀ t v, (t,v) ∈ ts.zip vs → Shaped records (layout records t) v) :
      Shaped records (.product ts) (.record vs)
  | choice (active : tags[tag.toNat]? = some ts) (fields : Shaped records (.product ts) (.record vs)) :
      Shaped records (.choice tags) (.record (.word tag :: vs))
  | buffer (items : ∀ v ∈ xs, Shaped records (layout records t) v) :
      Shaped records (.buffer t) (.buffer cap xs)
  | indexed (items : ∀ v, some v ∈ xs → Shaped records (layout records t) v)
      (count : occupiedCells xs = n) :
      Shaped records (.indexed t) (.indexed n xs)
  | cell (item : Shaped records (layout records t) v) :
      Shaped records (.cell t) (.buffer 1 #[v])
  | cursor (items : ∀ v ∈ c.contents, Shaped records (layout records t) v) :
      Shaped records (.cursor t) (.compact cap c)
  | arrayPrefix (room : xs.length ≤ n) (items : ∀ v ∈ xs, Shaped records (layout records t) v) :
      Shaped records (.arrayPrefix n t) (.record xs)

theorem Shaped.extend {a b : Resources} (h : @Shaped a rs ty v) (weak : a.Extension b) : @Shaped b rs ty v := by
  induction h
  case text ok => exact .text (weak.text ok)
  case bytes ok => exact .bytes (weak.admits ok)
  case pool ok => exact .pool (weak.pool ok)
  case choice tag _ ih => exact .choice tag ih
  all_goals constructor <;> assumption

theorem Shaped.integer [Resources] (d : IntDomain) (n : UInt64) :
    Shaped records (.integer d) (integerValue d n) := by
  unfold integerValue Layout.integer
  split <;> constructor

theorem layout_integer {ty : Ty} (domain : ty.intDomain? = some d) : layout rs ty = .integer d := by
  cases ty <;> cases domain
  · rfl
  · change Layout.word = Layout.integer IntDomain.word; decide
  · change Layout.octet = Layout.integer IntDomain.octet; decide

theorem window_layout (h : Ty.isWindow t) : layout rs t = .bytes := by cases t <;> first | rfl | contradiction

end Vive.Core.Reference.FrameOccupancy.Composition
