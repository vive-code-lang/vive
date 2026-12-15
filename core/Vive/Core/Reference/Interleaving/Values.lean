-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Scalar
import Vive.Core.Result.Bind

namespace Vive.Core.Reference.Interleaving

inductive Scalar where
  | word | octet | fp (p : IEEE.Precision)
  deriving DecidableEq, Repr, Inhabited

def Scalar.integer (d : IntDomain) : Scalar := if d == .octet then .octet else .word

def Scalar.ofType : Ty → Option Scalar
  | .integer d => some (.integer d.storage)
  | .word | .boolean => some .word
  | .octet => some .octet
  | .fp p => some (.fp p)
  | _ => none

def Scalar.accepts : Scalar → Value → Prop
  | .word, .word _ | .octet, .octet _ => True
  | .fp p, .fp q _ => p = q
  | _, _ => False

namespace Entry
open scoped Vive.Core.Result

/-- Describe only the carrier supplied to the interpreter. Array layouts
    keep their count, so selecting a field does not expand the array. -/
inductive Data where
  | scalar (k : Scalar)
  | atom (t : Ty)
  | array (n : Nat) (elem : Data)
  | product (fields : List Data)
  | choice (arms : List Data)
  deriving Inhabited, Repr

namespace Data

mutual
  private def equal : Data → Data → Bool
    | .scalar a, .scalar b => a == b
    | .atom a, .atom b => a == b
    | .array n a, .array m b => n == m && equal a b
    | .product xs, .product ys | .choice xs, .choice ys => equalFields xs ys
    | _, _ => false
  private def equalFields : List Data → List Data → Bool
    | [], [] => true
    | x :: xs, y :: ys => equal x y && equalFields xs ys
    | _, _ => false
end

private theorem equal_iff (a b : Data) : equal a b = true ↔ a = b := by
  induction a using Data.rec (motive_2 := fun xs => ∀ ys, equalFields xs ys = true ↔ xs = ys) generalizing b
  case nil ys => cases ys <;> simp [equalFields]
  case cons _ _ _ _ ys => cases ys <;> simp_all [equalFields]
  all_goals cases b <;> simp_all [equal]

instance : DecidableEq Data := fun a b => decidable_of_iff (equal a b) (equal_iff a b)

def item : ObjectShape → Data
  | .scalar t => (Scalar.ofType t).map .scalar |>.getD (.atom t)
  | .array n elem => .array n (item elem)
  | .product _ fs => .product (fs.map item)

def parts : Data → Option (List Data)
  | .product ds => some ds
  | .array n d => some (List.replicate n d)
  | _ => none

inductive accepts : Data → Value → Prop where
  | scalar (ok : k.accepts v) : accepts (.scalar k) v
  | atom (ok : ObjectCodec.Scalar t v raw) : accepts (.atom t) v
  | tag {active : UInt64} {arms : List Data} (hit : arms[active.toNat]? = some arm)
      (payload : accepts arm (.record vs)) : accepts (.choice arms) (.record (.word active :: vs))
  | fields (shape : d.parts = some ds) (size : vs.length = ds.length)
      (each : ∀ k x, (k,x) ∈ ds.zip vs → accepts k x) : accepts d (.record vs)

end Data

def Members (ds : List Data) (vs : List Value) :=
  vs.length = ds.length ∧ ∀ p ∈ ds.zip vs, p.1.accepts p.2

theorem Members.cons : Members (k::ks) (v::vs) ↔ k.accepts v ∧ Members ks vs := by
  simp [Members,List.forall_mem_cons,and_left_comm]

theorem Data.accepts_parts (shape : d.parts = some ds) :
    Data.accepts d v ↔ ∃ xs, v = .record xs ∧ Members ds xs := by
  constructor
  · intro held
    cases held with
    | scalar | atom | tag => contradiction
    | fields ps size each =>
      cases Option.some.inj (ps.symm.trans shape)
      exact ⟨_,rfl,size,fun _ pair => each _ _ pair⟩
  · rintro ⟨_,rfl,size,each⟩
    exact .fields shape size (fun _ _ pair => each _ pair)

theorem Data.shape (ok : Data.accepts d v) : v matches .word .. | .octet .. | .fp .. | .record .. := by
  cases ok with
  | @scalar k _ _ => cases k <;> cases v <;> first | rfl | contradiction
  | atom atom => cases atom.carrier <;> rfl
  | fields | tag => rfl

theorem Data.release (ok : Data.accepts d v) : Reference.release v m = m := by
  induction ok generalizing m with
  | @scalar k v _ => cases k <;> cases v <;> first | contradiction | simp [Reference.release]
  | atom atom => cases atom.carrier <;> simp [Reference.release]
  | tag _ _ ih =>
    have payload := ih (m := m)
    rw [Reference.release.eq_def] at payload ⊢
    simp only [List.foldr_cons,payload]
    simp [Reference.release]
  | @fields ds d vs ps size all ih =>
    clear ps all
    rw [Reference.release.eq_def]
    induction vs generalizing ds with
    | nil => rfl
    | cons x xs rest =>
      cases ds with
      | nil => cases size
      | cons k ds =>
        simp only [List.foldr_cons,ih k x (.head _)]
        exact rest (Nat.succ.inj size) (fun d y hit => ih d y (.tail _ hit))

theorem target (via : Bool) (path : List Nat) (h : liveAt s i = .ok (if via then .reference x else x)) :
    readPlace s i ⟨via,path⟩ = readFields x path.reverse := by
  unfold readPlace
  change ((do let v ← liveAt s i; _) >>= _) = _
  cases via <;> simp [h] <;> rfl

theorem Data.collect {types : Nat → Option Data} {xs : List Nat} (valid : xs.mapM types = some ks)
    (read : ∀ i k, types i = some k → ∃ x, liveAt s i = .ok x ∧ k.accepts x) :
    ∃ vs, xs.mapM (liveAt s) = .ok vs ∧ Members ks vs := by
  induction xs generalizing ks with
  | nil => cases valid; exact ⟨[],rfl,by simp [Members]⟩
  | cons i xs ih =>
    simp only [List.mapM_cons,bind,Option.bind] at valid
    split at valid <;> try contradiction
    rename_i k head
    dsimp only at valid
    split at valid <;> try contradiction
    rename_i rest tail
    cases valid
    obtain ⟨x,hx,typed⟩ := read i k head
    obtain ⟨vs,ran,ordered⟩ := ih tail
    exact ⟨x::vs,by simp [List.mapM_cons,hx,ran],Members.cons.mpr ⟨typed,ordered⟩⟩

/-- A projection establishes the carrier of exactly the selected value. -/
def Data.shaped (d : Data) (path : List Nat) (x : Value) :=
  ∃ v, readFields x path = .ok v ∧ d.accepts v

end Entry

abbrev Fields := List (List Nat × Entry.Data)

def Fields.accepts (fields : Fields) (x : Value) : Prop :=
  ∀ path k, fields.lookup path = some k → k.shaped path.reverse x

end Vive.Core.Reference.Interleaving
