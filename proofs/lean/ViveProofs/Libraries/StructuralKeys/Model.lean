-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.WordHash
import ViveProofs.Libraries.IndexedSort.Keys.Integer
import ViveProofs.Libraries.IndexedSort.Keys.Slots
import ViveProofs.Libraries.StructuralKeys.Model.Sequences

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

inductive Atom where
  | word
  | octet
  | integer (rep : IntRep)
  deriving DecidableEq, Repr

def Atom.number (a : Atom) (v : Value) : Int :=
  match a with
  | .word | .octet => (Keys.value v).toNat
  | .integer r => r.decode (Keys.value v)

def Atom.bits (a : Atom) (v : Value) : UInt64 :=
  match a with
  | .word | .octet => Keys.value v
  | .integer r => Keys.Integer.bits r v

theorem Atom.bits_eq (a : Atom) (x y : Value) : a.bits x = a.bits y ↔ a.number x = a.number y := by
  cases a with
  | word | octet =>
    simp only [bits,number]
    constructor
    · intro h; rw [h]
    · intro h; apply UInt64.toNat_inj.mp; omega
  | integer r =>
    change Keys.Integer.bits r x = Keys.Integer.bits r y ↔ _
    constructor
    · intro eq
      have same : Keys.Integer.biased r x = Keys.Integer.biased r y := by simp [Keys.Integer.biased,eq]
      have left := Keys.Integer.biased_value r x
      have right := Keys.Integer.biased_value r y
      simp only [same] at left
      change r.decode (Keys.value x) = r.decode (Keys.value y)
      omega
    · intro eq
      exact congrArg intWord eq

def Atom.Ready : Atom → Value → Prop
  | .word,v => ∃ w, v = .word w
  | .octet,v => ∃ w, v = .octet w
  | .integer _,v => Keys.Integer.Plain v

def cells : Value → List UInt64
  | .owner _ xs => xs.toList
  | _ => []

/-- Fields of a concrete nominal product appear in declaration order.
    Each part identifies one original field index and its own key. -/
inductive Plan where
  | atom (a : Atom)
  | owner
  | empty
  | field (idx : Nat) (part rest : Plan)
  deriving DecidableEq, Repr

def Plan.Ready : Plan → Value → Prop
  | .atom a,v => a.Ready v
  | .owner,v => ∃ id xs, v = .owner id xs ∧ xs.size < UInt64.size
  | .empty,_ => True
  | .field i part tail,v => Keys.Present v i ∧ part.Ready (Keys.Field v i) ∧ tail.Ready v

def Plan.order : Plan → Order Value
  | .atom a => Order.integers.on a.number
  | .owner => lex.on cells
  | .empty => .tie
  | .field i part tail => (part.order.on (Keys.Field · i)).join tail.order

/-- Structural equality observes mathematical scalar values, the contents
    of owned sequences and the selected parts of each product. -/
def Plan.same : Plan → Value → Value → Bool
  | .atom a,x,y => a.number x == a.number y
  | .owner,x,y => cells x == cells y
  | .empty,_,_ => true
  | .field i part tail,x,y => part.same (Keys.Field x i) (Keys.Field y i) && tail.same x y

theorem Plan.tied (k : Plan) (x y : Value) : k.same x y ↔ k.order.le x y ∧ k.order.le y x := by
  induction k generalizing x y with
  | atom a =>
    simp only [same,beq_iff_eq]
    change _ ↔ a.number x ≤ a.number y ∧ a.number y ≤ a.number x
    omega
  | owner =>
    simp only [same,beq_iff_eq]
    change _ ↔ precedes (cells x) (cells y) ∧ precedes (cells y) (cells x)
    exact ⟨fun h => by rw [h]; exact ⟨precedes_refl _,precedes_refl _⟩,
      fun ⟨a,b⟩ => precedes_antisymm a b⟩
  | empty => simp [order,Order.tie,same]
  | field i part rest fh rh =>
    simp only [same,Bool.and_eq_true,fh,rh,order,Order.join,Order.on]
    constructor
    · rintro ⟨⟨a,b⟩,c,d⟩
      exact ⟨⟨a,fun _ => c⟩,b,fun _ => d⟩
    · rintro ⟨⟨a,c⟩,b,d⟩
      exact ⟨⟨a,b⟩,c b,d a⟩

theorem Plan.ranked (h : Rank k.order x y r) : r = 1 ↔ Plan.same k x y := by
  rw [Plan.tied,←h.left,←h.right]
  rcases h.values with eq|eq|eq <;> subst r <;> decide

/-- The input to the structural hash. Owners contribute their lengths
    before their words, even for empty sequences. -/
def Plan.stream : Plan → Value → List UInt64
  | .atom a,v => [a.bits v]
  | .owner,v => (cells v).length.toUInt64 :: cells v
  | .empty,_ => []
  | .field i part tail,v => part.stream (Keys.Field v i) ++ tail.stream v

theorem Plan.same_stream (h : Plan.same k x y) : k.stream x = k.stream y := by
  induction k generalizing x y with
  | atom a => simpa only [stream,List.cons.injEq,and_true,Atom.bits_eq,same,beq_iff_eq] using h
  | owner => simp only [same,beq_iff_eq] at h; simp [stream,h]
  | empty => rfl
  | field i p r fh rh =>
    simp only [same,Bool.and_eq_true] at h
    simp only [stream,fh h.1,rh h.2]

def seed : UInt64 := 14695981039346656037
def Fold.factor : UInt64 := 1099511628211
def update (state word : UInt64) := (state ^^^ word) * Fold.factor
def Plan.fold (k : Plan) (x : Value) (state : UInt64) := (k.stream x).foldl update state
def Plan.hash (k : Plan) (x : Value) := Vive.Collections.mixKey (k.fold x seed)

theorem Plan.same_hash (h : Plan.same k x y) : k.hash x = k.hash y := by
  simp only [Plan.hash,Plan.fold,same_stream h]

theorem Plan.Ready.size (h : Plan.Ready .owner x) : (cells x).length < UInt64.size := by
  obtain ⟨_,_,rfl,h⟩ := h
  simpa [cells] using h

private theorem separate {a b l r : List α} (eq : a ++ l = b ++ r) (size : a.length = b.length) :
    a = b ∧ l = r := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at size
    | cons y ys =>
      obtain ⟨rfl,tail⟩ := List.cons.inj eq
      obtain ⟨rfl,rfl⟩ := ih tail (by simpa using size)
      exact ⟨rfl,rfl⟩

/-- For a fixed key type, the stream consumed by one value is
    self-delimiting even when an owner precedes more record fields. -/
theorem Plan.separate (a : k.Ready x) (b : k.Ready y) (eq : k.stream x ++ l = k.stream y ++ r) :
    Plan.same k x y ∧ l = r := by
  induction k generalizing x y l r with
  | atom t =>
    simpa only [stream,List.cons_append,List.nil_append,List.cons.injEq,Atom.bits_eq,same,beq_iff_eq] using eq
  | empty => exact ⟨rfl,eq⟩
  | owner =>
    obtain ⟨len,parts⟩ := List.cons.inj eq
    have left : (cells x).length.toUInt64.toNat = (cells x).length := Nat.mod_eq_of_lt a.size
    have right : (cells y).length.toUInt64.toNat = (cells y).length := Nat.mod_eq_of_lt b.size
    have fit : (cells x).length = (cells y).length := left.symm.trans ((congrArg UInt64.toNat len).trans right)
    obtain ⟨same_,tail⟩ := StructuralKeys.separate parts fit
    exact ⟨by simp [same,same_],tail⟩
  | field i part next ih ih' =>
    simp only [stream,List.append_assoc] at eq
    obtain ⟨head,rest⟩ := ih a.2.1 b.2.1 eq
    obtain ⟨body,tail⟩ := ih' a.2.2 b.2.2 rest
    exact ⟨by simp [same,head,body],tail⟩

theorem Plan.stream_iff (a : k.Ready x) (b : k.Ready y) : k.stream x = k.stream y ↔ Plan.same k x y :=
  ⟨fun h => (Plan.separate a b (congrArg (· ++ []) h)).1, Plan.same_stream⟩

end ViveProofs.Libraries.StructuralKeys
