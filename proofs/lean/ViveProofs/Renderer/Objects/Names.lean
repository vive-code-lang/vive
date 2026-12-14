-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.ListCounts
import Vive.C.Objects.Headers
import Vive.Core.Native
import ViveProofs.Packages.Symbol.Label
import ViveProofs.CoreSyntax.Header.Symbols

/-! Separate C object layouts use an injective encoding of the
    concrete type. Header guards also identify the declared member
    types and names, which can differ across compilation units. -/
namespace ViveProofs.Renderer.Objects.Names
open Vive.Core Native Vive.C.Objects.Declarations Vive.Identifier

private theorem nat_inj {m n : Nat} (eq : toString m = toString n) : m = n := by
  have same := congrArg String.toNat? eq
  rw [(Wire.Numeral.rendered m).parse,(Wire.Numeral.rendered n).parse] at same
  exact Option.some.inj same

private theorem blocked (s : String) : ¬ valid (component s) := by
  let n := (Wire.Component.payload s.toList).length
  have label := CoreSyntax.Types.Rendering.natural_rendered n
  have eq : (component s).toList = (toString n).toList ++ '_' :: Wire.Component.payload s.toList := Wire.Component.encoded s
  cases list : (toString n).toList with
  | nil => exact (label.present list).elim
  | cons c cs =>
    have d := label.digits c (by rw [list]; exact List.mem_cons_self)
    rw [list] at eq
    have first : (component s).front = c := by
      rw [show component s = String.mk _ from congrArg String.mk eq]
      rfl
    intro v
    have h := ((Grammar.Lexical.name_iff _).mp v).initial
    rw [first] at h
    change 48 ≤ c.toNat ∧ c.toNat ≤ 57 at d
    rcases h with upper | lower | rfl
    · change 65 ≤ c.toNat ∧ c.toNat ≤ 90 at upper
      omega
    · change 97 ≤ c.toNat ∧ c.toNat ≤ 122 at lower
      omega
    · contradiction

private theorem unmarked (h : Naming.linkedLabel s) : Vive.SourceSlots.marked s = false := by
  have first := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  simp [Vive.SourceSlots.marked,first]

theorem publicSpelling_twice (s : String) : Naming.publicSpelling (Naming.publicSpelling s) = s := by
  by_cases flag : Vive.SourceSlots.marked s
  · by_cases id : Naming.linkedLabel (s.drop 2)
    · simp only [Naming.publicSpelling,flag,id,unmarked id,Bool.false_eq_true,↓reduceIte]
      exact ((CoreSyntax.Header.marked s).mp flag).symm
    · simp [Naming.publicSpelling,flag,id]
  · by_cases id : Naming.linkedLabel s
    · simp [Naming.publicSpelling,flag,id,(CoreSyntax.Header.mark s).1,(CoreSyntax.Header.mark s).2]
    · simp [Naming.publicSpelling,flag,id]

private theorem plain (eq : (if valid x then x else component x) = (if valid y then y else component y)) : x = y := by
  by_cases a : valid x <;> by_cases b : valid y <;> simp [a,b] at eq
  · exact eq
  · exact (blocked y (eq ▸ a)).elim
  · exact (blocked x (eq.symm ▸ b)).elim
  · exact Wire.Component.injective.mp eq

theorem exposed (eq : Naming.exposed x = Naming.exposed y) : x = y := by
  have same : Naming.publicSpelling x = Naming.publicSpelling y := plain eq
  simpa only [publicSpelling_twice] using congrArg Naming.publicSpelling same

theorem separate {l u : Layout} (a : l.separate) (b : u.separate) (same : l.typeId t = u.typeId s) : t = s := by
  simp only [Layout.typeId,a,b,↓reduceIte,l.privateIds.property,u.privateIds.property,Wire.Component.injective] at same
  exact Packages.Symbol.Encoding.typeLabel_inj same

open Vive.Analysis.ListCounts in
theorem local_id {l : Layout} (x : t ∈ l.types) (y : s ∈ l.types) (h : l.typeId t = l.typeId s) : t = s := by
  by_cases a : l.separate
  · exact separate a a h
  simp only [Layout.typeId,if_neg a,l.numbers.get.property] at h
  apply Option.some.inj
  rw [←at_index x,←at_index y,nat_inj h]

inductive Declared : Ty → Prop where
  | product : Declared (.named n ts)
  | array : Declared (.array k t)
  | cell : Declared (.cell t)
  | ref : Declared (.ref t)

private inductive Role where | product | cell | ref

private def root : Role → String | .product => "type_" | .cell => "cell_" | .ref => "ref_"

private def region (l : Layout) : Ty → Option Role
  | .cell _ => some .cell
  | .ref _ => some .ref
  | t => if l.isPublicObject t then none else some .product

private def covered (l : Layout) (r : Option Role) (t : Ty) :=
  match r with
  | none => "vv_obj_" ++ Naming.exposed (Naming.typeLabel t)
  | some k => l.namePrefix ++ (root k ++ l.typeId t)

private theorem form {l : Layout} (d : Declared t) : l.ctype t = covered l (region l t) t := by
  by_cases h : l.isPublicObject t <;> cases d <;>
    simp [Layout.ctype,Layout.sharedType?,region,covered,h,root,l.productNames.property,objectName,String.append_assoc]

def Namespace (n : String) := n = "vv_" ∨ ∃ suffix, n = "vv_local_" ++ suffix

private theorem apart (ok : Namespace p) (k : Role) (x y : String) :
    "vv_obj_" ++ x ≠ p ++ (root k ++ y) := by
  intro bad
  have c := congrArg (fun s : String => s.toList[3]?) bad
  rcases ok with rfl|⟨_,rfl⟩ <;> cases k <;> cases c

private theorem cancel {a x y : String} (eq : a ++ x = a ++ y) : x = y := by
  have h : a.toList ++ x.toList = a.toList ++ y.toList := congrArg String.toList eq
  exact congrArg String.mk (List.append_cancel_left h)

private theorem roles {i j : Role} (same : root i ++ x = root j ++ y) : i = j := by
  have c := congrArg (fun s : String => s.toList.head?) same
  cases i <;> cases j <;> first | rfl | cases c

private theorem same_type {l u : Layout} (ns : Namespace l.namePrefix) (names : l.namePrefix = u.namePrefix)
    (dx : Declared t) (dy : Declared s) (ids : l.typeId t = u.typeId s → t = s) (eq : l.ctype t = u.ctype s) : t = s := by
  rw [form dx,form dy] at eq
  cases a : region l t <;> cases b : region u s <;> simp only [a,b,covered,←names] at eq
  · exact Packages.Symbol.Encoding.typeLabel_inj (exposed (cancel eq))
  · exact (apart ns _ _ _ eq).elim
  · exact (apart ns _ _ _ eq.symm).elim
  · have match_ := cancel eq
    rw [roles match_] at match_
    exact ids (cancel match_)

theorem unique {l : Layout} (ns : Namespace l.namePrefix) (dx : Declared t) (dy : Declared s)
    (x : t ∈ l.types) (y : s ∈ l.types) (eq : l.ctype t = l.ctype s) : t = s :=
  same_type ns rfl dx dy (local_id x y) eq

theorem shared {l u : Layout} (ns : Namespace l.namePrefix) (names : l.namePrefix = u.namePrefix)
    (dx : Declared t) (dy : Declared s) (a : l.separate) (b : u.separate) (eq : l.ctype t = u.ctype s) : t = s :=
  same_type ns names dx dy (separate a b) eq

/-- Embedded roots have disjoint private C identifiers. Public C objects intentionally
    use the same typedef spelling when both layouts expose the same concrete type. -/
def scope : Option String → String | none => "vv_" | some s => embeddedPrefix s

theorem namespace_ok (v : Option String) : Namespace (scope v) := by
  cases v with
  | none => left; rfl
  | some s =>
    refine Or.inr ⟨toString s.length ++ "_" ++ s ++ "_",?_⟩
    simp [scope,embeddedPrefix,String.append_assoc]
    rfl

theorem embedded (eq : embeddedPrefix a ++ xs = embeddedPrefix b ++ ys) : a = b := by
  simp only [embeddedPrefix,String.append_assoc] at eq
  have h := congrArg String.toList (cancel eq)
  change Nat.toDigits 10 a.toList.length ++ '_' :: (a.toList ++ ('_' :: xs.toList)) =
    Nat.toDigits 10 b.toList.length ++ '_' :: (b.toList ++ ('_' :: ys.toList)) at h
  exact congrArg String.mk (Wire.Component.counted h).1

private theorem introduced (k : Role) (s x y : String) :
    "vv_" ++ (root k ++ x) ≠ embeddedPrefix s ++ y := by
  intro bad
  have h := congrArg (fun t : String => t.toList[3]?) bad
  cases k <;> cases h

private theorem private_scope (same : scope a ++ (root k ++ x) = scope b ++ (root j ++ y)) : a = b := by
  cases a <;> cases b
  · rfl
  · exact (introduced _ _ _ _ same).elim
  · exact (introduced _ _ _ _ same.symm).elim
  · exact congrArg some (embedded same)

private theorem public_region {l : Layout} (d : Declared t) : region l t = none ↔ l.isPublicObject t := by
  cases d <;> simp [region,Layout.isPublicObject,Ty.isScalar]

theorem across {l u : Layout} (lhs : l.namePrefix = scope a) (rhs : u.namePrefix = scope b)
    (diff : a ≠ b) (dx : Declared t) (dy : Declared s) :
    l.ctype t = u.ctype s ↔ l.isPublicObject t ∧ u.isPublicObject s ∧ t = s := by
  rw [form dx,form dy,←public_region dx,←public_region dy]
  cases region l t <;> cases region u s <;> simp only [covered,lhs,rhs]
  · constructor
    · intro eq
      exact ⟨True.intro,True.intro,Packages.Symbol.Encoding.typeLabel_inj (exposed (cancel eq))⟩
    · rintro ⟨_,_,rfl⟩
      rfl
  · exact iff_of_false (apart (namespace_ok _) _ _ _) (fun h => by cases h.2.1)
  · exact iff_of_false (Ne.symm (apart (namespace_ok _) _ _ _)) (fun h => by cases h.1)
  · exact iff_of_false (fun h => diff (private_scope h)) (fun h => by cases h.1)

private def words : Form → List String
  | .array e n => ["a",e,toString n]
  | .record n fs => "r" :: toString n :: fs.flatMap fun f => [f.type_,"n" ++ f.name]

private theorem appends (out name : String) :
    appendComponent out name = out ++ component name := by
  apply String.ext
  simp [component,appendComponent,ViveProofs.Text.appendPlain,String.append,String.push,List.append_assoc]

private theorem repeated (fs : List Vive.C.Objects.Declarations.Field) (out ty : String) :
    Form.key.loop out ty (component ty) fs =
        (fs.flatMap fun f => [f.type_,"n" ++ f.name]).foldl appendComponent out := by
  induction fs generalizing out ty with
  | nil => rfl
  | cons f fs ih =>
    by_cases ok : f.type_ = ty <;> simp [Form.key.loop,ok,ih,←appends]

private theorem key_words (f : Form) (name : String) : f.key name = Vive.Identifier.sequence (name :: words f) := by
  cases f <;> simp only [Form.key,repeated,words,Vive.Identifier.sequence,List.foldl_cons,List.foldl_nil,appends]
  · rfl
  split <;> simp_all [String.append_assoc] <;> rfl

private theorem members {xs ys : List Vive.C.Objects.Declarations.Field}
    (eq : xs.flatMap (fun f => [f.type_,"n" ++ f.name]) = ys.flatMap (fun f => [f.type_,"n" ++ f.name])) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => cases eq
    | cons y ys =>
      obtain ⟨a,tail⟩ := List.cons.inj eq
      obtain ⟨b,tail⟩ := List.cons.inj tail
      have same := cancel b
      rw [show x = y by cases x; cases y; cases a; cases same; rfl,ih tail]

private theorem form_inj {x y : Form} (eq : words x = words y) : x = y := by
  cases x <;> cases y <;> simp [words] at eq
  · rw [eq.1,nat_inj eq.2]
  · rw [nat_inj eq.1,members eq.2]

theorem guard_iff {x y : Form} : x.key n = y.key m ↔ n = m ∧ x = y := by
  rw [key_words,key_words,Wire.Component.sequence,List.cons.injEq]
  exact and_congr_right fun _ => ⟨form_inj,congrArg words⟩

theorem guarded {x y : Form} (key : x.key n = y.key m) : x.declaration n true = y.declaration m true := by
  obtain ⟨rfl,rfl⟩ := guard_iff.mp key
  rfl

theorem written (x : Written hs d) (y : Written js e) :
    x.body.key = y.body.key ↔ d.name = e.name ∧ d.form = e.form := by rw [x.key,y.key,guard_iff]

end ViveProofs.Renderer.Objects.Names
