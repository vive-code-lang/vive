-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Promises
import ViveProofs.Packages.Promises.Numeric
import ViveProofs.Packages.Promises.Frame
import ViveProofs.Packages.Promises.Integer
import ViveProofs.Wire.Object
import ViveProofs.Wire.Decimal

/-! VC-012/020. Field comparisons for a replacement contract. The
    promise may mention a subset of the publicly offered facts. -/
namespace ViveProofs.Packages.Contracts
open Lean Vive.Core Vive.Compiler.Package
open Vive.Surface.Package (jsonPairs)
open Wire.Object (rows)

abbrev Public := Vive.Compiler.Package.Unit

def Fields (j : Json) := ∃ t, j = .obj t

def names (promise : Json) := (rows promise).reverse.map Prod.fst

variable {u : Public} {name key : String} {before after old cur logical expected : Json}

theorem pairs : jsonPairs j = .ok xs ↔ Fields j ∧ xs = (rows j).reverse := by
  cases j <;> simp [Fields,jsonPairs,Json.getObj?,pure,Except.pure,bind,Except.bind,throw,Wire.Object.fold]
  exact eq_comm

theorem fields (h : Wire.Object.Valid j) : Fields j := Wire.Object.obtained h

def items (xs : Array Json) := xs.toList.map Promises.item

def Subset (xs ys : Json) :=
  ∃ a b, xs = .arr a ∧ ys = .arr b ∧ items a ⊆ items b

theorem arrays : Subset (.arr a) (.arr b) ↔ items a ⊆ items b := by simp [Subset]

theorem Subset.trans (h : Subset xs ys) (k : Subset ys zs) : Subset xs zs := by
  obtain ⟨a,b,rfl,rfl,member⟩ := h
  obtain ⟨b',c,eq,rfl,next⟩ := k
  cases eq
  exact arrays.mpr fun _ m => next (member m)

private theorem compareArrays (xs ys : Array Json) (msg : String) :
    Promises.included (.arr xs) (.arr ys) msg = .ok () ↔ items xs ⊆ items ys := by
  let known := Std.HashSet.ofList (items ys)
  let check := fun (x : Json) => if known.contains (Promises.item x) then Except.ok () else .error (msg ++ x.compress)
  have member (x : Json) : check x = .ok () ↔ Promises.item x ∈ items ys := by
    simp [check,known]
  unfold Promises.included
  simp only [Json.getArr?,pure_bind,←Array.forIn_toList]
  let inspect := fun (x : Json) (_ : _root_.Unit) => if known.contains (Promises.item x) then Except.ok (ForInStep.yield ()) else .error (msg ++ x.compress)
  have scan (xs : List Json) : (forIn xs () inspect >>= (fun _ => pure ())) = xs.forM check := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.forIn_cons]
      change _ = (check x >>= fun _ => xs.forM check)
      cases test : known.contains (Promises.item x) <;> simp [inspect,check,test,bind,Except.bind] at *; assumption
  change (forIn xs.toList () inspect >>= (fun _ => pure ())) = .ok () ↔ _
  rw [scan]
  rw [Result.forM_ok_iff]
  simp only [member]
  exact ⟨fun h k m => let ⟨x,got,same⟩ := List.mem_map.mp m; same ▸ h _ got,
    fun sub x m => sub (List.mem_map.mpr ⟨x,m,rfl⟩)⟩

private theorem array_of_get {j : Json} (ok : j.getArr? = .ok a) : j = .arr a := by
  cases j <;> simp_all [Json.getArr?,pure,Except.pure,throw]

theorem included : Promises.included old cur msg = .ok () ↔ Subset old cur := by
  constructor
  · intro h
    obtain ⟨ys,right,more⟩ := Result.bind_ok h
    obtain ⟨xs,left,_⟩ := Result.bind_ok more
    cases array_of_get left
    cases array_of_get right
    exact arrays.mpr ((compareArrays xs ys msg).mp h)
  · rintro ⟨xs,ys,rfl,rfl,has⟩
    exact (compareArrays xs ys msg).mpr has

def Relaxes (old cur : Json) :=
  ∃ a b, old = .arr a ∧ cur = .arr b ∧
    let prior := Promises.IntegerNeed.partition a
    let next := Promises.IntegerNeed.partition b
    Subset next.1 prior.1 ∧ ∀ n ∈ next.2, Integer.Entails prior.2 n

theorem Relaxes.trans (a : Relaxes old mid) (b : Relaxes mid cur) : Relaxes old cur := by
  obtain ⟨x,y,rfl,rfl,first,limits⟩ := a
  obtain ⟨y',z,same,rfl,second,more⟩ := b
  cases same
  exact ⟨x,z,rfl,rfl,second.trans first,fun n hn => Integer.Entails.trans limits (more n hn)⟩

theorem checkNeeds : Promises.checkNeeds old cur msg = .ok () ↔ Relaxes old cur := by
  constructor
  · intro h
    obtain ⟨a,left,h⟩ := Result.bind_ok h
    obtain ⟨b,right,h⟩ := Result.bind_ok h
    obtain ⟨⟨⟩,literal_,limits⟩ := Result.bind_ok h
    exact ⟨a,b,array_of_get left,array_of_get right,included.mp literal_,Integer.checked.mp limits⟩
  · rintro ⟨a,b,rfl,rfl,literal_,limits⟩
    simp only [Promises.checkNeeds,Json.getArr?,pure_bind,included.mpr literal_,Integer.checked.mpr limits]
    rfl

def Domain (old cur : Json) :=
  ∃ a b : Vive.Surface.NumericRequirements, fromJson? old = .ok a ∧ fromJson? cur = .ok b ∧ a.implies b

def Preserves (key : String) (old cur : Json) : Prop := match key with
  | "frame" => Frame.Agree cur old
  | "numeric" => Domain old cur
  | "requires" => Relaxes old cur
  | "ensures" | "readOnly" => Subset old cur
  | _ => Subset cur old

theorem accepts_field : Promises.checkField name key old cur = .ok () ↔ Preserves key old cur := by
  unfold Promises.checkField Preserves
  split <;> simp [Frame.compared,included,checkNeeds,pure,Except.pure,throw]
  unfold Domain
  cases a : fromJson? (α := Vive.Surface.NumericRequirements) old <;>
    cases b : fromJson? (α := Vive.Surface.NumericRequirements) cur <;> simp [a,b,bind,Except.bind]

def Has (j : Json) (k : String) (p : Json → Prop) := ∃ v, j.getObjVal? k = .ok v ∧ p v

def Entry (old cur : Json) :=
  Fields old ∧ ∀ key value, (key,value) ∈ rows old → Has cur key (Preserves key value)

def Contract (expected actual : Json) :=
  Fields expected ∧ ∀ name old, (name,old) ∈ rows expected → Has actual name (Entry old)

private theorem visit (read : String → Json → Result _root_.Unit) :
    (jsonPairs j >>= (fun xs => xs.forM (fun row => read row.1 row.2))) = .ok () ↔
      Fields j ∧ ∀ k v, (k,v) ∈ rows j → read k v = .ok () := by
  constructor
  · intro ok
    obtain ⟨xs,hit,all⟩ := Result.bind_ok ok
    obtain ⟨obj,rfl⟩ := pairs.mp hit
    exact ⟨obj,fun _ _ m => Result.forM_ok_iff.mp all _ (List.mem_reverse.mpr m)⟩
  · rintro ⟨obj,all⟩
    rw [pairs.mpr ⟨obj,rfl⟩]
    exact Result.forM_ok_iff.mpr (fun ⟨k,v⟩ m => all k v (List.mem_reverse.mp m))

theorem entry : Promises.checkEntry name old cur = .ok () ↔ Entry old cur := by
  let read := fun k v => do
    let .ok value := cur.getObjVal? k | throw s!"{name}.{k} is unknown"
    Promises.checkField name k v value
  have each (k v) : read k v = .ok () ↔ Has cur k (Preserves k v) := by
    unfold read Has
    cases cur.getObjVal? k <;> simp [accepts_field]
  change (jsonPairs old >>= (fun xs => xs.forM (fun row => read row.1 row.2))) = .ok () ↔ _
  rw [visit]
  simp only [Entry,each]

private theorem reads (actual : Json) (xs : List (String × Json)) :
    (xs.forM (fun row => actual.getObjVal? row.1 >>= Promises.checkEntry row.1 row.2)) = .ok () ↔
      ∀ n v, (n,v) ∈ xs → Has actual n (Entry v) := by
  have each (row : String × Json) :
      (actual.getObjVal? row.1 >>= Promises.checkEntry row.1 row.2) = .ok () ↔ Has actual row.1 (Entry row.2) := by
    unfold Has
    cases actual.getObjVal? row.1 <;> simp [bind,Except.bind,entry]
  rw [Result.forM_ok_iff]
  simp only [each]
  exact ⟨fun h n v m => h (n,v) m,fun h ⟨n,v⟩ => h n v⟩

theorem check : Promises.check u logical expected = .ok () ↔
    ∃ actual, Promises.describe u logical (some (names expected)) = .ok actual ∧ Contract expected actual := by
  constructor
  · intro ok
    obtain ⟨xs,promises,more⟩ := Result.bind_ok ok
    obtain ⟨fields,rfl⟩ := pairs.mp promises
    obtain ⟨actual,hit,all⟩ := Result.bind_ok more
    exact ⟨actual,hit,fields,fun _ _ m => (reads _ _).mp all _ _ (List.mem_reverse.mpr m)⟩
  · rintro ⟨actual,hit,obj,all⟩
    unfold names at hit
    unfold Promises.check
    rw [pairs.mpr ⟨obj,rfl⟩]
    simp only [bind,Except.bind,hit]
    exact (reads _ _).mpr (fun _ _ m => all _ _ (List.mem_reverse.mp m))

end ViveProofs.Packages.Contracts
