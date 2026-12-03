-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Forward
import ViveProofs.Effects.Forward

/-! Physical forwarding uses the last local declaration under a key.
    Local entries take precedence over imported signature stubs. -/
namespace ViveProofs.Effects.Package.Physical
open Vive.Surface
open Vive.Surface.Package.Forwarding
open Resolve (Authored Declarations)
open Std (HashMap)

def Target (d : Decl) (k : String) :=
  ∃ f t bs, d.value = .function f ∧ f.body = .forwarding t bs ∧ t.text = k

theorem request_iff : request? d = some (n,k) ↔ d.name.text = n ∧ Target d k := by
  cases val : d.value <;> simp [request?,Target,val]
  rename_i fn
  cases fn
  cases ‹FunctionBody› <;> simp

def input (p : String) (m : ParsedModule) (d : Decl) : Authored := ⟨d,owner p m⟩

def entries (xs : Units) := xs.toList.flatMap fun (file,m) => m.declarations.toList.map (input file m)

theorem entries_iff : a ∈ entries units ↔ ∃ file m, (file,m) ∈ units ∧ ∃ d ∈ m.declarations, input file m d = a := by
  simp [entries]

theorem requests_iff : (n,k) ∈ requests units ↔ ∃ a ∈ entries units, a.decl.name.text = n ∧ Target a.decl k := by
  simp only [requests,Array.mem_flatMap,Array.mem_filterMap,request_iff,entries_iff]
  constructor
  · rintro ⟨⟨p,m⟩,mem,d,decl,eq,target⟩
    exact ⟨input p m d,⟨p,m,mem,d,decl,rfl⟩,eq,target⟩
  · rintro ⟨_,⟨p,m,mem,d,decl,rfl⟩,eq,target⟩
    exact ⟨(p,m),mem,d,decl,eq,target⟩

private def put (table : Declarations) (a : Authored) := table.insert a.decl.name.text a

private theorem flatten (xs : List (String × ParsedModule)) (ds : Declarations) :
    xs.foldl addUnit ds = (xs.flatMap fun (p,m) => m.declarations.toList.map (input p m)).foldl put ds := by
  induction xs generalizing ds with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,List.flatMap_cons,List.foldl_append,←ih,addUnit,←Array.foldl_toList,List.foldl_map]
    rfl

private theorem local_eq (xs : Units) : xs.foldl addUnit {} = (entries xs).foldl put {} := by
  rw [←Array.foldl_toList,flatten]
  rfl

def named (n : String) (a : Authored) := a.decl.name.text == n

private theorem last (xs : List Authored) (ds : Declarations) (n : String) :
    (xs.foldl put ds)[n]? = (xs.reverse.find? (named n)).orElse (fun _ => ds[n]?) := by
  induction xs generalizing ds with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.reverse_cons,List.find?_append]
    cases xs.reverse.find? (named n) <;> simp [put,named,HashMap.getElem?_insert,Option.orElse]
    split <;> simp_all

def local? (units : Units) (n : String) := (entries units).reverse.find? (named n)

theorem local_lookup (units : Units) (n : String) : (units.foldl addUnit {})[n]? = local? units n := by
  rw [local_eq,last]
  unfold local?
  cases (entries units).reverse.find? (named n) <;> simp [Option.orElse]

theorem local_source (hit : local? units n = some a) : a ∈ entries units ∧ a.decl.name.text = n :=
  ⟨List.mem_reverse.mp (List.mem_of_find?_eq_some hit),beq_iff_eq.mp (List.find?_some (p := named n) hit)⟩

theorem local_missing : local? units n = none ↔ ∀ a ∈ entries units, a.decl.name.text ≠ n := by
  simp [local?,named,List.find?_eq_none]

def Unshadowed (units : Units) (d : Decl) := ∀ a ∈ entries units, a.decl.name.text = d.name.text → a.decl = d

theorem selected (mem : (p,m) ∈ units) (decl : d ∈ m.declarations) (single : Unshadowed units d) :
    ∃ a, local? units d.name.text = some a ∧ a.decl = d := by
  cases e : local? units d.name.text with
  | none => exact ((local_missing.mp e) _ (entries_iff.mpr ⟨p,m,mem,d,decl,rfl⟩) rfl).elim
  | some a => exact ⟨a,rfl,single a (local_source e).1 (local_source e).2⟩

end ViveProofs.Effects.Package.Physical
