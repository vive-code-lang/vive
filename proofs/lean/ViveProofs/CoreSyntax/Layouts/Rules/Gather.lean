-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Layouts.Rules.Rows

/-! The declaration catalog takes priority over instruction hints.
    The first hint to an untyped slot wins. Moves and calls produce
    both orientations of an equality; element reads are directed. -/
namespace ViveProofs.CoreSyntax.Layouts.Rules
open Vive.Frontend.Layouts
open Vive.Source (Module)

private theorem put (f : Facts) (j : Job) (k : SlotId) :
    (hint f j)[k]? = f[k]?.or ([j].lookup k) := by
  cases j with
  | mk x ty =>
    by_cases key : x = k
    · subst x
      cases h : f[k]? <;> simp [hint,h,Std.HashMap.contains_eq_isSome_getElem?]
    · have no : (k == x) = false := by simpa using (Ne.symm key)
      unfold hint
      split <;> simp [List.lookup_cons,no,Std.HashMap.getElem?_insert,key]

private theorem put_all (s : Facts) (js : List Job) (k : SlotId) :
    (js.foldl hint s)[k]? = s[k]?.or (js.lookup k) := by
  induction js generalizing s with
  | nil => simp
  | cons j js ih =>
    rw [List.foldl_cons,ih,put,show j::js = [j]++js from rfl,List.lookup_append]
    cases s[k]? <;> rfl

def Edge (g : Links) (x y : SlotId) := y ∈ g[x]?.getD []

private theorem single (a : Links) (j k x y : SlotId) :
    Edge (link a j k) x y ↔ Edge a x y ∨ (x,y) = (j,k) := by
  unfold Edge link
  rw [Std.HashMap.getElem?_alter]
  by_cases yes : x = j
  · subst x
    simp [or_comm]
  · simp [yes,Ne.symm yes]

def Paired (ps : List Pair) (x y : SlotId) := (x,y) ∈ ps ∨ (y,x) ∈ ps

private theorem mirrored (ps : List Pair) (g : Links) (x y : SlotId) :
    Edge (ps.foldl connect g) x y ↔ Edge g x y ∨ Paired ps x y := by
  induction ps generalizing g with
  | nil => simp [Paired]
  | cons p ps ih =>
    cases p
    simp only [List.foldl_cons,ih,connect,single,Paired,List.mem_cons,Prod.mk.injEq]
    simp only [or_assoc,or_comm,or_left_comm,and_comm]

private structure Scanned (c : Catalog) (rs : List Row) (s t : Constraints) : Prop where
  seed : ∀ k, t.initial[k]? = s.initial[k]?.or ((rs.flatMap (Row.hints c)).lookup k)
  get : ∀ x y, Edge t.graph.elements x y ↔ Edge s.graph.elements x y ∨ (x,y) ∈ rs.flatMap (Row.elements c)
  eqv : ∀ x y, Edge t.graph.adjacent x y ↔ Edge s.graph.adjacent x y ∨ Paired (rs.flatMap (Row.pairs c)) x y
  hosts : t.graph.hostNames = s.graph.hostNames

private theorem all (c : Catalog) (rs : List Row) (s : Constraints) : Scanned c rs s (rs.foldl (Row.step c) s) := by
  induction rs generalizing s with
  | nil => constructor <;> simp [Paired]
  | cons r rs ih =>
    rw [List.foldl_cons]
    obtain ⟨seed,get,eqv,keep⟩ := ih (Row.step c s r)
    constructor
    · intro k
      rw [seed,List.flatMap_cons,List.lookup_append]
      simp only [Row.step,Caller.read,put_all,Row.hints]
      cases s.initial[k]? <;> rfl
    · intro x y
      rw [get,List.flatMap_cons,List.mem_append]
      simp only [Row.step,Caller.read,Row.elements]
      cases (r.caller c).element? (arguments r.line) with
      | none => simp
      | some p => cases p; simp only [single,Option.toList_some,List.mem_singleton,or_assoc]
    · intro x y
      rw [eqv,List.flatMap_cons]
      simp only [Row.step,Caller.read,mirrored,Paired,List.mem_append,Row.pairs,or_assoc,or_comm,or_left_comm]
    · exact keep

theorem initial_eq (ms : List Module) (k : SlotId) :
    (constraints ms).initial[k]? = (catalog ms).signatures[k]?.or ((facts ms Row.hints).lookup k) := by
  rw [run]
  exact (all ..).seed k

theorem element_iff (ms : List Module) (x y : SlotId) :
    Edge (constraints ms).graph.elements x y ↔ (x,y) ∈ facts ms Row.elements := by
  rw [run,(all ..).get]
  simp [facts,Edge,init]

theorem adjacent_iff (ms : List Module) (x y : SlotId) :
    Edge (constraints ms).graph.adjacent x y ↔ Paired (facts ms Row.pairs) x y := by
  rw [run,(all ..).eqv]
  simp [facts,Edge,init]

theorem hosts_eq (ms : List Module) : (constraints ms).graph.hostNames = (catalog ms).hostNames := by
  rw [run]
  exact (all ..).hosts

end ViveProofs.CoreSyntax.Layouts.Rules

