-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.ModuleGraph.Traversal
import ViveProofs.Parser.Declarations.Module

/-! An opened document is an exact text in the capture. Parsing uses
    the import spelling as its label and the resolved file as its
    origin. A new name must agree with the import's declared target. -/
namespace ViveProofs.Parser.Capture
open Vive.Surface (ImportDecl UnitSource ModuleCapture ParsedModule Site readGraphUnit)
open Vive.Surface.ModuleGraph.Traversal (Step child children refError Document ReadState captured dependencies readUnit)
open Declarations (Claims Fresh except_bind_ok)
open Std (HashSet)

def qualifiers (xs : List ImportDecl) := xs.map (·.alias.text)

def Unique (xs : Array ImportDecl) := (qualifiers xs.toList).Nodup

def scheduled (label : String) (xs : Array ImportDecl) := xs.toList.map (child label)

private abbrev Queue := MProd (List Step) (HashSet String)

private def push (label : String) (dep : ImportDecl) (r : Queue) : Except String (ForInStep Queue) := do
  if r.snd.contains dep.alias.text then
    throw (refError label dep.alias.toSite "duplicate import qualifier")
  return .yield ⟨child label dep :: r.fst,r.snd.insert dep.alias.text⟩

private theorem push_iff : push label dep ⟨opens,keys⟩ = .ok v ↔
    keys.contains dep.alias.text = false ∧ v = .yield ⟨child label dep :: opens,keys.insert dep.alias.text⟩ := by
  by_cases h : keys.contains dep.alias.text <;>
    simp [push,h,bind,Except.bind,pure,Except.pure,throw,throwThe,eq_comm]

private theorem children_plan (xs : List ImportDecl) :
    forIn xs (⟨opens,keys⟩ : Queue) (push label) = .ok ⟨plan,out⟩ ↔
      Claims keys (qualifiers xs) out ∧ plan = (xs.map (child label)).reverse ++ opens := by
  induction xs generalizing opens keys with
  | nil =>
    simp [pure,Except.pure,qualifiers]
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨.nil,rfl⟩
    · rintro ⟨c,rfl⟩; cases c; simp
  | cons x xs ih =>
    rw [List.forIn_cons,except_bind_ok]
    simp only [push_iff,exists_and_left,and_assoc,exists_eq_left,ih]
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    constructor
    · rintro ⟨ok,rest,plan⟩; exact ⟨.cons ok rest,plan⟩
    · rintro ⟨c,plan⟩
      cases c with | cons ok rest => exact ⟨ok,rest,plan⟩

theorem children_iff : children label imports = .ok plan ↔ Unique imports ∧ scheduled label imports = plan := by
  unfold children
  change (forIn imports (⟨[],∅⟩ : Queue) (push label) >>= fun r => pure r.fst.reverse) = .ok plan ↔ _
  rw [←Array.forIn_toList,except_bind_ok]
  constructor
  · rintro ⟨⟨opens,out⟩,c,res⟩
    obtain ⟨claims,rfl⟩ := (children_plan _).mp c
    exact ⟨claims.fresh.1,by simpa [scheduled,pure,Except.pure] using res⟩
  · rintro ⟨unique_,rfl⟩
    have fresh : Fresh ∅ (qualifiers imports.toList) := ⟨unique_,by simp⟩
    exact ⟨⟨_,_⟩,(children_plan _).mpr ⟨fresh.claims,rfl⟩,by simp [scheduled,pure,Except.pure]⟩

abbrev Documents := Std.HashMap String String

def labels (c : ModuleCapture) : Documents := Std.HashMap.ofList c.logicalFiles.toList

def Matches (expected : Option String) (name : String) := ∀ want, expected = some want → want = name

theorem matches_iff : ¬expected.any (· != name) ↔ Matches expected name := by
  cases expected <;> simp [Matches]

theorem resolve_iff : (captured c docs).resolve fromFile site label = .ok file ↔
    (labels c)[label]?.map (fun path => {path : Vive.Surface.ModuleGraph.ResolvedFile}) = some file := by
  simp only [captured,labels]
  split <;> simp_all [pure,Except.pure,Vive.Surface.failAt]

theorem read_iff : (captured c docs).read fromFile site label path = .ok doc ↔
    docs[path]? = some doc.text ∧ none = doc.original := by
  cases doc
  simp only [captured]
  split <;> simp_all [pure,Except.pure,Vive.Surface.failAt]

def imports (tree : ParsedModule) (companion : Option Vive.Surface.Frame.Pending) :=
  dependencies tree companion.isSome

/-- One newly opened physical file. Each imported qualifier is unique,
    and source-order opens precede the deferred close of this file. -/
inductive Loaded (s : ReadState) (label path text : String) (expected : Option String) : ReadState → Prop
  | parsed (read : readGraphUnit label text path = .ok (tree,frame))
      (matches_ : Matches expected tree.name.text) (fresh : ¬s.byName.contains tree.name.text)
      (unique_ : Unique (imports tree frame)) :
      Loaded s label path text expected (s.publish ⟨path,label,text,tree⟩ frame none (scheduled label (imports tree frame)))

theorem readUnit_iff : readUnit s false label path fromFile site expect ⟨text,none⟩ = .ok end_ ↔
    Loaded s label path text expect end_ := by
  unfold readUnit
  simp only [Bool.false_eq_true,↓reduceIte,pure_bind,except_bind_ok,Prod.exists]
  constructor
  · rintro ⟨tree,frame,read,ok⟩
    split at ok
    · cases ok
    · rename_i compatible
      split at ok
      · cases ok
      · rename_i fresh
        simp only [except_bind_ok,pure,Except.pure,Except.ok.injEq] at ok
        obtain ⟨_,children,rfl⟩ := ok
        obtain ⟨unique_,rfl⟩ := children_iff.mp children
        exact .parsed read (matches_iff.mp compatible) fresh unique_
  · rintro ⟨read,compatible,fresh,unique_⟩
    have names := matches_iff.mpr compatible
    refine ⟨_,_,read,?_⟩
    have h := (children_iff (label := label)).mpr ⟨unique_,rfl⟩
    simp only [imports] at h
    simp [names,fresh,imports,h]
    rfl

end ViveProofs.Parser.Capture
