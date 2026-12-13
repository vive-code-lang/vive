-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources.Frames

/-! The last emitted arithmetic directive and the stack of open
    namespaces determine the settings before the selected header.
    Directive spellings share the physical loader's token readers. -/
namespace ViveProofs.Parser.Layout.Retained
open Vive.Compiler.Correspondence.LogicalSource
open Vive.Source.Rows (Row all)
open Vive.Source.Bodies (isNamespace isNamespaceEnd namespacePrefix)
open Vive.Source.Comments (hidden)
open Vive.Source (FileImport fileGroupDirective)
open Vive.Std (Library)
open Vive.Surface.Frame (arithmeticMode?)
open Vive.Core.Result (bind_ok)

def mode? (mask : Std.HashSet Nat) (r : Row) :=
  if visible mask r then arithmeticMode? r.slice else none

def protocols (file : String) (mask : Std.HashSet Nat) (r : Row) : List Library :=
  if visible mask r && fileGroupDirective r.slice then
    ((FileImport.readRow file r).toOption.map (·.1.toList.filterMap FileImport.protocol?)).getD []
  else []

private theorem collect (items : List FileImport) (libs : List Library) :
    items.foldl (fun ls item => item.protocol?.elim ls (· :: ls)) libs =
      (items.filterMap FileImport.protocol?).reverse ++ libs := by
  induction items generalizing libs with
  | nil => rfl
  | cons item items ih =>
    cases hit : item.protocol? <;> simp [hit,ih,List.append_assoc]

private def names (s : Scope) := (s.qualifier, s.parents.map Prod.fst)

private def enter (mask : Std.HashSet Nat) (s : String × List String) (r : Row) :
    Option (String × List String) := do
  unless visible mask r do return s
  if isNamespace r.slice then
    let name ← (namespacePrefix "" r.number r.slice).toOption
    return (s.1 ++ name, s.1 :: s.2)
  if isNamespaceEnd r.slice then
    let name :: rest := s.2 | none
    return (name, rest)
  return s

private theorem same (file : String) (r : Row) :
    (namespacePrefix "" r.number r.slice).toOption = (namespacePrefix file r.number r.slice).toOption := by
  unfold namespacePrefix
  split <;> (try split) <;> rfl

private theorem observed (h : Scope.observe env file mask s r = .ok t) :
    t.arithmetic = (mode? mask r).getD s.arithmetic ∧ enter mask (names s) r = some (names t) ∧
      t.imports = (protocols file mask r).reverse ++ s.imports := by
  unfold Scope.observe at h
  by_cases yes : visible mask r
  · simp only [yes,↓reduceIte,pure_bind] at h
    obtain ⟨decl,_,h⟩ := bind_ok h
    by_cases directive : fileGroupDirective r.slice
    case' pos =>
      rw [if_pos directive] at h
      obtain ⟨⟨items,skip⟩,read_,h⟩ := bind_ok h
      simp only [protocols,yes,directive,Bool.true_and,if_true,read_,Except.toOption,Option.map_some,
        Option.getD_some]
      simp only [←Array.foldl_toList,collect] at h
    case' neg =>
      simp only [if_neg directive] at h
      simp only [protocols,yes,directive,Bool.true_and,Bool.false_eq_true,if_false,List.reverse_nil,List.nil_append]
    all_goals
      simp only [mode?,enter,yes,↓reduceIte,pure_bind]
      by_cases group : isNamespace r.slice
      · simp only [if_pos group] at h ⊢
        obtain ⟨name,ok,done⟩ := bind_ok h
        cases done
        rw [same file,ok]
        simp [names,Except.toOption]
      · simp only [if_neg group,pure_bind] at h ⊢
        by_cases end_ : isNamespaceEnd r.slice
        · simp only [if_pos end_] at h ⊢
          cases parents : s.parents with
          | nil => rw [parents] at h; cases h
          | cons outer rest =>
            obtain ⟨label,defaults⟩ := outer
            rw [parents] at h
            cases h
            simp [names,parents]
        · simp only [if_neg end_,pure_bind] at h ⊢
          obtain ⟨_,_,done⟩ := bind_ok h
          cases done
          exact ⟨rfl,rfl,rfl⟩
  · simp only [if_neg yes] at h
    cases h
    simp [mode?,enter,protocols,yes]

private theorem last (step : Scope → Row → Except String Scope) (field : Scope → α) (set_ : Row → Option α)
    (effect : ∀ {s r t}, step s r = .ok t → field t = (set_ r).getD (field s))
    (rows : List Row) (ok : rows.foldlM step s = .ok t) :
    field t = (rows.reverse.findSome? set_).getD (field s) := by
  induction rows generalizing s with
  | nil => cases ok; rfl
  | cons r rows ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨state,one,many⟩ := bind_ok ok
    rw [ih many,effect one,List.reverse_cons,List.findSome?_append]
    cases rows.reverse.findSome? set_ <;> cases eq : set_ r <;> simp [List.findSome?,eq]

private theorem nested (rows : List Row) (h : rows.foldlM (Scope.observe env file mask) s = .ok t) :
    rows.foldlM (enter mask) (names s) = some (names t) := by
  induction rows generalizing s with
  | nil => cases h; rfl
  | cons r rows ih =>
    rw [List.foldlM_cons] at h ⊢
    obtain ⟨mid,one,rest⟩ := bind_ok h
    rw [(observed one).2.1]
    exact ih rest

private theorem libraries (rows : List Row) (h : rows.foldlM (Scope.observe env file mask) s = .ok t) :
    t.imports = (rows.flatMap (protocols file mask)).reverse ++ s.imports := by
  induction rows generalizing s with
  | nil => cases h; rfl
  | cons r rows ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨_,one,rest⟩ := bind_ok h
    rw [ih rest,(observed one).2.2,List.flatMap_cons,List.reverse_append,List.append_assoc]

def active? (mask : Std.HashSet Nat) (rows : Array Row) :=
  (rows.toList.foldlM (enter mask) ("",[])).map Prod.fst

theorem previous (h : preceding schemas env file mask rows = .ok scope) :
    scope.arithmetic = (rows.toList.reverse.findSome? (mode? mask)).getD .checked ∧
      active? mask rows = some scope.qualifier := by
  unfold preceding at h
  obtain ⟨ls,_,h⟩ := bind_ok h
  dsimp only at h
  rw [←Array.foldlM_toList] at h
  exact ⟨last (Scope.observe env file mask) Scope.arithmetic (mode? mask) (fun hit => (observed hit).1) _ h,
    congrArg (Option.map Prod.fst) (nested _ h)⟩

private theorem preceding_push (rows : Array Row) (row : Row) :
    preceding schemas env file mask (rows.push row) =
      (preceding schemas env file mask rows >>= fun s => s.observe env file mask row) := by
  unfold preceding
  rw [bind_assoc]
  simp only [Array.foldlM_push]

private theorem scan_push (rows : Array Row) (row : Row) :
    scan schemas env file mask (rows.push row) =
      let (index,prior) := scan schemas env file mask rows
      (index.push (row,prior),prior >>= fun s => s.observe env file mask row) := by
  unfold scan
  rw [Array.push_eq_append,Array.foldl_append]
  rfl

private theorem scan_index (rows : Array Row) :
    let view := scan schemas env file mask rows
    view.1.size = rows.size ∧ view.2 = preceding schemas env file mask rows ∧
      ∀ i, view.1[i]? = rows[i]?.map (fun row => (row,preceding schemas env file mask (rows.extract 0 i))) := by
  dsimp only
  induction n : rows.size generalizing rows with
  | zero => simp [Array.size_eq_zero_iff.mp n,scan]
  | succ k ih =>
    obtain ⟨xs,x,rfl⟩ := Array.exists_push_of_size_eq_add_one n
    have len : xs.size = k := by simpa using n
    obtain ⟨size,last,index⟩ := ih xs len
    subst k
    rw [scan_push,preceding_push]
    dsimp only
    simp only [Array.size_push,size,last,true_and]
    intro i
    rw [Array.getElem?_push,Array.getElem?_push,size]
    by_cases before : i ≤ xs.size
    · rw [Array.extract_push before]
      split <;> simp_all
    · have past : xs[i]? = none := Array.getElem?_eq_none (by omega)
      simp [show i ≠ xs.size by omega,index,past]

/-- Indexed rows recover exactly the prefix fold, including its failures. -/
theorem scanned_row_iff : row? (scan schemas env file mask rows).1 line = some (row,prior) ↔
    row? rows line = some row ∧ prior = preceding schemas env file mask (rows.extract 0 (line-1)) := by
  cases line with
  | zero => simp [row?]
  | succ i =>
    simp only [row?,(scan_index rows).2.2 i,Nat.succ_sub_one]
    cases rows[i]? <;> simp [eq_comm]

def prior (text : String) (n : Nat) := (all text).extract 0 (n-1)
def ambient (text : String) (n : Nat) := ((prior text n).toList.reverse.findSome? (mode? (hidden text))).getD .checked
def prefixAt? (text : String) (n : Nat) := active? (hidden text) (prior text n)
def prefixAt (_file text : String) (n : Nat) := (prefixAt? text n).getD ""
def imported (file text : String) (n : Nat) := ((prior text n).toList.flatMap (protocols file (hidden text))).reverse

theorem preceding_imports (h : preceding schemas env file (hidden text) (prior text n) = .ok scope) :
    scope.imports = imported file text n := by
  unfold preceding at h
  obtain ⟨_,_,h⟩ := bind_ok h
  dsimp only at h
  rw [←Array.foldlM_toList] at h
  simpa only [List.append_nil,imported] using libraries _ h

theorem preceding_prefix (h : preceding schemas env file (hidden text) (prior text n) = .ok scope) :
    prefixAt? text n = some scope.qualifier := (previous h).2

theorem preceding_source (h : preceding schemas env file (hidden text) (prior text n) = .ok scope) :
    scope.arithmetic = ambient text n ∧ scope.qualifier = prefixAt file text n :=
  ⟨(previous h).1,by rw [prefixAt,preceding_prefix h]; rfl⟩

end ViveProofs.Parser.Layout.Retained
