-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources.Frames

/-! The open declaration groups determine the qualifier and
    arithmetic policy before the selected header.
    Directive spellings share the physical loader's token readers. -/
namespace ViveProofs.Parser.Layout.Retained
open Vive.Compiler.Correspondence.LogicalSource
open Vive.Source.Rows (Row all topLevel)
open Vive.Source.Bodies (isNamespace isNamespaceEnd namespacePrefix)
open Vive.Source (FileImport fileGroupDirective)
open Vive.Std (Library)
open Vive.Surface.Frame (GroupBoundary RowOrigin arithmeticMode?)
open Vive.Source (ArithmeticMode)
open Vive.Core.Result (bind_ok)

abbrev Modes := ArithmeticMode × List ArithmeticMode

private def modes (s : Scope) : Modes := (s.arithmetic,s.parents.map (·.2.1))

def policy (sites : Array RowOrigin) (s : Modes) (r : Row) : Modes :=
  if topLevel r.slice then
    if isNamespace r.slice then ((GroupBoundary.at sites r.number).mode s.1,s.1 :: s.2)
    else if isNamespaceEnd r.slice then (s.2.headD s.1,s.2.tail)
    else ((arithmeticMode? r.slice).getD s.1,s.2)
  else s

def protocols (file : String) (r : Row) : List Library :=
  if topLevel r.slice && fileGroupDirective r.slice then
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

private def enter (s : String × List String) (r : Row) :
    Option (String × List String) := do
  unless topLevel r.slice do return s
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

private theorem observed (h : Scope.directive env file sites s r = .ok t) :
    modes t = policy sites (modes s) r ∧ enter (names s) r = some (names t) ∧
      t.imports = (protocols file r).reverse ++ s.imports := by
  unfold Scope.directive at h
  by_cases yes : topLevel r.slice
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
      simp only [policy,enter,yes,↓reduceIte,pure_bind]
      by_cases group : isNamespace r.slice
      · simp only [if_pos group] at h ⊢
        obtain ⟨name,ok,done⟩ := bind_ok h
        obtain ⟨_,_,done⟩ := bind_ok done
        cases done
        rw [same file,ok]
        simp [names,modes,Except.toOption]
      · simp only [if_neg group,pure_bind] at h ⊢
        by_cases end_ : isNamespaceEnd r.slice
        · simp only [if_pos end_] at h ⊢
          cases parents : s.parents with
          | nil => rw [parents] at h; cases h
          | cons outer rest =>
            obtain ⟨label,mode,defaults⟩ := outer
            rw [parents] at h
            cases h
            simp [names,modes,parents]
        · simp only [if_neg end_,pure_bind] at h ⊢
          obtain ⟨_,_,done⟩ := bind_ok h
          cases done
          exact ⟨rfl,rfl,rfl⟩
  · simp only [if_neg yes] at h
    cases h
    simp [policy,enter,protocols,yes]

/-- Scope directives occur outside parentheses, catalogs and instruction bodies. -/
def visible : Vive.Source.Rows.Section → List Row → List Row
  | _, [] => []
  | s, r::rs =>
    let (next,use) := s.advance r.slice
    let tail := visible next rs
    if use then r::tail else tail

private theorem directives (rows : List Row) (run : rows.foldlM (Scope.observe env file sites) s = .ok t) :
    let chosen := visible s.section_ rows
    modes t = chosen.foldl (policy sites) (modes s) ∧
      chosen.foldlM enter (names s) = some (names t) ∧
      t.imports = (chosen.flatMap (protocols file)).reverse ++ s.imports := by
  induction rows generalizing s with
  | nil => cases run; exact ⟨rfl,rfl,rfl⟩
  | cons r rs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,one,rest⟩ := bind_ok run
    unfold Scope.observe at one
    rw [visible]
    generalize s.section_.advance r.slice = route at one ⊢
    obtain ⟨next,use⟩ := route
    cases use with
    | false =>
      cases one
      exact ih rest
    | true =>
      obtain ⟨mid,read,done⟩ := bind_ok one
      cases done
      have step := observed read
      obtain ⟨mode,group,libs⟩ := ih rest
      simp only [if_true,List.foldl_cons,List.foldlM_cons,List.flatMap_cons,List.reverse_append,
        List.append_assoc,←step.1,step.2.1,←step.2.2]
      exact ⟨mode,group,libs⟩

def headers (rows : Array Row) := visible .declarations rows.toList

def active? (rows : Array Row) :=
  ((headers rows).foldlM enter ("",[])).map Prod.fst

theorem previous (h : preceding schemas env file sites rows = .ok scope) :
    scope.arithmetic = ((headers rows).foldl (policy sites) (.checked,[])).1 ∧
      active? rows = some scope.qualifier := by
  unfold preceding at h
  obtain ⟨ls,_,h⟩ := bind_ok h
  dsimp only at h
  rw [←Array.foldlM_toList] at h
  exact ⟨congrArg Prod.fst (directives _ h).1,
    congrArg (Option.map Prod.fst) (directives _ h).2.1⟩

private theorem preceding_push (rows : Array Row) (row : Row) :
    preceding schemas env file sites (rows.push row) =
      (preceding schemas env file sites rows >>= fun s => s.observe env file sites row) := by
  unfold preceding
  rw [bind_assoc]
  simp only [Array.foldlM_push]

private theorem scan_push (rows : Array Row) (row : Row) :
    scan schemas env file sites (rows.push row) =
      let (index,prior) := scan schemas env file sites rows
      (index.push (row,prior),prior >>= fun s => s.observe env file sites row) := by
  unfold scan
  rw [Array.push_eq_append,Array.foldl_append]
  rfl

private theorem scan_index (rows : Array Row) :
    let view := scan schemas env file sites rows
    view.1.size = rows.size ∧ view.2 = preceding schemas env file sites rows ∧
      ∀ i, view.1[i]? = rows[i]?.map (fun row => (row,preceding schemas env file sites (rows.extract 0 i))) := by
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
theorem scanned_row_iff : row? (scan schemas env file sites rows).1 line = some (row,prior) ↔
    row? rows line = some row ∧ prior = preceding schemas env file sites (rows.extract 0 (line-1)) := by
  cases line with
  | zero => simp [row?]
  | succ i =>
    simp only [row?,(scan_index rows).2.2 i,Nat.succ_sub_one]
    cases rows[i]? <;> simp [eq_comm]

def prior (text : String) (n : Nat) := (all text).extract 0 (n-1)
def ambient (text : String) (sites : Array RowOrigin) (n : Nat) :=
  ((headers (prior text n)).foldl (policy sites) (.checked,[])).1
def prefixAt? (text : String) (n : Nat) := active? (prior text n)
def prefixAt (_file text : String) (n : Nat) := (prefixAt? text n).getD ""
def imported (file text : String) (n : Nat) := ((headers (prior text n)).flatMap (protocols file)).reverse

theorem preceding_imports (h : preceding schemas env file sites (prior text n) = .ok scope) :
    scope.imports = imported file text n := by
  unfold preceding at h
  obtain ⟨_,_,h⟩ := bind_ok h
  dsimp only at h
  rw [←Array.foldlM_toList] at h
  simpa only [List.append_nil,imported,headers] using (directives _ h).2.2

theorem preceding_prefix (h : preceding schemas env file sites (prior text n) = .ok scope) :
    prefixAt? text n = some scope.qualifier := (previous h).2

theorem preceding_source (h : preceding schemas env file sites (prior text n) = .ok scope) :
    scope.arithmetic = ambient text sites n ∧ scope.qualifier = prefixAt file text n :=
  ⟨(previous h).1,by rw [prefixAt,preceding_prefix h]; rfl⟩

end ViveProofs.Parser.Layout.Retained
