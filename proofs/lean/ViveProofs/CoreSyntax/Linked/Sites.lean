-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Inputs
import Vive.Source.FileNames
import ViveProofs.Text.Prefix
import ViveProofs.Text.Trim

/-! Sparse lexical call origins preserve the ordered source rows. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Core (Line)
open Vive.Frontend (locatedLine)
open Vive.Source (Declaration)

/-- A header's worker grant never substitutes for the declaration's own
    peer authority. The two slots reach the frontend independently. -/
theorem delegate_origin (line : Line) (d : Declaration)
    (latest : d.callSites.back? = some (0,#[some file])) :
    let header := Vive.Frontend.locatedDelegate line d
    header.issuedIn = line.issuedIn ∧ header.issuers[1]?.join = some file := by
  unfold Vive.Frontend.locatedDelegate
  rw [latest]
  exact ⟨rfl,rfl⟩

def locatedRow (path : String) (d : Declaration) (i : Nat) (row : Vive.Source.Line) : Line :=
  {locatedLine path row with issuers := (d.callSites.toList.reverse.lookup i).getD #[]}

private theorem issue (sites : List (Nat × Array (Option String))) (rows : Array Line) (i : Nat) :
    (sites.foldl (fun lines (j,file) => lines.modify j fun l => {l with issuers := file}) rows)[i]? =
      rows[i]?.map (fun l => {l with issuers := (sites.reverse.lookup i).getD l.issuers}) := by
  rw [←List.reverse_reverse sites]
  generalize sites.reverse = ys
  induction ys with
  | nil => simp
  | cons site sites ih =>
    obtain ⟨j,file⟩ := site
    rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,Array.getElem?_modify,ih]
    by_cases hit : i = j
    · simp [hit,Function.comp_def]
    · have ne : (i == j) = false := by simp [hit]
      simp [ne,hit,Ne.symm hit,List.lookup]

/-- Every body row is kept in position. Each issued row carries its ordered grants. -/
def locatedBody (path : String) (d : Declaration) := d.body.mapIdx (locatedRow path d)

@[simp] theorem located_at (path : String) (d : Declaration) (i : Nat) :
    (locatedBody path d)[i]? = d.body[i]?.map (locatedRow path d i) := by
  simp [locatedBody,Array.getElem?_mapIdx]

theorem ordinary_body (path : String) (d : Declaration) (src : Vive.Source.Procedure) :
    (Vive.Frontend.Inputs.ordinary path d src).body = locatedBody path d := by
  apply Array.ext_getElem?
  intro i
  rw [located_at]
  simp only [Vive.Frontend.Inputs.ordinary,←Array.foldl_toList,issue]
  simp [Function.comp_def,locatedLine]
  rfl

open Vive.Source.FileNames in
theorem grants_at (calls : Vive.Surface.Frame.Callables) (targets : List String) (i : Nat) :
    (grants calls targets)[i]?.join =
      targets[i]?.bind (fun n => (privateTarget? calls n).map Prod.snd) := by
  let files := targets.map fun n => (privateTarget? calls n).map Prod.snd
  have at_ : files[i]?.join = targets[i]?.bind (fun n => (privateTarget? calls n).map Prod.snd) := by
    rw [show files = _ from rfl,List.getElem?_map]
    cases targets[i]? <;> rfl
  rw [←at_]
  change (if files.any Option.isSome then files.toArray else #[])[i]?.join = files[i]?.join
  split
  · simp
  · rename_i none_
    cases h : files[i]? <;> simp
    rename_i owner
    cases owner <;> try rfl
    exact (none_ (List.any_eq_true.mpr ⟨_,List.mem_of_getElem? h,rfl⟩)).elim

theorem target_issuer (ln : Line) (i : Nat) : (ln.forTarget i).issuedIn = ln.issuers[i]?.join := by
  unfold Line.issuedIn Line.forTarget
  cases ln.issuers[i]? <;> rfl

end ViveProofs.CoreSyntax.Linked

namespace ViveProofs.CoreSyntax.Linked.GrantRows
open Vive.Source (Line Declaration)
open Vive.Source.FileNames (grants issuedRows)

abbrev Grant := Nat × Array (Option String)

def selected (calls : Vive.Surface.Frame.Callables) (rows : Array Line) (i : Nat) : Option Grant :=
  rows[i]?.bind fun row =>
    let files := grants calls (Vive.Source.Targets.ofInstruction row.content)
    if files.isEmpty then none else some (i,files)

private theorem push (calls : Vive.Surface.Frame.Callables) (rows : Array Line) (i) (h : i < rows.size) (acc : Array Grant) :
    (if (grants calls (Vive.Source.Targets.ofInstruction rows[i].content)).isEmpty then pure (ForInStep.yield acc)
     else pure (ForInStep.yield (acc.push (i,grants calls (Vive.Source.Targets.ofInstruction rows[i].content))))) =
    (pure (ForInStep.yield ((selected calls rows i).elim acc acc.push)) : Id _) := by
  simp only [selected,Array.getElem?_eq_getElem h,Option.bind]
  split <;> rfl

/-- The sparse grant table appends exactly the issued rows in source order. -/
theorem ordered (calls : Vive.Surface.Frame.Callables) (d : Declaration) :
    let rows := if d.words.head? == some "bind" then #[{d.header with content := .text d.words}] else d.body
    (issuedRows calls d).toList = d.callSites.toList ++
      if calls.privateCalls.isEmpty && calls.tables.privateOrigins.isEmpty then []
      else (List.range rows.size).filterMap (selected calls rows) := by
  let rows := if d.words.head? == some "bind" then #[{d.header with content := .text d.words}] else d.body
  unfold issuedRows
  dsimp only
  by_cases empty : calls.privateCalls.isEmpty && calls.tables.privateOrigins.isEmpty
  · simp [empty,Id.run]
  simp only [empty,Bool.false_eq_true,↓reduceIte,Std.Range.forIn'_eq_forIn'_range',List.forIn'_pure_yield_eq_foldl,
    push,Std.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,Id.run,pure_bind]
  let append := fun (acc : Array Grant) i => (selected calls rows i).elim acc acc.push
  change ((List.range' 0 rows.size).attach.foldl (fun acc j => append acc j.1) d.callSites).toList =
    d.callSites.toList ++ (List.range rows.size).filterMap (selected calls rows)
  rw [List.foldl_attach,← List.range_eq_range']
  generalize d.callSites = prev
  generalize List.range rows.size = xs
  induction xs generalizing prev with
  | nil => simp
  | cons i rest ih =>
    rw [List.foldl_cons,ih,List.filterMap_cons]
    cases t : selected calls rows i <;> simp [append,t,Array.push_toList,List.append_assoc]

end ViveProofs.CoreSyntax.Linked.GrantRows

namespace ViveProofs.CoreSyntax.Linked.TargetPositions
open Vive.Source

open Text in
private theorem prefix_ {word key : String} (src : word.data = key.data ++ rest) (next : String) :
    Targets.withName word key next = next ++ word.drop key.length := by
  have tail : word.drop key.length = String.mk rest := by
    apply String.ext
    simp [drop_eq,src,String.length]
  have suffix : Suffix word (width key.toList) (rest ++ []) :=
    ⟨key.data,by rw [List.append_nil,←src],rfl⟩
  have stop : word.endPos = ⟨width key.toList + width rest⟩ := by
    apply String.Pos.ext
    simpa [String.endPos] using suffix.size
  have start : key.endPos = ⟨width key.toList⟩ := rfl
  unfold Targets.withName
  rw [tail,stop,start,suffix.extract]
  by_cases empty : rest = []
  · subst rest; simp
  · have identity : key ++ String.mk rest = word := String.ext src.symm
    by_cases same : next = key <;> simp [beq_iff_eq,Nat.ne_of_gt (width_pos empty),same,identity]

/-- Cutting at the byte width of the worker name retains every character
    starting at the first type argument delimiter. -/
theorem spelling (word next : String) :
    Targets.withName word (Targets.name word) next = next ++ word.drop (Targets.name word).length := by
  apply prefix_ (rest := word.toList.dropWhile (· != '<'))
  simp [Targets.name,Vive.Text.before,Text.takeWhile]

private theorem earlier {k j : Nat} (small : k < j) (later : List.Pairwise (· < ·) (j :: rest)) :
    List.Pairwise (· < ·) (k :: j :: rest) := by
  apply List.pairwise_cons.mpr
  refine ⟨?_,later⟩
  simp only [List.mem_cons,forall_eq_or_imp]
  exact ⟨small,fun i hit => Nat.lt_trans small ((List.pairwise_cons.mp later).1 i hit)⟩

private def pipes (args : List String) (start : Nat) :=
  (args.zipIdx start).filterMap fun (t,i) => if t == "|" then some (i+1) else none

private theorem separators (args : List String) (start : Nat) :
    List.Pairwise (· < ·) (start :: pipes args start) := by
  induction args generalizing start with
  | nil => simp [pipes]
  | cons t args ih =>
    have full := earlier (Nat.lt_succ_self start) (ih (start+1))
    by_cases sep : t = "|"
    · simpa [pipes,sep] using full
    · have shorter : List.Pairwise (· < ·) (start :: pipes args (start+1)) :=
        List.Pairwise.sublist (List.Sublist.cons₂ _ (List.Sublist.cons _ (.refl _))) full
      simpa [pipes,sep] using shorter

private theorem range (n : Nat) : List.Pairwise (· < ·) (0 :: List.range' 3 n) := by
  apply List.pairwise_cons.mpr
  exact ⟨fun i h => by simp at h; omega,List.pairwise_lt_range'⟩

/-- Every target follows the opcode and all earlier targets. -/
theorem ordered (words : List String) : List.Pairwise (· < ·) (0 :: Targets.indices words) := by
  unfold Targets.indices
  split <;> try decide
  · rename_i args
    simpa [pipes] using earlier Nat.zero_lt_one (separators args 1)
  · exact range _
  · exact range _
  · split <;> decide

/-- The cursor agrees with membership and leaves precisely the later targets. -/
theorem advance (ordered : List.Pairwise (· < ·) (k :: is)) :
    let (active,rest) := Targets.consume is (k+1)
    active = is.contains (k+1) ∧ List.Pairwise (· < ·) ((k+1) :: rest) ∧
    ∀ j : Nat, k+1 < j → (j ∈ rest ↔ j ∈ is) := by
  unfold Targets.consume
  cases is with
  | nil => simp
  | cons i is =>
    obtain ⟨lo,rest⟩ := List.pairwise_cons.mp ordered
    have low := lo i (by simp)
    by_cases yes : i = k+1
    · subst i
      dsimp
      simp only [beq_self_eq_true,↓reduceIte]
      exact ⟨by simp,rest,fun j greater => by simp [Nat.ne_of_gt greater]⟩
    · have cursor := earlier (show k+1 < i by omega) rest
      have no : k+1 ∉ i :: is := fun h => Nat.lt_irrefl _ ((List.pairwise_cons.mp cursor).1 _ h)
      dsimp
      simp only [show (i == k+1) = false by simp [yes],Bool.false_eq_true,↓reduceIte]
      exact ⟨by simp [no],cursor,by simp⟩

/-- Project each target in order, including full applications or just names. -/
theorem selected (ws) (project : String → α) :
    let body := (statement ws).2
    Targets.selected ws project = (Targets.indices body).filterMap fun i => body[i]?.map project := by
  unfold Targets.selected
  dsimp only
  split <;> simp_all
  rename_i i h
  cases e : (statement ws).2[i]? <;> simp [List.filterMap_cons,e]

variable [Monad m] [LawfulMonad m]

private theorem one (f : String → m String) :
    Targets.mapApplications.operands f i is acc (x :: xs) = (do
      let (hit,rest) := Targets.consume is i
      let value ← if hit then f x else pure x
      Targets.mapApplications.operands f (i+1) rest (value :: acc) xs) := by
  cases is with
  | nil =>
    simp only [Targets.consume,Bool.false_eq_true,↓reduceIte,pure_bind]
    cases xs <;> rfl
  | cons j js =>
    rw [Targets.mapApplications.operands]
    cases Targets.consume (j :: js) i with | mk hit _ => cases hit <;> simp

private theorem edits (f : String → m String) (args : List String) (acc : List String)
    (order : List.Pairwise (· < ·) (k :: is))
    (known : ∀ j, k < j → (j ∈ is ↔ j ∈ (all : List Nat))) :
    Targets.mapApplications.operands f (k+1) is acc args = (do
      let rest ← (args.zipIdx (k+1)).mapM fun (x,i) => if i ∈ all then f x else pure x
      return acc.reverse ++ rest) := by
  induction args generalizing k is acc with
  | nil => cases is <;> simp [Targets.mapApplications.operands,List.reverseAux_eq]
  | cons x xs ih =>
    rw [one]
    have route := advance order
    generalize Targets.consume is (k+1) = pair at route ⊢
    obtain ⟨hit,rest⟩ := pair
    dsimp only at route ⊢
    have same := fun acc => ih acc route.2.1 (fun j h => (route.2.2 _ h).trans (known j (by omega)))
    by_cases yes : k+1 ∈ all <;> simp [route.1,known _ (Nat.lt_succ_self k),yes,same,bind_assoc]

/-- The lexical mapper resolves only worker operands, in source order,
    with the same effects as traversing the whole row. -/
theorem written (f : String → m String) (src : statement ws = (label,op::args))
    (targets : Targets.indices (op::args) ≠ []) :
    Targets.mapApplications ws f = (do
      let row ← (args.zipIdx 1).mapM fun (x,i) => if i ∈ Targets.indices (op::args) then f x else pure x
      return (label.map (· ++ ":")).toList ++ op :: row) := by
  have mapped := edits f args [] (ordered (op::args)) (fun _ _ => Iff.rfl)
  simp [Targets.mapApplications,src,targets,mapped]

end ViveProofs.CoreSyntax.Linked.TargetPositions
