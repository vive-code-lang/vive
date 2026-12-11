-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.ValueRecords
import ViveProofs.Grammar.Lexer.Heads
import ViveProofs.Imports.Closure

/-! Record choices in a mixed file. A record must be used by a
    value declaration or reached through fields of a selected record.
    Explicit layouts and place-only fields still select place syntax. -/
namespace ViveProofs.Grammar.Lexer
open Vive.Surface (Token)
open Vive.Surface.Frame (RecordChoices RecordQuery recordQuery? indexHeads
  recordChoices recordChildren references placeItem hasValueTypes addDataName knownTags?)

private def data (ts : Array Token) := (indexHeads ts).foldl (addDataName ts (hasValueTypes ts)) {}
private def tagSet (ts : Array Token) := Thunk.mk fun _ => knownTags? ts

private def rootsAt (ts : Array Token) (i : Nat) :=
  ((recordQuery? ts (hasValueTypes ts) (Thunk.mk fun _ => data ts) i).map (·.roots ts (tagSet ts))).getD []

private def initial (ts : Array Token) := (indexHeads ts).toList.flatMap (rootsAt ts)

def fieldRows (ts : Array Token) :=
  (indexHeads ts).toList.filterMap (recordChildren ts (data ts) (tagSet ts))

private theorem roots_iff (ts : Array Token) (q : RecordQuery) (n : String) :
    n ∈ q.roots ts (tagSet ts) ↔ QueryUse ts (· = n) q := by
  have match_ : ∀ k, q.names.contains k ↔ q.names.contains k := fun _ => Iff.rfl
  cases owner : q.owner?
  · simp [RecordQuery.roots,owner,references,tagSet,namesUsed_iff ts q.names match_,QueryUse]
  · simp only [RecordQuery.roots,QueryUse,owner,tagSet]
    split
    · rename_i h
      have yes := (usesType_iff ts q.names match_ q.site q.first 0).mp h
      simp only [yes,and_true,List.mem_singleton]
      exact eq_comm
    · rename_i h
      have no := mt (usesType_iff ts q.names match_ q.site q.first 0).mpr h
      simp only [no,and_false,List.not_mem_nil]

private theorem rootsAt_iff : n ∈ rootsAt ts i ↔ ValueUse ts i (· = n) := by
  unfold rootsAt data
  rw [←query_iff (indexHeads_exact ts) i (· = n)]
  cases recordQuery? ts (hasValueTypes ts) _ i <;> simp [roots_iff]

private theorem initial_iff : n ∈ initial ts ↔ ∃ i, Head ts i ∧ ValueUse ts i (· = n) := by
  simp [initial,List.mem_flatMap,rootsAt_iff,indexHeads_exact ts _]

private def typeNames (ts : Array Token) := Thunk.mk fun _ => Vive.Surface.Frame.typeNames ts (indexHeads ts)

private theorem choices (ts : Array Token) :
    recordChoices ts = ⟨hasValueTypes ts,Vive.Source.Reachable.visit (.ofList (fieldRows ts)) {} (initial ts),typeNames ts⟩ := by
  simp only [recordChoices,(indexHeads_exact ts).types,Thunk.get]
  change (if (initial ts).isEmpty then ({nominal := hasValueTypes ts,types := typeNames ts} : RecordChoices)
    else ⟨hasValueTypes ts,Vive.Source.Reachable.visit (.ofList (fieldRows ts)) {} (initial ts),typeNames ts⟩) = _
  cases eq : initial ts with
  | nil => simp [Vive.Source.Reachable.visit]
  | cons root rest => rfl

theorem choices_iff : n ∈ (recordChoices ts).values ↔
    ∃ root, (∃ i, Head ts i ∧ ValueUse ts i (· = root)) ∧ Imports.Path (.ofList (fieldRows ts)) root n := by
  rw [choices,Imports.visit_iff]
  simp only [initial_iff]

def FieldReference (ts : Array Token) (owner child : String) :=
  ∃ start, Head ts start ∧
    let i := keywordAt ts start
    spelling ts i = "record" ∧ spelling ts (i+1) = owner ∧
      TypeUse ts (fun n => RecordLabel ts n ∧ n = child) .field (i+2) 0

private theorem child_at (ts : Array Token) (start : Nat) (owner child : String) :
    (∃ xs, recordChildren ts (data ts) (tagSet ts) start = some (owner,xs) ∧ child ∈ xs) ↔
      spelling ts (keywordAt ts start) = "record" ∧ spelling ts (keywordAt ts start+1) = owner ∧
        TypeUse ts (fun n => RecordLabel ts n ∧ n = child) .field (keywordAt ts start+2) 0 := by
  have look (i) : (ts[i]?.map (·.text)).getD "" = spelling ts i := rfl
  have fields := namesUsed_iff ts _ (recordNames_iff (indexHeads_exact ts)) .field (keywordAt ts start+2) 0 child
  unfold recordChildren
  simp only [head_eq,←spelling_bang,look]
  by_cases record : spelling ts (keywordAt ts start) = "record" <;>
    simp [record,guard,failure,references,data,tagSet,fields,and_assoc]

private theorem fields_iff' :
    (∃ xs, (owner,xs) ∈ fieldRows ts ∧ child ∈ xs) ↔ FieldReference ts owner child := by
  constructor
  · rintro ⟨xs,hit,mem⟩
    obtain ⟨i,pos,eq⟩ := List.mem_filterMap.mp hit
    exact ⟨i,(indexHeads_exact ts i).mp (Array.mem_toList.mp pos),(child_at ts i owner child).mp ⟨xs,eq,mem⟩⟩
  · rintro ⟨i,pos,ref⟩
    obtain ⟨xs,eq,mem⟩ := (child_at ts i owner child).mpr ref
    exact ⟨xs,List.mem_filterMap.mpr ⟨i,Array.mem_toList.mpr ((indexHeads_exact ts i).mpr pos),eq⟩,mem⟩

def DistinctRecords (ts : Array Token) := ((fieldRows ts).map Prod.fst).Nodup

theorem field_reference_iff (distinct : DistinctRecords ts) :
    child ∈ (Std.HashMap.ofList (fieldRows ts)).getD owner [] ↔ FieldReference ts owner child := by
  have pairs : (fieldRows ts).Pairwise (fun a b => (a.1 == b.1) = false) := by
    simpa [DistinctRecords,List.Nodup,List.pairwise_map] using distinct
  rw [←fields_iff']
  constructor
  · intro hit
    by_cases known : owner ∈ (fieldRows ts).map Prod.fst
    · obtain ⟨⟨label,xs⟩,mem,rfl⟩ := List.mem_map.mp known
      rw [Std.HashMap.getD_ofList_of_mem (by simp) pairs mem] at hit
      exact ⟨xs,mem,hit⟩
    · rw [Std.HashMap.getD_ofList_of_contains_eq_false (by simpa using known)] at hit
      cases hit
  · rintro ⟨xs,mem,hit⟩
    rwa [Std.HashMap.getD_ofList_of_mem (by simp) pairs mem]

inductive NeededRecord (ts : Array Token) : String → Prop
  | direct (head : Head ts i) (use : ValueUse ts i (· = n)) : NeededRecord ts n
  | field (parent : NeededRecord ts owner) (link : FieldReference ts owner child) : NeededRecord ts child

/-- With distinct declaration names, selection is the least set
    containing the value uses and closed under field references. -/
theorem needed_iff (distinct : DistinctRecords ts) : (recordChoices ts).values.contains n ↔ NeededRecord ts n := by
  rw [←Std.HashSet.mem_iff_contains,choices_iff]
  constructor
  · rintro ⟨r,⟨i,head,use⟩,path⟩
    induction path with
    | here => exact .direct head use
    | edge _ link ih => exact ih.field ((field_reference_iff distinct).mp link)
  · intro need
    induction need with
    | direct head use => exact ⟨_,⟨_,head,use⟩,.here⟩
    | field parent link ih =>
      obtain ⟨root,head,path⟩ := ih
      exact ⟨root,head,path.edge ((field_reference_iff distinct).mpr link)⟩

def MixedPlace (ts : Array Token) (i : Nat) (policy : RecordChoices) :=
  let j := keywordAt ts i
  if spelling ts j = "record" ∧ spelling ts (j+2) = "{" then
    let chosen := policy.values.contains (spelling ts (j+1))
    (Place ts i (policy.nominal || chosen) fun n =>
      CoreType n ∧ (n ∉ ["bool","Bool","word"] ++ Surface.Intrinsic.widths ∨ ¬chosen)) ∧
      ¬Vive.Surface.Frame.publicProduct ts policy.types i
  else Place ts i

theorem placeItem_iff (ts : Array Token) (i : Nat) (p : Thunk RecordChoices) :
    placeItem ts i p ↔ MixedPlace ts i p.get := by
  have brace (j) : ts[j]?.any (·.text == "{") ↔ spelling ts j = "{" := by
    unfold spelling
    cases ts[j]? <;> simp
  simp only [placeItem,MixedPlace,head_eq,←spelling_bang,Bool.and_eq_true,beq_iff_eq,brace]
  split
  · rw [Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true]
    refine and_congr_left fun _ => ?_
    apply placeHead_iff
    intro n
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',←Bool.not_eq_true,
      reserved_iff,Vive.Surface.Frame.sharedField,Vive.Surface.Intrinsic.boolean,beq_iff_eq,Surface.Intrinsic.integer_name]
    simp [or_assoc,or_comm,or_left_comm]
  · exact placeDeclaration_iff ts i true

end ViveProofs.Grammar.Lexer
