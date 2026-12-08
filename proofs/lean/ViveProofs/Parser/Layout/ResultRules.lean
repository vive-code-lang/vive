-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Terminal
import ViveProofs.Parser.Layout.Calls.Preservation

/-! Each ordinary result row selects a nonempty predicate and payload.
    Normalization emits the same conditional successful exit as its
    explicit spelling. Match labels, interleaved statements and the
    final marker retain their original source sites. -/
namespace ViveProofs.Parser.Layout.ResultRules
open Vive.Surface
open Frame.Logical.ResultRules
open Frame.Logical.Terminal (Arm delimiter? selection? value)
open Static (Traced Origin)

variable {ts : Array Token} {braced : Bool}

def eligible (ts : Array Token) (braced : Bool) (levels : List Nat) (start last : Nat) : Prop :=
  if braced then ts[last]!.text = ";" ∧ ts[start]!.text ≠ "case" else levels.head? ≠ some ts[start]!.column

def position (ts : Array Token) (braced : Bool) (start last : Nat) :=
  if braced then start else Frame.Logical.Calls.inlineStart ts start last

def Chosen (ts : Array Token) (braced : Bool) (levels : List Nat) (i : Nat) (a : Frame.Logical.Terminal.Arm last) :=
  eligible ts braced levels i last ∧ position ts braced i last = a.start ∧
    delimiter? ts a.start last = some a.arrow ∧ (a.start == a.arrow || value ts a.start a.arrow true) = true

theorem rule_iff : rule? ts braced levels i last = some arm ↔ Chosen ts braced levels i arm := by
  cases arm
  cases braced <;>
    simp [rule?,selection?,Chosen,eligible,position,guard,Option.bind_eq_some,Alternative.failure] <;> grind

def spelling (ts : Array Token) (braced : Bool) (a : Frame.Logical.Terminal.Arm last) :=
  let at_ := ts[a.start]!.toSite.token
  (Frame.Logical.ResultRules.predicate ts a).toList ++ (if braced then [at_ "{"] else []) ++
    [ts[a.arrow]!.toSite.token "return"] ++ (ts.extract (a.arrow+1) last).toList ++
    (if braced then [ts[last]!,at_ "}"] else [])

theorem written (a : Frame.Logical.Terminal.Arm last) : (write ts braced a).toList = spelling ts braced a := by
  cases braced <;> simp [write,spelling,List.append_assoc]

inductive Row (ts : Array Token) (braced : Bool) (levels : List Nat) (start last : Nat) :
    Option (Nat × Array Token) → Prop
  | keep (skip : ∀ a : Frame.Logical.Terminal.Arm last, ¬Chosen ts braced levels start a) : Row ts braced levels start last none
  | ruled (a : Frame.Logical.Terminal.Arm last) (yes : Chosen ts braced levels start a) (complete : a.missing? = none)
      (words : span.toList = spelling ts braced a) : Row ts braced levels start last (some (a.start,span))

private theorem absent : rule? ts braced levels start last = none ↔ ∀ a : Frame.Logical.Terminal.Arm last, ¬Chosen ts braced levels start a := by
  simp only [←rule_iff]
  cases rule? ts braced levels start last <;> simp

theorem row_iff : row path ts braced levels start last = .ok picked ↔ Row ts braced levels start last picked := by
  constructor
  · intro read
    unfold row at read
    cases found : rule? ts braced levels start last <;> simp only [found,pure,Except.pure] at read
    · cases read
      exact .keep (absent.mp found)
    · rename_i a
      cases ok : a.missing? <;> simp [ok,failAt,bind,Except.bind] at read
      subst picked
      exact .ruled a (rule_iff.mp found) ok (written a)
  · intro r
    cases r with
    | keep no => simp [row,absent.mpr no,pure,Except.pure]
    | ruled a yes ok words =>
      have eq := Array.toList_inj.mp ((written a).trans words.symm)
      simp [row,rule_iff.mpr yes,ok,eq,pure,Except.pure,bind,Except.bind]

def following (ts : Array Token) (braced : Bool) (i : Nat) := Frame.Logical.ResultRules.next ts braced (stop ts braced i)
def level (ts : Array Token) (braced : Bool) (i : Nat) (stack : List Nat) :=
  if braced then [] else arms ts i (stop ts braced i) stack
abbrev segment (ts : Array Token) (braced : Bool) (i : Nat) (stack : List Nat) :=
  Row ts braced (level ts braced i stack) i (stop ts braced i)
def finish (ts out : Array Token) (copied : Nat) := if copied == 0 then ts else out ++ ts.extract copied ts.size
inductive Walk (ts : Array Token) (braced : Bool) : List Nat → Nat → Nat → Array Token → Array Token → Prop
  | done (last : ts.size ≤ i+1) : Walk ts braced stack i copied out (finish ts out copied)
  | unchanged (live : i+1 < ts.size) (skip : segment ts braced i stack none)
      (rest : Walk ts braced (level ts braced i stack) (following ts braced i) copied out result) :
      Walk ts braced stack i copied out result
  | emit (live : i+1 < ts.size) (rule : segment ts braced i stack (some (head,replaced)))
      (rest : Walk ts braced (level ts braced i stack) (following ts braced i) (following ts braced i)
        (out ++ ts.extract copied head ++ replaced) result) : Walk ts braced stack i copied out result

theorem read (ok : walk path ts braced levels i copied out = .ok result) : Walk ts braced levels i copied out result := by
  rw [walk] at ok
  split at ok
  · rename_i live
    have progress : i < following ts braced i := advances ts braced i live
    cases selected : row path ts braced (level ts braced i levels) i (stop ts braced i) with
    | error msg => simp only [level] at selected; simp [selected,bind,Except.bind] at ok
    | ok picked =>
      have r := row_iff.mp selected
      simp only [level] at selected
      simp only [selected,bind,Except.bind] at ok
      cases picked with
      | none => exact .unchanged live r (read ok)
      | some pair =>
        obtain ⟨head,replaced⟩ := pair
        exact .emit live r (read ok)
  · cases ok
    exact .done (by omega)
termination_by ts.size-i
decreasing_by all_goals omega

theorem Walk.read (r : Walk ts braced stack i copied out result) : walk path ts braced stack i copied out = .ok result := by
  induction r with
  | done last =>
    rw [walk]
    simp [Nat.not_lt.mpr last,finish,pure,Except.pure]
  | unchanged live skip _ ih =>
    have no := (row_iff (path:=path)).mpr skip
    unfold level at no
    rw [walk,dif_pos live]
    simpa only [no,bind,Except.bind,following,level] using ih
  | emit live rule _ ih =>
    have yes := (row_iff (path:=path)).mpr rule
    unfold level at yes
    rw [walk,dif_pos live]
    simpa only [yes,bind,Except.bind,following,level] using ih

def Expansion (ts : Array Token) (braced : Bool) (result : Array Token) :=
  if ts.any (·.text == "=>") then Walk ts braced [] 0 0 #[] result else result = ts

theorem expansion : expand path ts braced = .ok out ↔ Expansion ts braced out := by
  unfold expand Expansion
  split
  · exact ⟨read,Walk.read⟩
  · simp [eq_comm]

private theorem bound (h : i+1 < ts.size) : stop ts braced i < ts.size := by
  have le (accept : Nat → Bool) (j : Nat) (before : j ≤ ts.size-1) :=
    ((Calls.through_iff (take:=accept) before).mp rfl).bound
  unfold stop
  split
  · exact Nat.lt_of_le_of_lt (le _ i (by omega)) (by omega)
  · exact Nat.lt_of_le_of_lt (le _ (i+1) (by omega)) (by omega)

private theorem nested (h : i+1 < ts.size) : following ts braced i < ts.size := by
  unfold following Frame.Logical.ResultRules.next
  have := bound (braced:=braced) h
  split <;> omega

private theorem kept {i : Nat} (h : i < ts.size) : Origin ts.toList ts[i]! :=
  ⟨ts[i]!,by rw [Array.mem_toList_iff,getElem!_pos ts i h];exact Array.getElem_mem h,.refl⟩

private theorem predicate_sites (a : Frame.Logical.Terminal.Arm last) (h : last < ts.size) :
    Traced ts.toList (Frame.Logical.ResultRules.predicate ts a).toList := by
  have h₁ : a.start < ts.size := by have := a.inside; omega
  have h₂ : a.arrow < ts.size := by have := a.inside; omega
  let raw := #[ts[a.start]!.toSite.token "if"] ++ ts.extract a.start a.arrow
  let src := raw.push (ts[a.arrow]!.toSite.token "<eof>")
  have authored : Traced ts.toList raw.toList := by
    rw [Array.toList_append]
    exact Traced.cons (Terminal.synthetic h₁) Terminal.entire
  have marked : Traced ts.toList src.toList := by
    rw [Array.push_toList]
    exact authored.append (Traced.cons (Terminal.synthetic h₂) (by simp [Traced]))
  unfold Frame.Logical.ResultRules.predicate
  dsimp only
  split
  · have all := marked.trans (Calls.locations src)
    intro t mem
    obtain ⟨k,hk,rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp mem)
    rw [Array.getElem_pop]
    exact all _ (Array.mem_toList_iff.mpr (Array.getElem_mem _))
  · exact authored

private theorem printable (a : Frame.Logical.Terminal.Arm last) (h : last < ts.size) : Traced ts.toList (spelling ts braced a) := by
  have h₁ : a.start < ts.size := by have := a.inside; omega
  have h₂ : a.arrow < ts.size := by have := a.inside; omega
  have m (i) (h : i < ts.size) (w) : Traced ts.toList [ts[i]!.toSite.token w] :=
    Traced.cons (Terminal.synthetic h) (by simp [Traced])
  have punctuation : Traced ts.toList (if braced then [ts[a.start]!.toSite.token "{"] else []) := by
    split
    · exact m _ h₁ _
    · simp [Traced]
  have end_ : Traced ts.toList (if braced then [ts[last]!,ts[a.start]!.toSite.token "}"] else []) := by
    split
    · exact Traced.cons (kept h) (m _ h₁ _)
    · simp [Traced]
  exact ((((predicate_sites a h).append punctuation).append (m _ h₂ _)).append Terminal.entire).append end_

private theorem Row.sites (h : Row ts braced stack start last (some (head,span))) (fit : last < ts.size) :
    Traced ts.toList span.toList := by
  cases h with
  | ruled a _ _ words => rw [words]; exact printable a fit

private theorem Walk.sites (r : Walk ts braced stack i copied out result)
    (prior : Traced ts.toList out.toList) (fit : copied = 0 ∨ copied < ts.size) :
    Traced ts.toList result.toList ∧ result.back? = ts.back? := by
  induction r with
  | @done i stack copied out last =>
    unfold finish
    split
    · exact ⟨.refl,rfl⟩
    · rename_i part
      have live : copied < ts.size := by simp only [beq_iff_eq] at part; omega
      rw [← Array.getLast?_toList,← Array.getLast?_toList,Array.toList_append]
      constructor
      · exact prior.append Terminal.entire
      · have end_ : (ts.extract copied ts.size).toList = ts.toList.drop copied := by
          simp [List.extract_eq_drop_take]; apply List.take_of_length_le; simp
        rw [end_,List.getLast?_append,List.getLast?_drop,if_neg (by simp; omega)]
        have member : ts[copied]! ∈ ts.toList := by
          rw [Array.mem_toList_iff,getElem!_pos ts copied live]
          exact Array.getElem_mem live
        have ne := List.ne_nil_of_mem member
        have := List.getLast?_isSome.mpr ne
        cases back : ts.toList.getLast? <;> simp_all
  | unchanged _ _ _ ih => exact ih prior fit
  | emit live rule _ ih =>
    apply ih _ (.inr (nested live))
    rw [Array.toList_append,Array.toList_append]
    exact (prior.append Terminal.entire).append (rule.sites (bound live))

theorem Expansion.sites (r : Expansion ts braced out) : Traced ts.toList out.toList ∧ out.back? = ts.back? := by
  unfold Expansion at r
  split at r
  · exact r.sites (by simp [Traced]) (.inl rfl)
  · subst out; exact ⟨.refl,rfl⟩

end ViveProofs.Parser.Layout.ResultRules
