-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Layout.Line
import ViveProofs.Parser.Layout.Conditional.Boundary
import ViveProofs.Parser.Layout.Sites
import ViveProofs.Grammar.Identifier

/-! Candidate spans within one line. A recovery starts at the first
    `or return` or `or fail` outside the bound names. Inline conditional exits respect the
    nesting of conditional expressions. -/
namespace ViveProofs.Parser.Layout.Emission
open Vive.Surface
open Vive.Surface.Frame.Logical.Layout (RowKind)
open Vive.Surface.Frame.Logical.Layout.Line

def Has (ts : Array Token) (i : Nat) (w : String) := (ts[i]?.map Token.text) = some w

instance : Decidable (Has ts i w) := by unfold Has; infer_instance

theorem word_iff : word ts i w ↔ Has ts i w := by
  unfold word Has
  cases ts[i]? <;> simp

theorem Has.index (h : Has ts i w) : i < ts.size := by
  by_cases pos : i < ts.size
  · exact pos
  · simp [Has,Array.getElem?_eq_none (Nat.le_of_not_gt pos)] at h

def First (ts : Array Token) (w : String) (i : Nat) :=
  ∃ here : i < ts.size, ts[i].text = w ∧ ∀ j (prior : j < i), (ts[j]'(Nat.lt_trans prior here)).text ≠ w

theorem first_iff {ts : Array Token} : ts.findIdx? (·.text == w) = some i ↔ First ts w i := by
  simp only [Array.findIdx?_eq_some_iff_getElem,First,beq_iff_eq]

def Arrow (ts : Array Token) (kind : RowKind) (i : Nat) :=
  kind ≠ .statement ∧ First ts "=>" i

theorem arrow_iff : arrow ts kind = some i ↔ Arrow ts kind i := by
  cases kind <;> simp [arrow,Arrow,first_iff]

theorem Arrow.index (h : Arrow ts kind i) : i < ts.size := by
  obtain ⟨at_,_⟩ := h.2
  exact at_

def Control (ts : Array Token) :=
  ¬(Has ts 1 "=" ∨ Has ts 1 ":=" ∨ Has ts 1 ":" ∨ Has ts 2 "=") ∧ ts[0]!.text ∈ controls ∧
    ¬(ts[0]!.text = "match" ∧ Has ts 1 "(" ∧ ts[0]!.endColumn = ts[1]!.column) ∧ ts.back!.text ≠ ":"

def ScopedBinding (ts : Array Token) :=
  let i := if Has ts 1 "on" ∧ Has ts 2 "fail" then 3 else 1
  ts.size = i+1 ∧ ¬Has ts i ":" ∨ Has ts (i+1) ":=" ∨ Has ts (i+1) "=" ∨ Has ts (i+1) ":"

theorem usingBlock_iff : usingBlock ts ↔ ScopedBinding ts := by
  simp [usingBlock,usingName,ScopedBinding,word_iff,Bool.eq_false_iff,or_assoc]

def StoredHeader (ts : Array Token) :=
  let i := if Has ts 1 "on" ∧ Has ts 2 "fail" then 3 else 1
  Has ts (i+1) ":" ∧ ts.back!.text ≠ "?" ∧
    (ts.findIdx? (·.text == ":=")).any (fun eq =>
      functionHead ts (eq+1) && !functionBody ts (eq+1)) = true

instance : Decidable (StoredHeader ts) := by unfold StoredHeader; infer_instance

theorem storedHeader_iff : storedHeader ts ↔ StoredHeader ts := by
  simp [storedHeader,StoredHeader,usingName,word_iff,and_assoc]

def ValueAt (ts : Array Token) (i : Nat) :=
  Has ts i "match" ∧ ts[i-1]!.text ∈ ["return","fail","yield",":=","="] ∧
    ¬(Has ts (i+1) "(" ∧ ts[i]!.endColumn = ts[i+1]!.column)

private theorem value_iff : valueSource ts i ↔ ValueAt ts i := by
  cases paren : word ts (i+1) "(" <;> simp [valueSource,ValueAt,← word_iff,paren,and_assoc]

def FirstAt (P : Nat → Prop) (start i : Nat) :=
  start ≤ i ∧ P i ∧ ∀ j, start ≤ j → j < i → ¬P j

private theorem firstIndex_iff (ts : Array Token) {test : Nat → Token → Bool} {P : Nat → Prop}
    (eq : ∀ i (h : i < ts.size), test i ts[i] ↔ P i) (bound : ∀ {i}, P i → i < ts.size) (start i : Nat) :
    firstIndex? ts test start = some i ↔ FirstAt P start i := by
  rw [firstIndex?]
  split
  · split
    · rename_i hit
      have at_ := (eq start (by assumption)).mp hit
      constructor
      · intro h; cases Option.some.inj h; exact ⟨by omega,at_,by intros; omega⟩
      · rintro ⟨lo,_,skip⟩
        by_cases same : start = i
        · rw [same]
        · exact (skip start (by omega) (by omega) at_).elim
    · rename_i no
      have miss := mt (eq start (by assumption)).mpr no
      rw [firstIndex_iff ts eq bound (start+1) i]
      constructor
      · rintro ⟨lo,hit,skip⟩
        refine ⟨by omega,hit,fun j left right => ?_⟩
        by_cases same : j = start
        · simpa only [same] using miss
        · exact skip j (by omega) right
      · rintro ⟨lo,hit,skip⟩
        have neq : start ≠ i := fun same => miss (same ▸ hit)
        exact ⟨by omega,hit,fun j a b => skip j (by omega) b⟩
  · constructor
    · simp
    · rintro ⟨lo,hit,_⟩
      have := bound hit
      omega
termination_by ts.size-start

def FirstValue (ts : Array Token) := FirstAt (ValueAt ts)

theorem valueIndex_iff (ts : Array Token) (start i : Nat) :
    valueIndex? ts start = some i ↔ FirstValue ts start i :=
  firstIndex_iff ts (fun _ _ => value_iff) (fun h => h.1.index) start i

def ValueMatch (ts : Array Token) := ∃ i, FirstValue ts 1 i

theorem valueHeader_iff : valueHeader ts ↔ ValueMatch ts := by
  simp [valueHeader,ValueMatch,Option.isSome_iff_exists,valueIndex_iff]

def Open (ts : Array Token) (deep : Bool) :=
  Control ts ∨
  (deep = true ∧ ValueMatch ts) ∨
  (ts[0]!.text = "scope" ∧ ts.size = 1) ∨
  (deep = true ∧ ts[0]!.text = "edit" ∧ "as" ∈ ts.toList.map Token.text) ∨
  (deep = true ∧ (Has ts 1 ":" ∨ Has ts 1 ":=") ∧ "fn" ∈ ts.toList.map Token.text) ∨
  (deep = true ∧ ts[0]!.text = "using" ∧ ScopedBinding ts) ∨
  (ts[0]!.text = "on" ∧ ts.size = 2 ∧ ts.back!.text = "fail")

private theorem marked (ts : Array Token) (keyword : String) : ts.any (·.text == keyword) ↔ keyword ∈ ts.toList.map Token.text := by
  rw [←Array.any_toList]
  simp only [List.any_eq_true,List.mem_map,beq_iff_eq]

theorem pending_iff : pending ts deep ↔ Open ts deep := by
  have assigned : ts[1]?.any (Vive.Surface.Frame.Logical.Layout.Line.destination ·.text) =
      (word ts 1 "=" || word ts 1 ":=" || word ts 1 ":") := by
    unfold word
    cases ts[1]? <;> rfl
  simp only [Open,Control,pending,assigned,valueHeader_iff,usingBlock_iff,marked,word_iff,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',beq_iff_eq,bne_iff_ne,List.contains_iff_mem,and_assoc,or_assoc]
  simp only [Bool.eq_false_iff,ne_eq,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,word_iff,or_assoc,and_assoc]

def Recovery (ts : Array Token) (opens : Bool) (i : Nat) :=
  opens = false ∧ FirstAt (fun n =>
    Has ts n "or" ∧ (Has ts (n+1) "return" ∨ Has ts (n+1) "fail") ∧ inBindings ts n = false) 0 i

theorem recovery_iff : recovery ts opens = some i ↔ Recovery ts opens i := by
  cases opens <;> simp only [recovery,Recovery, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, ↓reduceIte]
  · refine firstIndex_iff ts ?_ (fun h => h.1.index) 0 i
    intro n h
    cases next : ts[n+1]? <;> simp [refusalExit,exitWord,Has,Array.getElem?_eq_getElem h,next,and_assoc]
  · simp

def exits (deep : Bool) := "then" :: if deep then ["return","fail","yield"] else transfers

def Transfer (ts : Array Token) (opens deep : Bool) (i : Nat) :=
  opens = true ∧ ts[0]!.text = "if" ∧ Conditional.First ts (exits deep) 1 i

theorem transfer_iff : transfer ts opens deep = some i ↔ Transfer ts opens deep i := by
  by_cases ok : opens = true ∧ ts[0]!.text = "if"
  · simp [transfer,Transfer,exits,Conditional.boundary_some,ok.1,ok.2]
  · simp [transfer,Transfer,ok,←and_assoc]

end ViveProofs.Parser.Layout.Emission
