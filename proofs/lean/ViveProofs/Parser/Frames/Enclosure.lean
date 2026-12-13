-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Sentinel
import ViveProofs.Parser.Headers.Defaults
import Vive.Surface.Frame.Interface

/-! Source grammar for an indented interface, implementation or dynamic
    receiver. The physical first line supplies the declaration header;
    each subsequent token-bearing line supplies members. -/
namespace ViveProofs.Parser.Frames.Indented
open Vive.Surface
open Frame.Interface (indented)
noncomputable section
open Declarations (Terminated)

/-- Insert a delimiter just after the token whose line ends. Its source
location is that token's, even if intervening lines contain only comments. -/
def separator (first : Nat) (previous : Option Token) (item : Token) : List Token := match previous with
  | none => []
  | some prior => if prior.line = item.line then []
                  else [prior.toSite.token (if prior.line = first then "{" else ";")]

def ending (first : Nat) (previous : Option Token) (eof : Token) : List Token :=
  let last := if previous.any (·.line == first) then "{" else ";"
  [eof.toSite.token last,eof.toSite.token "}",eof]

def spelling (first : Nat) (eof : Token) (previous : Option Token) : List Token → List Token
  | [] => ending first previous eof
  | t :: ts => separator first previous t ++ t :: spelling first eof (some t) ts

theorem kept (ts : List Token) : List.Sublist (ts ++ [eof]) (spelling first eof previous ts) := by
  induction ts generalizing previous with
  | nil => simp [spelling,ending]
  | cons t ts ih =>
    exact ((ih (previous := some t)).cons₂ t).trans (List.sublist_append_right ..)

private def appendToken (first : Nat) (acc : Array Token) (t : Token) :=
  ((acc.toList ++ separator first acc.back? t).toArray).push t

private theorem filled (acc : Array Token) (xs : List Token) :
    let a := xs.foldl (appendToken first) acc
    a.toList ++ ending first a.back? eof = acc.toList ++ spelling first eof acc.back? xs := by
  induction xs generalizing acc with
  | nil => rfl
  | cons t ts ih =>
    dsimp only
    rw [List.foldl_cons,ih,spelling]
    simp [appendToken,List.append_assoc]

private theorem gather {ts : Array Token} {f : Token → Array Token → Except String (ForInStep (Array Token))}
    (h : ∀ t a, f t a = pure (.yield (appendToken first a t))) :
    forIn ts #[] f = pure (ts.foldl (appendToken first) #[]) := by
  rw [show f = _ from funext fun t => funext (h t),Array.forIn_pure_yield_eq_foldl]

def cursor (path : String) (first : Nat) (ts : Array Token) : Cursor :=
  {path,tokens := (spelling first ts.back! none ts.toList.dropLast).toArray}

theorem indented_eq (file text first scope) : indented file text first scope = (do
    let path := file.getD "<source>"
    let ts ← lexFrame path text first
    let run := do Frame.Interface.parse file (← Vive.Surface.accept "private") scope <* Vive.Surface.expect "<eof>"
    return (← Pass.finish run (cursor path first ts)).1) := by
  unfold indented
  dsimp only
  apply congrArg (fun f => lexFrame (file.getD "<source>") text first >>= f)
  funext ts
  rw [gather (first := first)]
  · have rows := filled (first := first) (eof := ts.back!) #[] ts.pop.toList
    dsimp only at rows
    simp only [Array.foldl_toList] at rows
    simp only [Array.toList_pop,show (#[] : Array Token).back? = none from rfl,List.nil_append] at rows
    rw [pure_bind]
    simp only [cursor]
    rw [←rows]
    unfold ending
    dsimp only
    split <;> simp [Array.push,List.append_assoc]
  · intro t acc
    simp only [appendToken,separator]
    cases acc.back? with
    | none => simp
    | some prev => by_cases line : prev.line = t.line <;> simp [line,Array.push,List.append_assoc]

private def Clean (xs : List Token) := ∀ t ∈ xs, t.text ≠ "<eof>"

private theorem gap (previous : Option Token) : Clean (separator first previous t) := by
  unfold separator
  cases previous <;> simp only
  · simp [Clean]
  · split
    · simp [Clean]
    · split <;> simp [Clean,Site.token]

private theorem ends (h : Clean raw) : ∃ ts, spelling first eof prev raw = ts ++ [eof] ∧ Clean ts := by
  induction raw generalizing prev with
  | nil =>
    simp only [spelling,ending]
    split
    · exact ⟨[eof.toSite.token "{",eof.toSite.token "}"],rfl,by simp [Clean,Site.token]⟩
    · exact ⟨[eof.toSite.token ";",eof.toSite.token "}"],rfl,by simp [Clean,Site.token]⟩
  | cons t ts ih =>
    obtain ⟨xs,spell,plain⟩ := ih (prev := some t) (fun _ m => h _ (.tail _ m))
    refine ⟨separator first prev t ++ t :: xs,by simp [spelling,spell],?_⟩
    exact List.forall_mem_append.mpr ⟨gap _,List.forall_mem_cons.mpr ⟨h t (.head _),plain⟩⟩

private theorem terminal (h : Clean xs) (last : eof.text = "<eof>") : Terminated (xs ++ [eof]).toArray := by
  refine ⟨by rw [←Array.getLast?_toList]; simp [last],?_⟩
  intro i t hit
  simp only [List.getElem?_toArray] at hit
  have len := (List.getElem?_eq_some_iff.mp hit).1
  simp only [List.size_toArray,List.length_append,List.length_singleton] at len ⊢
  by_cases at_ : i = xs.length
  · subst i
    simp at hit
    simp [←hit,last]
  · have before : i < xs.length := by omega
    have seen : xs[i]? = some t := by simpa [List.getElem?_append,before] using hit
    simp [at_,h _ (List.mem_of_getElem? seen)]

theorem whole (scan : Headers.Scanned path first text ts) :
    ts.toList.Sublist (cursor path first ts).tokens.toList ∧ Terminated (cursor path first ts).tokens := by
  have stream := Grammar.Lexer.Scan.locations scan
  obtain ⟨body,raw,loc⟩ := stream
  have last : ts.back! = (Grammar.Lexer.advance (.atPosition first 1) text.toList).token "<eof>" := by
    rw [Array.back!_eq_back?,←Array.getLast?_toList,raw]
    simp
  have clean : Clean body := fun t mem eq => Grammar.Lexer.Lexeme.not_eof (eq ▸ (loc t mem).form)
  rw [←last] at raw
  simp only [cursor,List.toList_toArray,raw,List.dropLast_concat]
  refine ⟨kept body,?_⟩
  obtain ⟨xs,eq,plain⟩ := ends (first := first) (eof := ts.back!) (prev := none) clean
  rw [eq]
  exact terminal plain (by rw [last]; rfl)
end
end ViveProofs.Parser.Frames.Indented
