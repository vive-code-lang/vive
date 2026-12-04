-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Allocation.Exits.Syntax
import ViveProofs.Effects.Package.Transport

/-! The split archive branch preserves both role tags, both ordered
    live lists, and both ordered constructor payloads. On
    reload the success exit precedes the refusal exit. -/
namespace ViveProofs.Effects.Package.Allocation.Exits
open Vive.Surface Vive.Surface.Package
open ViveProofs.Parser.Declarations (Covers)
open Vive.Core.Result (bind_ok)

open Lean (toJson fromJson?)
open ViveProofs.Json (field?)
open ViveProofs.Parser.Declarations (spellings)

def row (e : ExitDecl) : Lean.Json :=
  .arr #[toJson (e.live.map Token.text), toJson e.tag.text, toJson (e.payload.map Token.text)]

def value (xs : Array ExitDecl) : Lean.Json :=
  if xs.isEmpty then .null else Lean.Json.mkObj (xs.toList.map fun e => (e.edge.text,row e))

theorem printed (f : Member) : field? f.api "exits" = some (value f.exits) := by
  unfold Member.api
  rw [Json.get,List.reverse_append,List.lookup_append]
  rfl

theorem tagged (m : Interface) (f : Member) : field? (Transport.tagged m f) "exits" = some (value f.exits) := by
  have obj := (Transport.member f).object
  rw [Transport.tagged,Json.merge_field obj,Json.get_set obj]
  exact printed f

private def next (es : Lean.Json) (edge : String) (xs : Array ExitDecl) : Result (ForInStep (Array ExitDecl)) := do
  let raw ← es.getObjVal? edge
  let #[ls,.str tag,fs] ← raw.getArr? | throw s!"invalid {edge} exit"
  let live ← fromJson? (α := Array String) ls
  let fields ← fromJson? (α := Array String) fs
  return .yield (xs.push ⟨textToken edge,live.map textToken,textToken tag,fields.map textToken⟩)

def decode (es : Lean.Json) := if es != .null then forIn ["ok","err"] #[] (next es) else pure #[]

theorem loaded (ok : memberFrom j = .ok f) (at_ : field? j "exits" = some v) : decode v = .ok f.exits := by
  unfold memberFrom at ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨es,query,ok⟩ := bind_ok ok
  cases Option.some.inj (at_.symm.trans (congrArg Except.toOption query))
  unfold decode
  dsimp only at ok
  split at ok <;> rename_i cond
  · rw [if_pos cond]
    obtain ⟨xs,read,ok⟩ := bind_ok ok
    repeat' first | (cases Except.ok.inj ok; exact read) | obtain ⟨_,_,ok⟩ := bind_ok ok
  · rw [if_neg cond]
    repeat' first | (cases Except.ok.inj ok; rfl) | obtain ⟨_,_,ok⟩ := bind_ok ok

def text (xs : Array Token) := (xs.map Token.text).map textToken

def copy (e : ExitDecl) : ExitDecl := ⟨textToken e.edge.text,text e.live,textToken e.tag.text,text e.payload⟩

theorem names (xs : Array Token) : spellings (text xs) = spellings xs := by
  simp [spellings,text,Function.comp_def,textToken,Site.token]

theorem Describes.copy (h : Describes e edge) : Describes (Exits.copy e) edge := by
  refine ⟨h.1,?_⟩
  simpa only [Exits.copy,Covers,names] using h.2

private theorem next_eq (key : e.edge.text = edge) (pick : field? v edge = some (row e)) :
    next v edge xs = .ok (.yield (xs.push (copy e))) := by
  change (v.getObjVal? edge).toOption = some (row e) at pick
  cases read : v.getObjVal? edge <;> rw [read] at pick
  · cases pick
  cases Option.some.inj pick
  subst edge
  unfold next
  rw [read]
  change (do
    let ls ← fromJson? (α := Array String) (toJson (e.live.map Token.text))
    let fs ← fromJson? (α := Array String) (toJson (e.payload.map Token.text))
    return ForInStep.yield (xs.push ⟨textToken e.edge.text,ls.map textToken,textToken e.tag.text,fs.map textToken⟩)) = _
  simp only [Json.strings]
  rfl

inductive Archived : Array ExitDecl → Array ExitDecl → Prop
  | empty (condition : ¬ (value xs != .null)) : Archived xs #[]
  | pair (yes : Describes a "ok") (no : Describes b "err") (order : xs = #[a,b] ∨ xs = #[b,a]) :
      Archived xs #[copy a,copy b]

theorem Archived.formed (h : Archived xs ys) : Formed ys := by
  cases h with
  | empty => exact .absent
  | pair y n _ => exact .pair y.copy n.copy (.inl rfl)

private theorem two (enable : v != Lean.Json.null) (yes : a.edge.text = "ok") (no : b.edge.text = "err")
    (left : field? v "ok" = some (row a)) (right : field? v "err" = some (row b)) :
    decode v = .ok #[copy a,copy b] := by
  rw [decode,if_pos enable,List.forIn_cons,next_eq yes left]
  change forIn ["err"] #[copy a] (next v) = _
  rw [List.forIn_cons,next_eq no right]
  rfl

private theorem two_value (y : Describes a "ok") (n : Describes b "err") (order : xs = #[a,b] ∨ xs = #[b,a]) (enable : value xs != .null) :
    decode (value xs) = .ok #[copy a,copy b] := by
  rcases order with rfl|rfl <;> apply two enable y.1 n.1
  all_goals simp [value,Json.get,y.1,n.1,List.lookup]

theorem restored (h : Formed xs) (read : decode (value xs) = .ok out) : Archived xs out := by
  by_cases enable : value xs != .null
  case neg =>
    rw [decode,if_neg enable] at read
    cases read;exact .empty enable
  cases h with
  | absent =>
    rw [decode,if_pos enable,List.forIn_cons] at read
    obtain ⟨_,bad,_⟩ := bind_ok read
    cases bad
  | pair y n order =>
    rw [two_value y n order enable] at read
    cases read
    exact .pair y n order

theorem roundtrip {f : Member} (h : Formed f.exits) (read : memberFrom f.api = .ok out) : Archived f.exits out.exits :=
  restored h (loaded read (printed f))

end ViveProofs.Effects.Package.Allocation.Exits
