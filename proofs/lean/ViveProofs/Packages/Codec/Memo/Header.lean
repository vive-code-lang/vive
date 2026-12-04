-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Memo.Rows
import ViveProofs.Packages.Codec.Memo.Receipt

namespace ViveProofs.Packages.Codec.Memo
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (Product SavedFrame Previous Member)
open Vive.Compiler.Package.MemoFile (Packet Header Entry Contents packet decode)

def descriptor (h : Header) : String × SavedFrame := (h.1,h.2.1)

def Decodes (s : String) (p : Entry) := (decode s).map descriptor = .ok (p.1,p.2.toSavedFrame)

def Recoverable : Packet → Prop
  | .retained .. => True
  | .fresh h => (decode (toJson h).compress).map descriptor = .ok (descriptor h)

def sameFrame (x y : SavedFrame) : Decidable (x = y) := by
  letI := Text.Json.equal (toJson x) (toJson y)
  apply decidable_of_iff (toJson x = toJson y)
  constructor
  · intro eq
    have got := congrArg (fromJson? (α := SavedFrame)) eq
    rw [Roundtrip.restored,Roundtrip.restored] at got
    exact Except.ok.inj got
  · intro eq;rw [eq]

def accepted {α : Type} [DecidableEq α] (r : Result α) (expected : α) : Decidable (r = .ok expected) := by
  cases r with
  | error _ => exact isFalse (fun bad => by contradiction)
  | ok x => exact decidable_of_iff (x = expected) (by simp)

instance (p : Packet) : Decidable (Recoverable p) := by
  letI : DecidableEq SavedFrame := sameFrame
  cases p with
  | retained => exact isTrue True.intro
  | fresh h => exact accepted ((decode (toJson h).compress).map descriptor) (descriptor h)

private theorem reused {c : Contents} {result : Product} {p : Previous} (old : Coherent c)
    (from_ : Carries c.previous.toList result)
    (mem : (n,p) ∈ result.cache) (yes : n ∈ result.reused) (found : c.encoded[n]? = some (str,info)) :
    Decodes str (n,p) := by
  obtain ⟨before,got,eq⟩ := from_ n p mem yes
  obtain ⟨_,hit,decoded⟩ := old n str info found
  cases Option.some.inj (got.symm.trans hit)
  unfold Decodes
  rw [decoded,eq]
  rfl

def prepare (result : Product) (c : Contents) (inc : Bool) (p : Entry) (m : Member) : Packet :=
  packet (.ofList result.reused) c.encoded inc p.1 p.2 m

variable {result : Product}

/-- The earlier header is already decoded. Only a freshly printed
    header needs its own textual readback witness. -/
theorem restored (old : Coherent c) (from_ : Carries c.previous.toList result)
    (mem : p ∈ result.cache) (valid : Recoverable (prepare result c inc p m)) :
    Decodes (prepare result c inc p m).text p := by
  rcases p with ⟨n,prev⟩
  unfold prepare packet at *
  dsimp only at valid ⊢
  let details := if inc then m.body.bind Vive.Compiler.Package.Body.details? else none
  let prior := if (Std.HashSet.ofList result.reused).contains n then c.encoded[n]? else none
  let same := prior.filter (·.2 == details)
  let value := match same with
    | some (s,_) => Packet.retained s details.isSome
    | none => Packet.fresh (n,prev.toSavedFrame,details)
  change Recoverable value at valid
  change Decodes value.text _
  unfold value at valid ⊢
  cases h : same
  · rw [h] at valid; exact valid
  next q =>
    rcases q with ⟨s,d⟩
    obtain ⟨o,_⟩ := Option.filter_eq_some.mp h
    unfold prior at o
    split at o
    · rename_i known
      exact reused old from_ mem (by simpa [Std.HashSet.contains_ofList] using known) o
    · contradiction

/-- Only an incremental reply can defer a body. The worker has a
    retained header with matching details and no relocated literal. -/
theorem skipped (ok : (prepare result c inc p m).omitBody) :
    inc = true ∧ p.1 ∈ result.reused ∧ ∃ b line details,
      m.body = some b ∧ b.details?.isSome ∧ (b.decl.locals.any (·.byteLiteral.isSome)) = false ∧
      c.encoded[p.1]? = some (line,details) ∧ (details == b.details?) := by
  unfold prepare packet at ok
  dsimp only at ok
  split at ok
  · rename_i line info got
    obtain ⟨earlier,same⟩ := Option.filter_eq_some.mp got
    split at earlier
    · rename_i reused
      change (if inc then m.body.bind Vive.Compiler.Package.Body.details? else none).isSome at ok
      split at ok
      · rename_i yes
        cases h : m.body <;> rw [h] at ok
        · contradiction
        rename_i b
        refine ⟨yes,by simpa [Std.HashSet.contains_ofList] using reused,b,line,info,rfl,ok,?_,earlier,?_⟩
        · change b.details?.isSome at ok
          rcases b with ⟨d,_,_,_,_,_⟩
          unfold Vive.Compiler.Package.Body.details? at ok
          simp only at ok
          cases e : d.locals.any (·.byteLiteral.isSome)
          · rfl
          · rw [e] at ok; contradiction
        · simpa [yes,h] using same
      · contradiction
    · contradiction
  · contradiction

theorem earlier (skip : (prepare result c inc p m).omitBody) :
    ∃ details, c.encoded[p.1]? = some ((prepare result c inc p m).text,details) := by
  unfold prepare packet at *
  dsimp only at skip ⊢
  split
  · rename_i line info got
    obtain ⟨previous,_⟩ := Option.filter_eq_some.mp got
    split at previous
    · exact ⟨info,previous⟩
    · contradiction
  · rename_i got
    rw [got] at skip;contradiction

end ViveProofs.Packages.Codec.Memo
