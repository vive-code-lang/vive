-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.KeySources.Blocks

/-! Direct key synthesis uses concrete calls and a fixed instruction vocabulary. -/
namespace ViveProofs.Diagnostics.KeySources
open Vive.Core

/-- The instruction vocabulary of the three direct generator forms. -/
def vocabulary := ["ref.local","set","call","eq","return","dup","int.bits","xor","mul","value.cmp","select.eq"]

def allowed (words : List String) := vocabulary.contains (words.headD "")

/-- Every generated operation has its canonical PC location, and
    every directly generated call has concrete type arguments. -/
structure Direct (symbol : String) (proc : Proc) : Prop where
  name : proc.name = symbol
  header : proc.location = symbol
  params : proc.params = []
  atPC : ∀ (pc : Nat) l, proc.body[pc]? = some l → ∃ tokens, allowed tokens ∧ l = issue symbol pc tokens

private def valid (bs : List Block) := (bs.flatMap Prod.snd).all allowed

private theorem direct (ok : valid bs) : Direct n (Keys.fromBlocks n src args locals returns bs) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro i row hit
  obtain ⟨words,source,rfl⟩ := atPC hit
  exact ⟨words,List.all_eq_true.mp ok _ (List.mem_of_getElem? source),rfl⟩

theorem owned (k read ty name) : Direct (name k ty) (Keys.owned k read ty name) := by
  unfold Keys.owned
  dsimp only [Id.run,pure,Id.instMonad]
  apply direct
  cases k <;> rfl

theorem integer (k d name) : Direct (name k (.integer d)) (Keys.integerTraversal k d name) := by
  unfold Keys.integerTraversal
  dsimp only [Id.run,pure,Id.instMonad]
  apply direct
  cases d.rep.signed <;> cases k <;> rfl

private theorem many (xs : List α) (f : α → List (List String)) (one : ∀ x, (f x).all allowed) :
    (xs.flatMap f).all allowed := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons,List.all_append,one,ih,Bool.and_self]

private theorem record_body (good : first.all allowed) (xs : List α) (f : α → List (List String))
    (each : ∀ x, (f x).all allowed) :
    valid [("entry", first ++ xs.flatMap f),("done",[["return","ok"]])] := by
  have rest := many xs f each
  simp only [valid,List.flatMap_cons,List.flatMap_nil,List.all_append,good,rest,Bool.true_and]
  rfl

theorem record (k r ts name) : Direct (name k (.named r.name ts)) (Keys.recordTraversal k r ts name) := by
  unfold Keys.recordTraversal
  dsimp only [Id.run,pure,Id.instMonad]
  apply direct
  cases (k == .foldRef) <;> exact record_body rfl _ _ (fun _ => rfl)

theorem Direct.location {i : Nat} (d : Direct sym out) (hit : out.body[i]? = some line) :
    line.location = s!"{sym}:{i + 1}" := by
  obtain ⟨_,_,rfl⟩ := d.atPC _ _ hit
  rfl

theorem Direct.call {i : Nat} (d : Direct sym out) (hit : out.body[i]? = some line)
    (call : line.words.head? = some "call") : line.resolvedCall = some [] := by
  obtain ⟨tokens,_,rfl⟩ := d.atPC _ _ hit
  change tokens.head? = some "call" at call
  simp [issue,call]

theorem Direct.noFault {i : Nat} (d : Direct sym out) (hit : out.body[i]? = some line) : line.words ≠ ["fault"] := by
  obtain ⟨tokens,ok,rfl⟩ := d.atPC _ _ hit
  intro e
  change tokens = ["fault"] at e
  rw [e] at ok
  contradiction

end ViveProofs.Diagnostics.KeySources
