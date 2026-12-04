-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Environment.Declarations.Tables

/-! An incoming callable survives declaration registration at every
    name outside the local ground procedures. The other parts of
    environment construction update nominal and layout metadata. -/
namespace ViveProofs.Effects.Environment
open Vive.Surface
open Vive.Core.Result (bind_ok)
open Std (HashMap)

abbrev Units := Array (String × ParsedModule)
def Free (n : String) (d : Decl) := ∀ f, d.value = .function f → f.typeParameters = #[] → d.name.text ≠ n

def Unlisted (n : String) (d : Decl) := ∀ f, d.value = .function f → f.typeParameters = #[] → f.result ≠ none → d.name.text ≠ n

theorem Free.unlisted (h : Free n d) : Unlisted n d := fun f fn mono _ => h f fn mono

def Vacant (units : Units) (n : String) := ∀ row ∈ units, ∀ d ∈ row.2.declarations, Unlisted n d

def External (units : Units) (n : String) := ∀ row ∈ units, ∀ d ∈ row.2.declarations, Free n d

theorem declare (env : TypeEnv) (d : Decl) : (Elaboration.Environment.declare env d).signatures = env.signatures := by
  unfold Elaboration.Environment.declare
  split <;> rfl

theorem frame (pass : Elaboration.Environment.admitFrame path env d = .ok out) : out.signatures = env.signatures := by
  unfold Elaboration.Environment.admitFrame at pass
  dsimp only at pass
  repeat' first | (cases Except.ok.inj pass; rfl) | contradiction | obtain ⟨_,_,pass⟩ := bind_ok pass | split at pass

theorem register_unlisted (ok : Elaboration.Environment.register path env d = .ok out) (free : Unlisted n d) :
    out.signatures[n]? = env.signatures[n]? := by
  unfold Elaboration.Environment.register at ok
  cases val : d.value <;> simp only [val] at ok <;> try (cases ok; rfl)
  rename_i fn
  by_cases mono : fn.typeParameters = #[]
  · simp only [mono] at ok
    cases ret : fn.result <;> simp [ret] at ok
    · cases ok; rfl
    have neq := free fn val mono (by simp [ret])
    repeat' first | (cases Except.ok.inj ok; simp [HashMap.getElem?_insert,neq]) | contradiction | obtain ⟨_,_,ok⟩ := bind_ok ok | split at ok
  have ans : (!fn.typeParameters.isEmpty) := by simpa using mono
  rw [if_pos ans] at ok
  cases ok
  rfl

theorem register (ok : Elaboration.Environment.register path env d = .ok out) (free : Free n d) :
    out.signatures[n]? = env.signatures[n]? := register_unlisted ok free.unlisted

private theorem folded {f : α → β → α} {read : α → γ} (all_ : ∀ q x, read (f q x) = read q)
    (xs : Array β) (a : α) : read (xs.foldl f a) = read a := by
  rw [←Array.foldl_toList]
  generalize xs.toList = ys
  induction ys generalizing a with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,ih,all_]

private theorem fold {f : α → β → Except String α} {read : α → γ} {xs : Array β}
    (ok : xs.foldlM f q = .ok t) (same : ∀ x ∈ xs, ∀ a b, f a x = .ok b → read b = read a) : read t = read q := by
  rw [←Array.foldlM_toList] at ok
  simp only [←Array.mem_toList] at same
  generalize xs.toList = ys at ok same
  induction ys generalizing q with
  | nil => cases ok; rfl
  | cons x xs ih =>
    obtain ⟨_,one,more⟩ := bind_ok ok
    exact (ih more (fun v h => same v (.tail _ h))).trans (same x (.head _) _ _ one)

theorem prepare_unlisted (ok : Elaboration.Environment.prepare env row = .ok out)
    (clear : ∀ d ∈ row.2.declarations, Unlisted k d) : out.signatures[k]? = env.signatures[k]? := by
  obtain ⟨path,u⟩ := row
  obtain ⟨mid,in_,rest⟩ := bind_ok ok
  have before : mid.signatures = env.signatures := fold (read := TypeEnv.signatures) in_ (fun _ _ _ _ => frame)
  rw [←before]
  exact fold (read := fun e : TypeEnv => e.signatures[k]?) rest (fun _ h _ _ pass => register_unlisted pass (clear _ h))

theorem prepare (ok : Elaboration.Environment.prepare env row = .ok out)
    (clear : ∀ d ∈ row.2.declarations, Free k d) : out.signatures[k]? = env.signatures[k]? :=
  prepare_unlisted ok (fun d mem => (clear d mem).unlisted)

theorem layouts (ok : Layout.validate sources env = .ok out) : ∃ ls, out = {env with layouts := ls} := by
  obtain ⟨ls,_,shape⟩ := Declarations.validated ok
  exact ⟨ls,shape⟩

theorem vacant (ok : Elaboration.environment us env = .ok out) (clear : Vacant us n) :
    out.signatures[n]? = env.signatures[n]? := by
  unfold Elaboration.environment at ok
  obtain ⟨mid,handled,final_⟩ := bind_ok ok
  obtain ⟨ls,rfl⟩ := layouts final_
  change mid.signatures[n]? = _
  let ins := fun (e : TypeEnv) (u : String × ParsedModule) => u.2.declarations.foldl Elaboration.Environment.declare e
  have found : (us.foldl ins env).signatures = env.signatures := folded (read := TypeEnv.signatures)
    (f := ins) (fun e u => folded (read := TypeEnv.signatures) declare u.2.declarations e) us env
  rw [←found]
  exact fold (read := fun e : TypeEnv => e.signatures[n]?) handled (fun _ h _ _ pass => prepare_unlisted pass (clear _ h))

theorem external (ok : Elaboration.environment us env = .ok out) (clear : External us n) :
    out.signatures[n]? = env.signatures[n]? :=
  vacant ok (fun u mem d here => (clear u mem d here).unlisted)

end ViveProofs.Effects.Environment
