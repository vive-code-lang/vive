-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives.Support

namespace ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving
open ViveProofs.Concurrency
open ViveProofs.Concurrency.Confluence (job Thread Job)
open ViveProofs.Concurrency.Interference (Move Clean Crosses Commute Flexible Independent Chain Normal)
open Vive.Compiler.Correspondence.Scheduling (phase)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
variable {p : Checked} {cfg : RunOptions} {pol : RunPolicy} {α σ : Type}
variable {F : Family α} [Inhabited α] {g : Poller σ}


/-- End of a finite probe is observable to the checker.
    No successful exploration borrows a default response. -/
def strict (F : Family α) : Poller (List α) := fun leaf args m labels =>
  match labels with
  | [] => .error "no remaining provider choices"
  | a::rest => (F a leaf args m ()).map fun v => (v.1,rest)

theorem strict_select (F : Family α) : Selects F (strict F) := by
  intro leaf args m labels v k hit
  cases labels with
  | nil => contradiction
  | cons a rest => exact ⟨a,(reading (s := a::rest)).mp hit |>.1⟩

theorem Valid.strict_service (ok : Valid F p names) : Supplies p names (driver (strict F)) (strict F) :=
  service_of (g := strict F) (F := F) (strict_select F) ok.members

def Agrees : List α → List α → Prop
  | [],_ => True
  | a::xs,ys => a = ys.headD default ∧ Agrees xs ys.tail

private theorem take_response (eq : Agrees xs ys) (one : strict F key args m xs = .ok (v,next_)) :
    ∃ rest, tape F key args m ys = .ok (v,rest) ∧ Agrees next_ rest := by
  cases xs with
  | nil => contradiction
  | cons a ts =>
    obtain ⟨rfl,tail⟩ := eq
    obtain ⟨go,rfl⟩ := (reading (s := ys.headD default :: ts)).mp one
    exact ⟨ys.tail,reading.mpr ⟨go,rfl⟩,tail⟩

private theorem receives (r : ViveProofs.Concurrency.External.Request) (same : Agrees xs ys)
    (reply : r.reply (driver (strict F)) xs = .ok (v,k)) :
    ∃ z, r.reply (host F) ys = .ok (v,z) ∧ Agrees k z := by
  unfold ViveProofs.Concurrency.External.Request.reply host driver at *
  cases key : r.declaration.nativeLeaf <;> simp only [key] at *
  · contradiction
  exact take_response same reply

theorem extends_turn (eq : Agrees xs ys)
    (go : Hosted.step (driver (strict F)) p cfg pol i (w,xs) t vote = .ok (u,x,k)) :
    ∃ z, Hosted.step (host F) p cfg pol i (w,ys) t vote = .ok (u,x,z) ∧ Agrees k z := by
  obtain ⟨⟨_,_,_⟩,look⟩ := ViveProofs.Concurrency.External.probe go
  cases ViveProofs.Concurrency.External.interaction look with
  | local_ result_ =>
    rw [result_] at go
    cases go
    exact ⟨ys,result_ _ _,eq⟩
  | @call _ req cont _ step =>
    rw [step] at go
    cases reply : req.reply (driver (strict F)) xs <;> rw [reply] at go
    · contradiction
    rename_i pair
    obtain ⟨v,b⟩ := pair
    obtain ⟨z,hit,more⟩ := receives req eq reply
    cases go
    exact ⟨z,by rw [step,hit]; rfl,more⟩

theorem extend (eq : Agrees xs ys) (run : Script (driver (strict F)) p cfg pol t (w,xs) b ts u (m,k) r) :
    ∃ next_, Script (host F) p cfg pol t (w,ys) b ts u (m,next_) r := by
  induction ts generalizing t w xs ys b with
  | nil => cases run; exact ⟨ys,.nil⟩
  | cons i ts ih =>
    cases run with
    | @cons _ _ _ _ _ state _ _ _ _ go tail =>
      obtain ⟨world,s⟩ := state
      obtain ⟨_,one,ok⟩ := extends_turn eq go
      obtain ⟨k,path⟩ := ih ok tail
      exact ⟨k,.cons one path⟩

def patterns (letters : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => letters.flatMap fun a => (patterns letters n).map (a::·)

theorem covered (all : ∀ a : α, a ∈ letters) (xs : List α) (n : Nat) :
    ∃ pre ∈ patterns letters n, Agrees pre xs := by
  induction n generalizing xs with
  | zero => exact ⟨[],List.mem_cons_self,trivial⟩
  | succ n ih =>
    obtain ⟨pre,mem,ok⟩ := ih xs.tail
    exact ⟨xs.headD default :: pre,List.mem_flatMap.mpr ⟨_,all _,List.mem_map.mpr ⟨pre,mem,rfl⟩⟩,rfl,ok⟩

end ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
