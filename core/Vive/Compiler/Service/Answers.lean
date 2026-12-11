-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Profiles

/-!
# Reusing observations over a launch domain

Store only the decisions and observed values. In particular, a path
that tries many banks need not retain each set of excluded keys.
A later reader visits the branches consistent with its own domain.
-/
namespace Vive.Compiler.Service.Launch

open Runtime.Service (RunOptions)
open Domain (Refines)

inductive Decisions (α : Type) where
  | leaf (value : α)
  | choose (test : Test) (yes no : Decisions α)

def Decisions.read (cfg : RunOptions) : Decisions α → α
  | .leaf value => value
  | .choose k yes no => if k.read cfg then yes.read cfg else no.read cfg

structure Answers (input : RunOptions → α) (scope : Domain) where
  decisions : Decisions α
  agrees : ∀ cfg, scope.has cfg → input cfg = decisions.read cfg

namespace Answers

def leaf (value : α) (seen : Fixed s input value) : Answers input s := ⟨.leaf value,seen⟩

def collect : Split (Answers input) := fun scope k unset visit =>
  let yes := visit true
  let no := visit false
  ⟨.choose k yes.decisions no.decisions,fun cfg hit => by
    have member := (Domain.choice scope unset (k.read cfg)).mpr ⟨hit,rfl⟩
    cases bit : k.read cfg <;> rw [bit] at member <;> simp only [Decisions.read,bit]
    · exact no.agrees cfg member
    · exact yes.agrees cfg member⟩

private def choose (s : Domain) (k : Test) (done : Continue s k.read goal) : Build s goal :=
  if open_ : s.known k = false then
    let visit b := done (s.pick k b) b
      (fun _ h => ((Domain.split s open_ b).mp h).1)
      (fun _ h => ((Domain.split s open_ b).mp h).2)
    fun prior =>
      let yes := visit true prior
      Profiles.combine open_ yes (visit false yes.values)
  else done s (k.read s.value) (fun _ h => h) (fun _ h => Domain.read_known (by simpa using open_) h)

private def walk {input : RunOptions → α} (done : Continue domain input goal) (tree : Decisions α)
    (s : Domain) (sub : Refines s domain) (same : ∀ c, s.has c → input c = tree.read c) : Build s goal :=
  match tree with
  | .leaf value => done s value sub same
  | .choose k yes no =>
    choose s k fun part bit smaller fixed =>
      have refined : Refines part domain := fun c h => sub c (smaller c h)
      match bit with
      | false => walk done no part refined (fun c h => by
          simpa [Decisions.read,fixed c h] using same c (smaller c h))
      | true => walk done yes part refined (fun c h => by
          simpa [Decisions.read,fixed c h] using same c (smaller c h))

def use (answers : Answers input {}) (scope : Domain) (done : Continue scope input goal) : Build scope goal :=
  walk done answers.decisions scope (fun _ h => h) (fun c _ => answers.agrees c (Domain.initially c))

end Answers
end Vive.Compiler.Service.Launch
