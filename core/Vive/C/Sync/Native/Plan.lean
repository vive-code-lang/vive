-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Native.Graph
import Vive.C.Sync.Native.Worker

/-! A translation certificate for the full private joined worker. Symbolic execution verifies both allocation failures, the opened fork, launch refusal and the parent after joining the two returned actors. The paired graph covers all paths through the two loops. The constants and expected values are supplied by the source certificate. -/
namespace Vive.C.Sync.Native

open Callback.Workers (Program Term Cell Return)
open Joined (Config)

def result (v : Option UInt64) : Return UInt64 Descriptor := ⟨.ofBool v.isSome,[Workers.stage v]⟩
def result_ (v : Option UInt64) : TestHead := .ret ⟨.ofBool v.isSome,[Workers.stage (v.map Term.word)]⟩
theorem finalCell (x : Keys) : Bind.head x.env.map (result_ v) = .ret (result v) := by cases v <;> rfl

def after (p : Program) (c : Cursor Term Nat) (rs : List Recipe) :=
  (seek p symbols (cost p) c).bind (posts p · rs)

def linked (p : Program) (c : Branch Term Nat) (rs : List Recipe) :=
  (rejoin c completion).bind (after p · rs)

structure Plan (p : Program) (sym : String) (cfg : Config) (seed : UInt64) where
  start_ : TestHead
  entry : open_ p symbols (cost p) sym = some start_
  no : posts p start_ Recipe.denial = some (result_ none)
  undo : posts p start_ (Recipe.undo seed) = some (result_ none)
  fork : Branch Term Nat
  opened : posts p start_ (Recipe.opening seed) = some (.fork fork)
  refused : after p fork.decline Recipe.closing = some (result_ (some 0))
  team : TestPair
  actors : startPair p symbols (cost p) fork = some team
  closure : Closure p cfg seed team
  joined : linked p fork (Recipe.after_ cfg) = some (result_ (some cfg.final_))

def certify (p : Program) (sym : String) (cfg : Config) (seed : UInt64) : Core.Result (Plan p sym cfg seed) := do
  match entry : open_ p symbols (cost p) sym with
  | none => throw ("missing C entry " ++ sym)
  | some start_ =>
    if early : posts p start_ Recipe.denial = some (result_ none) ∧ posts p start_ (Recipe.undo seed) = some (result_ none) then
      match opening : posts p start_ (Recipe.opening seed) with
      | some (.fork branch) =>
        if paths : after p branch.decline Recipe.closing = some (result_ (some 0)) ∧
            linked p branch (Recipe.after_ cfg) = some (result_ (some cfg.final_)) then
          match actors : startPair p symbols (cost p) branch with
          | some team =>
            let some closed := closure? p cfg seed team | throw "incomplete shared interaction graph for the C actors"
            return ⟨start_,entry,early.1,early.2,branch,opening,paths.1,team,actors,closed,paths.2⟩
          | none => throw "incompatible C worker arguments"
        else throw "different post-join load or releases"
      | _ => throw "expected two allocations and two clones before the C launch"
    else throw "unexpected cleanup on C allocation failure"

end Vive.C.Sync.Native
