-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Joined.Fork
import Vive.C.Sync.Joined.Cleanup

/-! Select the source client’s creation, cloning, launch and retirement paths. The launch-refusal path returns zero. The launched path returns a final read after the join. The check infers the seed, the trigger, the replacement and both increments from the selected code, and follows the real call bindings and return continuations. -/
namespace Vive.C.Sync.Joined

open Core.Reference
open Library
open Scheduled (Note)

def inputs : Cells := #[.vacant]
def first (q : Core.CheckedProc) : Point := .first q inputs

set_option genInjectivity false in
structure Start (p : Core.Checked) (q : Core.CheckedProc) where
  seed : UInt64
  vacant : VacantLocals q q.decl.locals.length
  create : Visit p q (first q) .newToken
  missing : Finish p q (create.next false) false inputs
  counter : Visit p q (create.next true) (.newCounter seed)
  undo : Visit p q (counter.next false) .releaseToken
  fail : Finish p q (undo.next true) false inputs

set_option genInjectivity false in
structure Plan (p : Core.Checked) (q : Core.CheckedProc) extends Start p q where
  copy : Visit p q (counter.next true) .cloneToken
  clone : Visit p q (copy.next true) .clone
  launch : Fork p q (clone.next true)
  load : Visit p q (launch.next true) .load
  finish : Cleanup p q (load.next true) observed
  refused : Cleanup p q (launch.next false) (constant 0)

def Plan.config (v : Plan p q) := v.launch.config

private def start? (p : Core.Checked) (q : Core.CheckedProc) : Option (Start p q) := do
  guard (q.decl.args.length == inputs.size)
  if ok : VacantLocals q q.decl.locals.length then
    let create ← visit? p q (first q) .newToken
    let missing ← finish? p q (create.next false) false inputs
    let seed ← immediate p q (create.next true) 0
    let counter ← visit? p q (create.next true) (.newCounter seed)
    let undo ← visit? p q (counter.next false) .releaseToken
    let fail ← finish? p q (undo.next true) false inputs
    some ⟨seed,ok,create,missing.down,counter,undo,fail.down⟩
  else none

def select? (p : Core.Checked) (q : Core.CheckedProc) : Option (Plan p q) := do
  let s ← start? p q
  let copy ← visit? p q (s.counter.next true) .cloneToken
  let clone ← visit? p q (copy.next true) .clone
  let launch ← fork? p q (clone.next true)
  let last ← visit? p q (launch.next true) .load
  let finish ← cleanup? p q (last.next true) observed
  let refused ← cleanup? p q (launch.next false) (constant 0)
  return ⟨s,copy,clone,launch,last,finish,refused⟩

def opening (seed t k : UInt64) := [created 0 (some t),created seed (some k),cloned t,cloned k]

inductive Path (c : Config) (seed : UInt64) : List Note → Option UInt64 → Prop where
  | failed : Path c seed [created 0 none] none
  | returned : Path c seed [created 0 (some k),created seed none,dropped k] none
  | refused : Path c seed (opening seed t k ++ retired t k) (some 0)
  | launched (actors : Both c t k xs) : Path c seed (opening seed t k ++ (xs ++ loaded k n :: retired t k)) (some n)

end Vive.C.Sync.Joined
