-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Display
import Vive.Core.Reference.BankLifetime.Drivers
import Vive.Core.Reference.BankLifetime.Receipts

namespace Vive.Core.Reference.BankLifetime
namespace Linked
open Scheduler (boot)
open Interleaving.Hosted (Driver run)
open FrameOccupancy.Composition (Inputs)

structure Certificate (p : Checked) (name : String) (rule : Classifier := defaultRule) where
  root : CheckedProc
  found : p.findProc? name = some root
  plan : Covered p rule
  size : root.decl.args.length ≤ 2^63

private def unsupported (q : CheckedProc) (ins : Instr) : String :=
  if !Interleaving.Schedule.bounds q.code.size ins then "bank control transfer outside the procedure"
  else match ins with
    | .step (.call name _ args _) .. =>
      if !decide args.Nodup then s!"repeated bank position in call to {name}"
      else s!"unresolved bank positions or arity in call to {name}"
    | .step (.bank .cleanup) .. => "bank cleanup needs the declared retention of each surviving owner"
    | .step op .. => s!"unresolved direct owner origin through {op.describe}"
    | _ => "unresolved bank transfer"

private def firstGap (p : Checked) (name : String) (rule : Classifier) : Certification.Failure := Id.run do
  for q in p.procs do
    if q.code.isEmpty && q.decl.nativeLeaf.isNone then return ⟨q.decl.name,none,"empty procedure in bank schedule"⟩
    for pc in [:q.code.size] do
      if !allows p q q.code[pc]! rule then return ⟨q.decl.name,some pc,unsupported q q.code[pc]!⟩
  return ⟨name,none,"unresolved bank positions"⟩

def certify (p : Checked) (name : String) (rule : Classifier := defaultRule) : Certification.Result (Certificate p name rule) := do
  match selected : p.findProc? name with
  | none => throw ⟨name,none,"unknown bank entry"⟩
  | some q =>
    if size : q.decl.args.length ≤ 2^63 then
      if valid : Covered p rule then return ⟨q,selected,valid,size⟩
      throw (firstGap p name rule)
    throw ⟨name,none,"argument names overlap the private bank namespace"⟩

variable {args : Slots} {driver : Driver σ}

theorem Certificate.initial (c : Certificate p name rule) (arity : args.size = c.root.decl.args.length) :
    Tracked p args (boot c.root args grants mem 17).1 (boot c.root args grants mem 17).2 rule :=
  c.plan.host c.found arity (arity ▸ c.size)

theorem Certificate.prefix (c : Certificate p name) (arity : args.size = c.root.decl.args.length)
    (ok : Compatible p driver)
    (ran : run driver p cfg policy (boot c.root args grants mem 17).1
      ((boot c.root args grants mem 17).2,host) ticks admit = .ok (t,w,after)) :
    Tracked p args t w := ((c.initial arity).hosted ok ran).1

theorem Tracked.observations (live : Tracked p args t w) (ok : Compatible p driver)
    (first : (positions t).Holds key realm token xs)
    (part : run driver p cfg policy t (w,host₀) ticks admit = .ok (mid,v,host))
    (tail : run driver p cfg' policy' mid (v,host) more permit = .ok (u,z,after))
    (last : (positions u).Holds key realm other ys) :
    Continuous (positions mid) key realm token other xs ys ∨ ImportedZero args (positions t) (positions u) key token xs := by
  obtain ⟨state,path⟩ := live.hosted ok part
  exact live.interval first path (state.hosted ok tail).2 last

theorem Tracked.continuous (live : Tracked p args t w) (input : Ready args) (ok : Compatible p driver)
    (first : (positions t).Holds key realm token xs)
    (part : run driver p cfg policy t (w,host₀) ticks admit = .ok (mid,v,host))
    (tail : run driver p cfg' policy' mid (v,host) more permit = .ok (u,z,after))
    (last : (positions u).Holds key realm other ys) :
    Continuous (positions mid) key realm token other xs ys := by
  rcases live.observations ok first part tail last with kept|⟨_,⟨_,old,_⟩,_⟩
  · exact kept
  · exact (input.vacant old).elim

end Linked

end Vive.Core.Reference.BankLifetime
