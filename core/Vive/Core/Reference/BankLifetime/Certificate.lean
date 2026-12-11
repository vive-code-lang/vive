-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Drivers
import Vive.Core.Reference.BankLifetime.Receipts

namespace Vive.Core.Reference.BankLifetime
namespace Linked
open Scheduler (boot)
open Interleaving.Hosted (Driver run)
open FrameOccupancy.Composition (Inputs)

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
