-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Call

namespace ViveProofs.Libraries.Resident.Fuel

open Vive.Core Reference Library

theorem next (site : q.code[pc]? = some (.step op yes no))
    (effect : runOp pol s m op = .ok ⟨ok,t,m⟩)
    (more : Returns p pol fuel ⟨q,if ok then yes else no,t⟩ m flag out after) :
    Returns p pol (fuel+1) ⟨q,pc,s⟩ m flag out after :=
  more.before (Library.step site effect)

theorem test (site : q.code[pc]? = some (.step (.cmp cmp a b) yes no))
    (x : readArg s a = .ok u) (y : readArg s b = .ok v)
    (result : cmp.eval u v = ok)
    (more : Returns p pol fuel ⟨q,if ok then yes else no,s⟩ m flag out after) :
    Returns p pol (fuel+1) ⟨q,pc,s⟩ m flag out after := by
  refine next site ?_ more
  simp [runOp,x,y,result,bind,pure,Except.bind,Except.pure]

theorem jump (site : q.code[pc]? = some (.jump dst))
    (more : Returns p pol fuel ⟨q,dst,s⟩ m flag out after) :
    Returns p pol (fuel+1) ⟨q,pc,s⟩ m flag out after :=
  more.before (Library.jump site)

theorem finish (site : q.code[pc]? = some (.ret ok))
    (fields : Prefix out s) : Returns p pol 1 ⟨q,pc,s⟩ m ok out m :=
  ⟨s,Library.ret site,fields⟩

end ViveProofs.Libraries.Resident.Fuel
