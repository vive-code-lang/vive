-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Managed.Symbolic.Slots

namespace Vive.Core.Native.ObjectC.Managed.Symbolic
open Reference
open C.Objects.Managed.Symbolic (Env Above)

def collection? (cut : Nat) (cfg : RunPolicy) (s : Template) (m : Memory) : (op : Op) → Option (Effect cut cfg s m op)
  | .init dst arg => do
    let ⟨n,h⟩ ← fixed s arg
    match hit : Reference.request cfg m n.toNat with
    | (false,m') => return ⟨false,s,m',fun e _ => by simp [runOp,h e,hit,bind,Except.bind,pure,Except.pure]⟩
    | (true,m') => return ⟨true,write s dst (.buffer n.toNat #[]),m',fun e _ => by
        simp [runOp,h e,hit,written,bind,Except.bind,pure,Except.pure]⟩
  | .put buf elem => do
    let ⟨(cap,vs),h⟩ ← buffer s buf
    if stop : vs.size ≥ cap then
      return ⟨false,s,m,fun e _ => by simp [runOp,h e,stop,bind,Except.bind,pure,Except.pure]⟩
    else
      let ⟨x,r⟩ ← live s elem
      return ⟨true,write (clear s elem) buf (.buffer cap (vs.push x)),m,fun e _ => by
        simp only [runOp,h e,r e,stop,written,cleared,bind,Except.bind,↓reduceIte]; rfl⟩
  | .compactOpen dst src arg => do
    let ⟨(cap,vs),h⟩ ← buffer s src
    let ⟨n,r⟩ ← fixed s arg
    if stop : n.toNat > vs.size then
      return ⟨false,s,m,fun e _ => by simp [runOp,h e,r e,stop,bind,Except.bind,pure,Except.pure]⟩
    else
      return ⟨true,write (clear s src) dst (.compact cap (.startAt vs n.toNat)),m,fun e _ => by
        simp only [runOp,h e,r e,stop,written,cleared,bind,Except.bind,↓reduceIte]; rfl⟩
  | .compactNext src dst => do
    let ⟨(cap,c),h⟩ ← compact s src
    match hit : c.next with
    | none => return ⟨false,s,m,fun e _ => by simp only [runOp,h e,hit,bind,Except.bind]; rfl⟩
    | some (x,c') => return ⟨true,write (write s src (.compact cap c')) dst x,m,fun e _ => by
        simp only [runOp,h e,hit,written,bind,Except.bind]; rfl⟩
  | .compactKeep src i => do
    let ⟨(cap,c),h⟩ ← compact s src
    let ⟨x,r⟩ ← live s i
    match hit : c.keep x with
    | none => return ⟨false,s,m,fun e _ => by simp only [runOp,h e,r e,hit,bind,Except.bind]; rfl⟩
    | some c' => return ⟨true,clear (write s src (.compact cap c')) i,m,fun e _ => by
        simp only [runOp,h e,r e,hit,written,cleared,bind,Except.bind]; rfl⟩
  | .compactClose dst src => do
    let ⟨(cap,c),h⟩ ← compact s src
    match hit : c.close with
    | none => return ⟨false,s,m,fun e _ => by simp only [runOp,h e,hit,bind,Except.bind]; rfl⟩
    | some xs => return ⟨true,write (clear s src) dst (.buffer cap xs),m,fun e _ => by
        simp only [runOp,h e,hit,written,cleared,bind,Except.bind]; rfl⟩
  | _ => none

end Vive.Core.Native.ObjectC.Managed.Symbolic
