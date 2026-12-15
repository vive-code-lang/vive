-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Providers

namespace Vive.Core.Native.MappedC.Bodies

/-- Only a host disposer, with every argument supplied by one word
    field of the receiver. The final host state belongs to this call. -/
def dropHook (p : Checked) (d : Proc) : Option (String × Nat) := do
  let [s] := d.args | none
  guard (s.live && d.locals.isEmpty && d.yes.isEmpty && d.no.isEmpty && d.nativeLeaf.isNone)
  let .named nm [] := s.ty | none
  let r ← p.findRecord? nm
  let sym ← r.disposer
  guard ((StorageProvider.worker? sym).isNone && r.fields.all (·.ty == .word))
  return (StorageProvider.symbol sym,r.fields.length)

open Vive.C.Mapped
open Vive.C.Mapped.Body.Providers (program disposer)

structure Disposal (src : Checked) (name sym : String) (u : C.TranslationUnit) where
  proc : CheckedProc
  selected : src.findProc? name = some proc
  hook : String
  width : Nat
  declares : dropHook src proc.decl = some (hook,width)
  yes : Nat
  no : Nat
  ok : Bool
  drop : proc.code[0]? = some (.step (.drop 0) yes no)
  exit : proc.code[yes]? = some (.ret ok)
  worker : Body.Function
  called : Body.find (program u).workers sym = some worker
  params : worker.params.map (·.slot) = [0]
  call : Body.Invocation
  entry : worker.fetch worker.entry = some (.call call)
  returned : worker.fetch call.yes = some (.ret ok)
  foreign : (Body.find (program u).workers call.symbol).isNone
  void : ((program u).adapters.get (·.name) call.symbol).isNone
  bound : disposer u.declarations worker call = some (0,hook,width)

def inspectDisposal (src : Checked) (name sym : String) (u : C.TranslationUnit) : Option (Disposal src name sym u) := do
  match sel : src.findProc? name with
  | none => none
  | some q =>
    match drop : (q.code[0]? : Option Instr) with
    | some (.step (.drop 0) y n) =>
      match exit : (q.code[y]? : Option Instr), hook : dropHook src q.decl with
      | some (.ret ok),some (fn,k) =>
        let p := program u
        match hit : Body.find p.workers sym with
        | none => none
        | some w =>
          match at_ : w.fetch w.entry with
          | some (.call c) =>
            if h : w.params.map (·.slot) = [0] ∧ w.fetch c.yes = some (.ret ok) ∧
                (Body.find p.workers c.symbol).isNone ∧ (p.adapters.get (·.name) c.symbol).isNone ∧
                disposer u.declarations w c = some (0,fn,k) then
              return ⟨q,sel,fn,k,hook,y,n,ok,drop,exit,w,hit,h.1,c,at_,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
            none
          | _ => none
      | _,_ => none
    | _ => none

end Vive.Core.Native.MappedC.Bodies
