-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.PublicDomains.Report

/-!
# Public domain preservation for value programs

The input binding supplies the lexical arguments. The checked
route recovers the source execution, including any replay of
scheduled tasks. The independently verified source result
contract then applies to the packet that produced the report.
-/
namespace ViveProofs.Expressions.PublicDomains
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Vive.Compiler.Correspondence.Lexical (Packet Shape Encoding ABI)
open Vive.Compiler.Correspondence.Lexical.Results (Holds)
open ViveProofs.Scheduling.Lexical


open ViveProofs.Expressions.Results (shape)

def requires (program : Result Lexical.Borrowed.Program) (name : String) (nominal : Bool) (xs : List HostInput) :=
  nominal = true → Host.accepted program name xs

def unconditional (c : Certificate ann compiled target (requires p n false)) : Certificate ann compiled target :=
  ⟨c.view,fun _ run ok => c.verified (by simp [requires]) run ok⟩

variable {α : Type} {meaning : α → Lexical.Borrowed.Program} {signature : α → String → Result Lexical.Shape} {src : Result α}
variable {input : Checked} {target name : String}

private theorem arguments (domains : Results.Certificate meaning signature src name)
    (worker : Lexical.Borrowed.Certificate (meaning domains.front) g name target [] false nominal encoding)
    (allowed : requires (src.map meaning) name nominal xs)
    (start_ : Host.start data worker.entry.defn.decl.params xs = some (args,mem)) : Domains nominal worker.entry.defn.decl args := by
  intro nominal_
  obtain ⟨p,d,found,read,ok⟩ := allowed nominal_
  have original : src.map meaning = .ok (meaning domains.front) := by simp [domains.read,Except.map]
  cases Except.ok.inj (found.symm.trans original)
  cases Option.some.inj (read.symm.trans worker.entry.body)
  simpa [Lexical.Borrowed.Declaration.accepts,Host.packet start_] using ok

theorem words (domains : Results.Certificate meaning signature src name) (view : Interface)
    (worker : Lexical.Borrowed.Certificate (meaning domains.front) g name target [] false nominal view.encoding)
    (prep : HostEntry.Prepared input target g worker.entry.proc) (route : Host.Route g target)
    (layout : Host.Layout.agrees view worker.entry.proc.decl) :
    Statement (shape signature src name) view (.ok input) target (requires (src.map meaning) name nominal) := by
  intro xs fuel policy rep regions allowed run yes
  let proof := worker.entry.valid
  obtain ⟨_,mem,stop,final,bind_,exec,reported⟩ := prep.invokes.mp run
  obtain ⟨args,start_,rfl⟩ := (Host.initial_iff proof).mp bind_
  have ok := arguments domains worker allowed start_
  obtain ⟨answer,slots,source,rfl,exposed⟩ := Host.backward worker route ok bind_.exclusive (Host.start_aligned proof start_) exec
  apply recorded layout proof.abi exposed ?_ reported yes
  intro ws eq
  rw [eq] at source
  have domain := Lexical.Results.Contract.holds (p := (meaning domains.front).serial policy) domains.proof source
  simpa [shape,domains.read,Except.bind] using domain

def certifyWords (domains : Results.Certificate meaning signature src name) (at_ : Host.Target input target)
    (worker : Lexical.Borrowed.Certificate (meaning domains.front) at_.graph name target [] false nominal encoding) :
    Result (Certificate (shape signature src name) (.ok input) target (requires (src.map meaning) name nominal)) := do
  let view := interface worker.entry.proc.decl encoding
  if layout : Host.Layout.agrees view worker.entry.proc.decl then
    let route ← Host.route at_.graph target
    have prep : HostEntry.Prepared input target at_.graph worker.entry.proc :=
      (Option.some.inj (at_.prepared.resolved.symm.trans worker.selected)) ▸ at_.prepared
    return ⟨view,words domains view worker prep route layout⟩
  else throw "host result roles do not match the publication layout"

def components (source : Results.Components frontend name) (host : Host.Target input target) :
    Result (Certificate (shape Results.localType frontend name) (.ok input) target) := do
  let f := source.front
  let worker ← Lexical.Borrowed.certifyComponents f.client f.library host.graph (← host.names) name target f.direct
  return unconditional (← certifyWords source host worker)

def manifest (source : Results.Manifest frontend name) (host : Host.Target input target) (nominal : Bool) :
    Result (Certificate (shape Results.manifestType frontend name) (.ok input) target
      (requires (frontend.map Packages.Meaning.program) name nominal)) := do
  let m := source.front
  let worker ← Lexical.Borrowed.verify m.verifier host.graph (m.symbols input (← host.names)) name target
    (nominal := nominal) (encoding := m.format name)
  certifyWords source host worker

end ViveProofs.Expressions.PublicDomains
