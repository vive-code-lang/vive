-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Protocol
import ViveProofs.Expressions.Components

/-! A word provider's contract comes from its declaration in the
    captured source. The selected worker may carry a new internal
    name, while the external symbol and its ordered argument roles
    retain the contract that the source calls for. -/
namespace ViveProofs.Expressions.HostContracts
open Vive.Core Vive.Compiler.Correspondence

open Reference
open Lexical (HostFrame)
variable {oracle : Provider.Oracle σ}

def declarations (src : Clients.Sources) : List HostFrame :=
  src.library.scope.procs.filterMap HostFrame.identify

def Conforms (source : Result Clients.Sources) (oracle : Provider.Oracle σ) :=
  ∀ f ∈ (source.toOption.map declarations).getD [], f.contract oracle

def Covers (src : Clients.Sources) (g : Checked) :=
  let available := declarations src
  ∀ q ∈ g.procs, ∀ f ∈ HostFrame.identify q.decl, f ∈ available

instance : Decidable (Covers src g) := by unfold Covers; infer_instance

theorem Covers.physical (checked : Covers src g) {doc : Result Clients.Sources} (input : doc = .ok src) (native : Conforms doc oracle) :
    HostFrame.conforms g oracle := by
  intro name f hit
  obtain ⟨q,worker,id_⟩ := HostFrame.selected hit
  have member := List.mem_of_find?_eq_some (Provider.resolved worker)
  exact @native f (by simpa only [input,Except.toOption,Option.map_some,Option.getD_some] using checked q member f id_)

variable {meaning : Clients.Sources → Lexical.Borrowed.Program} {src : Result Clients.Sources}
    {fmt : Clients.Sources → Lexical.Encoding}

theorem compiled_iff {c : Views.Translation meaning src built name target true nominal fmt}
    (checked : Covers c.front c.graph) (input : Execution.Accepted (src.map meaning) name xs nominal) (host : Conforms src oracle) :
    Protocol.source (src.map meaning) name true policy oracle xs w obs ↔ Protocol.deployed built target (fmt c.front) policy oracle xs w obs :=
  Protocol.compiled_iff c input (fun _ => checked.physical c.resolved host)

theorem same {a : Views.Translation meaning src left name first true nominal fmt}
    {b : Views.Translation meaning src right name second true nominal fmt}
    (one : Covers a.front a.graph) (two : Covers b.front b.graph) (input : Execution.Accepted (src.map meaning) name xs nominal) (host : Conforms src oracle) :
    Protocol.deployed left first (fmt a.front) policy oracle xs w obs ↔ Protocol.deployed right second (fmt b.front) policy oracle xs w obs :=
  (compiled_iff (c := a) one input host).symm.trans (compiled_iff (c := b) two input host)

end ViveProofs.Expressions.HostContracts
