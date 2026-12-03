-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Public

namespace ViveProofs.Scheduling.Lexical.Host.Layout
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical
open ViveProofs.Scheduling.Admission (Declarations)

/-- A public frame can receive the complete value or project its
    tagged alternatives onto separate exits. The source layout
    names the vacant positions in declaration order. -/
structure Signature where
  inputs : Nat
  encoding : Encoding
  names : List String

def declared (src : Declarations) (name : String) : Result Signature := do
  let .value row ← src.retained name | throw "expected a retained value declaration"
  let d ← Borrowed.Declaration.read row.types row.fn
  match row.layouts[row.fn.decl.name.text]? with
  | some signature => return ⟨d.params.length,← Encoding.ofLayout signature,signature.outputs.toList⟩
  | none => return ⟨d.params.length,.packet,Host.names d.body.result.width⟩

def destinations (encoding : Encoding) (base : Nat) : Nat → List String → List (String × Bool)
  | _, [] => []
  | i, n::ns => (n,(encoding.position true base (base+i)).isSome)::destinations encoding base (i+1) ns

def agrees (s : Signature) (d : Proc) :=
  d.args.length = s.inputs+s.names.length ∧
  (d.args.filter (!·.live)).map (fun a => (a.name,d.liveOnExit true a)) = destinations s.encoding s.inputs 0 s.names

instance : Decidable (agrees s d) := by unfold agrees; infer_instance

def outputs (encoding : Encoding) (base : Nat) (ws : Packet) : Nat → List String → List (String × UInt64)
  | _, [] => []
  | i, label::ns =>
    let rest := outputs encoding base ws (i+1) ns
    match (encoding.position true base (base+i)).bind (ws[·]?) with
    | none => rest
    | some value => (label,value)::rest

def report (s : Signature) (value : Option Packet) (m : Memory) (base := 0) : RunReport × Array ByteArray :=
  let ok := s.encoding.flag value
  let fields := if ok then outputs s.encoding s.inputs (value.getD []) 0 s.names else []
  (⟨ok,fields,m.attempts,m.owners,m.released,m.held,none⟩,m.regions.drop base)

theorem destinations_length (e : Encoding) (base start : Nat) (ns : List String) :
    (destinations e base start ns).length = ns.length := by induction ns generalizing start <;> simp [destinations, *]

theorem width {q : CheckedProc} (ok : agrees s q.decl) : resultWidth q = s.names.length := by
  simpa [destinations_length,resultWidth] using congrArg List.length ok.2

end ViveProofs.Scheduling.Lexical.Host.Layout
