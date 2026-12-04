-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.PublicDomains.Words

/-!
# Host result domains at package interfaces

A package can publish a packet directly or select and reorder
the fields of its successful alternative. Its certificate
records whether the raw argument words need to satisfy the
declared parameter domains.
-/
namespace ViveProofs.Expressions.PublicDomains
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Vive.Compiler.Correspondence.Lexical (Packet Shape Encoding ABI)
open Vive.Compiler.Correspondence.Lexical.Results (Holds)
open ViveProofs.Scheduling.Lexical


structure PackageProof (src : Result Packages.Meaning) (compiled : Result Checked) (name target : String) where
  nominal : Bool
  proof : Certificate (Results.shape Results.manifestType src name) compiled target (requires (src.map Packages.Meaning.program) name nominal)

namespace PackageProof
variable (c : PackageProof src compiled name target) {report : RunReport}

def accepts := requires (src.map Packages.Meaning.program) name c.nominal

theorem published (inputs : c.accepts xs)
    (run : (compiled >>= fun p => runHostObserved p target xs fuel policy) = .ok (report,regions)) (yes : report.ok = true) :
    Published (Results.shape Results.manifestType src name) c.proof.view report := c.proof.verified inputs run yes

theorem packet (plain : c.proof.view.encoding = .packet) (inputs : c.accepts xs)
    (run : (compiled >>= fun p => runHostObserved p target xs fuel policy) = .ok (report,regions)) (yes : report.ok = true) :
    Holds (Results.shape Results.manifestType src name) (report.outputs.map Prod.snd) := (c.published inputs run yes).packet plain

end PackageProof

def linked (src : Result Packages.Meaning) (p : Checked) :
    (name target : String) → Host.Target p target → Result (PackageProof src (.ok p) name target) :=
  let proofs := Results.imported src
  fun name _ host => do
    let proof ← proofs name
    match manifest proof host false with
    | .ok done => return ⟨false,done⟩
    | .error _ => return ⟨true,← manifest proof host true⟩

def checkPackage (src : Result Packages.Meaning) (compiled : Result Checked) (name target : String) :
    Result (PackageProof src compiled name target) :=
  match compiled with
  | .error why => .error why
  | .ok p => do linked src p name target (← Host.prepare p target)

def package (src : Packages.Text) (units : List Vive.Compiler.Package.Unit) (name : String) (target := name) :=
  checkPackage src.read (Vive.Compiler.Package.link units) name target

end ViveProofs.Expressions.PublicDomains
