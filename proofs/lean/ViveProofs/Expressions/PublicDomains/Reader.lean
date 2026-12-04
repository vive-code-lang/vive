-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.PublicDomains.Words
import ViveProofs.Expressions.PublicDomains.Resources

/-!
# Checking the original textual declaration against the public host

The reader accepts a source name, its deployed name and the host
entry selected from that deployment. A value proof uses the
independent component interpreter. A resource proof follows the
original lexical protocol with typed host roles. Each records the
declared result shape and the public output layout.
-/
namespace ViveProofs.Expressions.PublicDomains
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Vive.Compiler.Correspondence.Lexical (Packet Shape Encoding ABI)
open Vive.Compiler.Correspondence.Lexical.Results (Holds)
open ViveProofs.Scheduling.Lexical


inductive Reader where | components | resource deriving DecidableEq, Repr

def inputs : Resources.Text → Result Clients.Sources
  | .file d => Clients.standalone d
  | .client c => c.read

def annotation (txt : Resources.Text) (name : String) : Reader → Result Lexical.Shape
  | .components => Results.shape Results.localType (inputs txt) name
  | .resource => resourceType txt name

structure Issued (txt : Resources.Text) (compiled : Result Checked) (name target : String) where
  reader : Reader
  proof : Certificate (annotation txt name reader) compiled target

namespace Issued
variable (c : Issued txt compiled name target) {report : RunReport}

theorem published (run : (compiled >>= fun p => runHostObserved p target xs fuel policy) = .ok (report,regions)) (yes : report.ok = true) :
    Published (annotation txt name c.reader) c.proof.view report := c.proof.issued run yes

theorem packet (plain : c.proof.view.encoding = .packet)
    (run : (compiled >>= fun p => runHostObserved p target xs fuel policy) = .ok (report,regions)) (yes : report.ok = true) :
    Holds (annotation txt name c.reader) (report.outputs.map Prod.snd) := c.proof.payload plain run yes

end Issued

abbrev Query (txt : Resources.Text) (p : Checked) := (name target : String) → Host.Target p target → Result (Issued txt (.ok p) name target)

private def owned (txt : Resources.Text) (p : Checked) : Query txt p :=
  let meanings := txt.read
  let src := ViveProofs.Ownership.Results.reader txt
  fun name _ host => do
    let r ← (← src).check name
    match h : meanings name with
    | .error why => throw why
    | .ok _ => return ⟨.resource, ← resourceAt r h host⟩

def query (txt : Resources.Text) (p : Checked) : Query txt p :=
  let words := Results.components (inputs txt)
  let owners := Thunk.mk fun _ => owned txt p
  fun name target host =>
    match (words name).bind (components · host) with
    | .ok proof => .ok ⟨.components,proof⟩
    | .error why => (owners.get name target host).mapError (why ++ " / " ++ ·)

def check (txt : Resources.Text) (compiled : Result Checked) (name target : String) : Result (Issued txt compiled name target) :=
  match compiled with
  | .error why => .error why
  | .ok p => do query txt p name target (← Host.prepare p target)

def file (src : Vive.Source.Files) (name : String) (target := name) :=
  check (.file (.capture src)) (Vive.Compiler.fromFiles src) name target

def client (src : ViveProofs.Supplied.Snapshot) (name : String) (target := name) :=
  check (.client (.capture src)) (src.compile.map (·.program)) name target

end ViveProofs.Expressions.PublicDomains
