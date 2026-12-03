-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Services.Verifier
import ViveProofs.Expressions.Views
import ViveProofs.Expressions.Documents
import ViveProofs.Supplied

/-! Interpret a supplied client and provider directly from the captured
    documents. Each checked client body uses lexical values. Its provider
    protocols use the named declarations of the separately parsed library.
    The other side replays the actual combined compilation and selection. -/
namespace ViveProofs.Expressions.Clients
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical.Borrowed (Program)

def Sources.meaning (src : Sources) := Program.linked src.client src.library
def program (s : Supplied.Snapshot) := (sources s).map Sources.meaning
def compiled (s : Supplied.Snapshot) := s.compile.map (·.program)

abbrev Certificate (s : Supplied.Snapshot) (name : String) (target := name) (enabled := false) :=
  Views.Translation Sources.meaning (sources s) (compiled s) name target enabled

def certify (s : Supplied.Snapshot) (name : String) (target := name) (enabled := false) : Result (Certificate s name target enabled) :=
  Views.Translation.check _ (sources s) (compiled s) name target fun src graph names =>
    Lexical.Borrowed.certifyLinked src.client src.library graph names name target enabled

theorem source_iff (c : Certificate s name target) :
    Views.Evaluated (program s) name args policy memory value final ↔
    Views.CompiledEmits (compiled s) target args policy memory value final := c.evaluate_iff

end ViveProofs.Expressions.Clients
