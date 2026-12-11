-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Frontend
import Vive.Compiler.Correspondence.Lexical.Services.Reader

/-! Check a family of retained value bodies under an independent set
    of supplied implementations. A successful check discharges each
    reachable contract against the selected worker graph. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core (Result Checked)
namespace Borrowed

def Verifier.supply (p : Program) (v : Lexical.Verifier p) (impl : Contracts) :
    Lexical.Verifier (p.supply impl) where
  read := fun n => do
    let (d,hint) ← v.read n
    return (⟨d.val.supply p (impl n),Program.supply_iff.mpr ⟨d.val,d.property,rfl⟩⟩,hint)
  calls := fun n => (v.calls n).filter fun k => (p k).isSome
  size := v.size
  plans := v.plans

def certifyContracts (c : Catalog) (impl : Contracts) (graph : Checked) (named : Selection.Names) (root : String)
    (enabled := false) (nominal := false) (encoding := Encoding.packet) :
    Result (Certificate ((Program.catalog c).supply impl) graph root root [] enabled nominal encoding) :=
  verify (Verifier.supply (Program.catalog c) (catalogVerifier c) impl) graph (physical named) root root [] enabled nominal encoding

def Program.linked (front : Surface.Frontend) (env : Services.Declarations) :=
  (Program.ofModule front.checked).supply (Services.supplied front env)

def certifyLinked (front : Surface.Frontend) (env : Services.Declarations) (graph : Checked)
    (named : Selection.Names) (root target : String) (enabled := false) :
    Result (Certificate (Program.linked front env) graph root target [] enabled) := do
  let p := Program.ofModule front.checked
  let (reader,symbol) ← frontendVerifier front named
  verify (Verifier.supply p reader (Services.supplied front env)) graph symbol root target [] enabled

def Program.client (c : Catalog) (input : Checked) :=
  (Program.catalog c).supply (Services.declared c input)

def certifyClient (c : Catalog) (input : Checked) (graph : Checked) (named : Selection.Names) (root : String)
    (enabled := false) (nominal := false) (encoding := Encoding.packet) :
    Result (Certificate (Program.client c input) graph root root [] enabled nominal encoding) :=
  certifyContracts c (Services.declared c input) graph named root enabled nominal encoding

end Borrowed

end Vive.Compiler.Correspondence.Lexical
