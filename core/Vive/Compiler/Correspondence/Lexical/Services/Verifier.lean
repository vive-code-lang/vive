-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

def certifyContracts (c : Catalog) (impl : Contracts) (graph : Checked) (named : Selection.Names) (root : String) :
    Result (Certificate ((Program.catalog c).supply impl) graph root root) :=
  verify (Verifier.supply (Program.catalog c) (catalogVerifier c) impl) graph (physical named) root root

def Program.linked (front : Surface.Frontend) (env : Services.Declarations) :=
  (Program.ofModule front.checked).supply (Services.supplied front env)

def certifyLinked (front : Surface.Frontend) (env : Services.Declarations) (graph : Checked)
    (named : Selection.Names) (root target : String) :
    Result (Certificate (Program.linked front env) graph root target) := do
  let p := Program.ofModule front.checked
  let (reader,symbol) ← frontendVerifier front named
  verify (Verifier.supply p reader (Services.supplied front env)) graph symbol root target

def Program.client (c : Catalog) (env : Services.Declarations) :=
  (Program.catalog c).supply (Services.declared c env)

def certifyClient (c : Catalog) (env : Services.Declarations) (graph : Checked) (named : Selection.Names) (root : String) :
    Result (Certificate (Program.client c env) graph root root) :=
  certifyContracts c (Services.declared c env) graph named root

end Borrowed

end Vive.Compiler.Correspondence.Lexical
