-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check
import Vive.Frontend

/-! Check original module inputs, a captured file closure or standalone
    source text without loading files from the host. -/
namespace Vive.Compiler

def check (modules : List Source.Module)
    (configure : Core.Program → Frontend.Result Core.Program := pure) : Frontend.Result Core.Checked := do
  Core.check (← configure (← Frontend.declarations modules).program)

/-- Admit a linked snapshot with the same module identities and import edges as the file loader. -/
def fromFiles (input : Source.Files) (configure : Core.Program → Frontend.Result Core.Program := pure) :
    Frontend.Result Core.Checked := do
  check (← input.modules) configure

def fromSource (text : String) : Frontend.Result Core.Checked := do
  check [← Source.parse text]

end Vive.Compiler
