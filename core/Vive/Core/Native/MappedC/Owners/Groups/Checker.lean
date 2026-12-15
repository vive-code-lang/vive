-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Premises
import Vive.Core.Native.MappedC.Owners.Groups.Rules

/-! A group can initialize, pass, receive, mutate and release live
word owners across arbitrary call depths. The source and native
bounds must agree at each read and write. -/
namespace Vive.Core.Native.MappedC.Owners.Groups

open Analysis.Premises (matches?)
open Bodies (Context)
open Vive.C.Mapped.Body (Block)

private def fall : Block → Option String
  | .owner (.load _ _ _ _ no) | .owner (.store _ _ _ _ no) => no
  | _ => none

private def owner? (graph : Checked) (w : Context) (pc : Nat) (i : Instr) (b : Block) : Option (PLift (Handles graph w pc i b)) :=
  match i with
  | .step (.alloc ..) .. => matches? b Handles.new
  | .step (.fromWords ..) .. => matches? b Handles.supply
  | .step (.load ..) .. => matches? b (Handles.read (fall := fall b))
  | .step (.store ..) .. => matches? b (Handles.write (fall := fall b))
  | .step (.move ..) .. => matches? b Handles.move
  | .step (.drop ..) .. => matches? b Handles.free
  | _ => none

def local? (graph : Checked) (w : Context) (pc : Nat) (i : Instr) (b : Block) : Option (PLift (Handles graph w pc i b)) :=
  match b with
  | .owner (.vector op) => (Vectors.inspect w pc i op).map fun h => ⟨.vector h.down⟩
  | other => owner? graph w pc i other

abbrev Group (u : Bodies.Inventory) (key : Bodies.Key) := Bodies.Group u key (Handles u.graph)
def inspect (u : Bodies.Inventory) (key : Bodies.Key) : Result (Group u key) :=
  Bodies.group u key (Handles u.graph) (local? u.graph)

end Vive.Core.Native.MappedC.Owners.Groups
