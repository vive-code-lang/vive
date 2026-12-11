-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Tables
import Vive.Analysis.Worklist
import Vive.Core.CallEffects.Storage
import Vive.Core.StorageProvider
import Vive.Core.Requirements.Structural

namespace Vive.Core.DropEffects

/-- Bit zero means an unconditional effect. Bit i+1 means owned storage
    of parameter i can contribute an effect. Loans and phantom arguments
    contribute nothing. A summary is independent of the importing workers. -/
private abbrev Rows := Std.HashMap String Nat

private def project (rows : Rows) (formal : String → Nat) : Ty → Nat
  | .var n => formal n
  | .named n args =>
    let mask := rows.getD n 0
    if mask == 0 || mask.testBit 0 then mask &&& 1 else
      args.attach.zipIdx.foldl (fun out (arg,i) =>
        if mask.testBit (i+1) then out ||| project rows formal arg.val else out) 0
  | t => match _h : Ty.dropStepWith (fun _ => none) t with
    | some (.element e) => project rows formal e
    | _ => 0
termination_by t => sizeOf t
decreasing_by
  · simp_wf
    have := List.sizeOf_lt_of_mem arg.property
    omega
  · cases t <;> simp_all [Ty.dropStepWith] <;> omega

/-- Revisit a containing declaration only when a dependency gains a bit.
    Recursive stores converge without expanding type applications. -/
def index (records : List Record) : Option (Ty → Bool) :=
  if !records.any (fun r => r.disposer.any StorageProvider.clobbersFP) then none else
  let decls := Std.HashMap.ofList (records.map fun r => (r.name,r))
  let users := (CallPolicy.Storage.edges records).foldl (init := ({} : Std.HashMap String (List String)))
    fun back (r,n) => back.alter n fun xs => some (r :: xs.getD [])
  let visit : Analysis.Worklist.Visitor String Rows := fun n pending rows =>
    let r := decls[n]!
    let old := rows.getD n 0
    let next :=
      if old.testBit 0 || r.disposer.any StorageProvider.clobbersFP then old ||| 1
      else if r.isResource || r.isHostOwned then old
      else
        let indices := Analysis.Indexed.positions r.params id
        let formal := fun k => 1 <<< (indices[k]! + 1)
        r.fields.foldl (fun mask f => mask ||| project rows formal f.ty) old
    if next == old then .ok (pending,rows)
    else .ok (users.getD n [] ++ pending,rows.insert n next)
  match Analysis.Worklist.run (records.map (·.name)) {} visit with
  | .ok rows => some fun ty => (project rows (fun _ => 0) ty).testBit 0
  | .error _ => some (fun _ => true)

end Vive.Core.DropEffects
