-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Ordinary.Tree
import Vive.Compiler.Correspondence.Tasks.Ordinary.Source
import Vive.Compiler.Correspondence.Tasks.Ordinary.Branches
import Vive.Compiler.Correspondence.Tasks.Prefix.Read

namespace Vive.Compiler.Correspondence.Tasks.Ordinary
open Core Reference

open Prefix (Landing Values Knows)
open Interleaving (Body)
open Reply (Buffer)
open Observe (ErrorABI)

structure Certificate (c : Expression.Source) (p : Checked) (entry : String) where
  plan : Plan
  source : request c = .ok plan
  body : Body p entry
  result : ErrorABI c
  free : body.proc.decl.capabilities.entry.used = false
  name : body.proc.decl.name = plan.name
  args : body.proc.decl.args.map (·.name) = plan.formals ++ plan.outputs
  width : plan.frame.size = body.proc.decl.args.length
  path : Landing body.proc 0 (enter body.proc plan.frame)
  tests : path.tests = plan.tests
  fork : Fork p body.proc path.pc path.row plan.child
  buffer : Buffer
  tree : Tree p fork.left.proc (capture path.row fork.site.left) plan.rest plan.fore buffer
  receive : Branches body.proc fork.site (buffer.layout plan.child.signature) plan.slots result.words

def certify [DecidableEq Instr] (c : Expression.Source) (p : Checked) (entry : String) :
    Result (Certificate c p entry) :=
  match src : request c with
  | .error why => .error why
  | .ok plan => do
    let body ← Partition.ordinary p entry
    let q := body.proc
    let abi ← Observe.errorABI c
    if base : q.decl.capabilities.entry.used = false ∧ q.decl.name = plan.name ∧
        q.decl.args.map (·.name) = plan.formals ++ plan.outputs ∧ plan.frame.size = q.decl.args.length then
      let path ← Prefix.follow q 0 (enter q plan.frame) q.code.size
      if checks : path.tests = plan.tests then
        let fork ← readFork p q path.pc path.row plan.child
        let ⟨buf,tail⟩ ← readTree p fork.left.proc (capture path.row fork.site.left) plan.rest plan.fore
        let reply ← branches q fork.site (buf.layout plan.child.signature) plan.slots abi.words
        return ⟨plan,src,body,abi,base.1,base.2.1,base.2.2.1,base.2.2.2,path,checks,fork,buf,tail,reply⟩
      throw "the selected guards differ from the declared domains"
    throw "parent signature or capabilities differ from the source layout"

def Certificate.ports (cert : Certificate c p entry) :=
  (delivered cert.fork.site (cert.buffer.layout cert.plan.child.signature)).payload

abbrev Certificate.provided (cert : Certificate c p entry) (v : Values) (args : Slots) :=
  Knows v cert.plan.frame args

end Vive.Compiler.Correspondence.Tasks.Ordinary
