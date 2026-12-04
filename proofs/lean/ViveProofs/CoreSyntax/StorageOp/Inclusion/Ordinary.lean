-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Inclusion.Targets
import ViveProofs.CoreSyntax.StorageOp.Resolver.Library
import ViveProofs.CoreSyntax.Ebnf.Reference

/-! Protocol, bank and recursive view commands derive the
    ordinary instruction production with their own continuation. -/
namespace ViveProofs.CoreSyntax.StorageOp.Inclusion
open Vive.Core Authored
open Ebnf (Reference Accepts)
open SystemOp (Command)

theorem imported (r : Reference md) (read : Resolver.Imported s ws op)
    (names : Entries (SystemOp.names s.decl) ws) (ends : Targets e) :
    Accepts r.rules (.ref "instruction") (ws ++ e.words) := by
  obtain ⟨_,cmd,_,_⟩ := read
  exact r.library.included r.forms r.edges (cmd.form (cmd.operand_of_mem names)) ends

private theorem system (r : Reference md) (c : Command)
    (m : SystemOp.Meaning (.ofProc d) c (Op.bank b))
    (n : Entries (SystemOp.names d) c.words) (ends : Targets e) :
    Accepts r.rules (.ref "instruction") (c.words ++ e.words) := by
  have named : c.named d := fun _ mem => n _ (.tail _ (List.mem_map_of_mem (f := Prod.snd) mem))
  exact r.system.included r.forms r.edges c (SystemOp.valid_of_meaning c named m) e ends

theorem bank (r : Reference md) (read : Resolver.Bank s ws op)
    (names : Entries (SystemOp.names s.decl) ws) (ends : Targets e) :
    Accepts r.rules (.ref "instruction") (ws ++ e.words) := by
  obtain ⟨_,cmd,rfl⟩ := read
  cases cmd with
  | cleanup => exact system r .cleanup rfl names ends
  | copy dst a src b len =>
    exact system r (.copy _ _ _ _ _) ⟨_,_,_,_,_,dst,a,src,b,len,rfl⟩ names ends
  | save dst v => exact system r (.save _ _) ⟨_,_,dst,v,rfl⟩ names ends
  | restore dst src => exact system r (.restore _ _) ⟨_,_,dst,src,rfl⟩ names ends
  | views dst tree => exact Ebnf.view_included r.forms r.edges (r.views.derive tree) (names.indexed dst) ends

end ViveProofs.CoreSyntax.StorageOp.Inclusion
