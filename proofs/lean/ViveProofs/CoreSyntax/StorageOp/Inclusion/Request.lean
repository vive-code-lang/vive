-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Inclusion.Ordinary
import ViveProofs.CoreSyntax.Ebnf.StorageProc.Request
import ViveProofs.CoreSyntax.Ebnf.StorageProc.Reference

/-! Operand selection in a projected frame. The same lexical
    scope condition supplies both typed values and request operands. -/
namespace ViveProofs.CoreSyntax.StorageOp.Inclusion
open Vive.Core
open Ebnf (Reference Accepts)
open Ebnf.StorageProc

private theorem selected (names : NamesOn (.ofProc d) ws) (hit : Index (SystemOp.names d) raw i)
    (mem : raw ∈ ws := by simp) : Place raw := names _ mem _ ((SystemOp.place_iff d).mpr hit)

private theorem input (names : NamesOn (.ofProc d) ws) (arg : Argument (SystemOp.names d) w x)
    (mem : w ∈ ws := by simp) : Request.Input w := by
  cases arg with
  | place _ hit => exact .inl (selected names hit mem)
  | literal read bound => exact .inr ⟨_,read,bound⟩

theorem request (r : Reference md) (form : Request.Form ws) (ends : Targets e) :
    Accepts r.rules instruction (ws ++ e.words) :=
  .right (.right (.seq (.right ((Request.form_iff r.procedureRules r.views).mpr form)) (ends.derives r.edges)))

theorem bank_on (r : Reference md) (read : Resolver.Bank (.ofProc d) ws action_)
    (names : NamesOn (.ofProc d) ws) (ends : Targets e) : Accepts r.rules instruction (ws ++ e.words) := by
  obtain ⟨_,cmd,rfl⟩ := read
  cases cmd with
  | cleanup => exact .left (r.system.included r.forms r.edges .cleanup (by simp [SystemOp.Command.valid,SystemOp.Command.fields]) e ends)
  | copy dst a src b len =>
    exact request r (.copy (selected names dst) (input names a) (selected names src) (input names b) (input names len)) ends
  | save dst v => exact request r (.save (selected names dst) (input names v)) ends
  | restore dst src => exact request r (.restore (selected names dst) (selected names src)) ends
  | views dst tree => exact request r (.view (selected names dst) tree) ends

private theorem protocol (read : Protocol.Command (SystemOp.names d) ws action_) (names : NamesOn (.ofProc d) ws) :
    Protocol.Form ws ∨ Request.Form ws := by
  obtain ⟨lib,verb,args,rfl,rule⟩ := read
  cases rule
  case publish x => exact .inl (.publish x)
  case channel one =>
    cases one
    case send hit | recv hit | trySend hit | tryRecv hit => exact .inr (.channel (by decide) (selected names hit))
    all_goals exact .inl (.action (by decide))
  all_goals exact .inl (.action (by decide))

theorem imported_on (r : Reference md) (read : Resolver.Imported (.ofProc d) ws action_)
    (names : NamesOn (.ofProc d) ws) (ends : Targets e) : Accepts r.rules instruction (ws ++ e.words) := by
  obtain ⟨_,cmd,_,_⟩ := read
  rcases protocol cmd names with ordinary | projected
  · exact .left (r.library.included r.forms r.edges ordinary ends)
  · exact request r projected ends

end ViveProofs.CoreSyntax.StorageOp.Inclusion
