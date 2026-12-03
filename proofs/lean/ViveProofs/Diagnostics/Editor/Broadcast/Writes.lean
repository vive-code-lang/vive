-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Broadcast.Scan

/-! Conditional writes to the client stream and the complete notification destination set. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Broadcast
open Vive.Editor State Returned
open Lean (Json)

def destinations (old : Issues) (s : Server) (targets : Set) :=
  Std.HashSet.ofList (s.published.keys ++ old.keys ++ targets.toList)

def differs (a b : Issues) (uri : String) := entries a uri != entries b uri

def wanted (old : Issues) (s : Server) (targets : Set) (uri : String) := targets.contains uri || differs old s.published uri

def notification (s : Server) (uri : String) : Lean.JsonRpc.Notification Json :=
  ⟨"textDocument/publishDiagnostics",s.publication uri (entries s.published uri)⟩

def announce (s : Server) (out : IO.FS.Stream) (uri : String) := out.writeLspNotification (notification s uri)

def checkSend (s : Server) (out : IO.FS.Stream) (old : Issues) (targets : Set) (uri : String) (_ : Unit) : IO (ForInStep Unit) := do
  if wanted old s targets uri then announce s out uri
  return .yield ()

/-- Each consecutive write to the stdio notification stream for this refresh. -/
inductive Writes (s : Server) (out : IO.FS.Stream) (old : Issues) (targets : Set) : List String → IO.RealWorld → IO.RealWorld → Prop
  | end_ : Writes s out old targets [] u u
  | skip (quiet : ¬wanted old s targets uri) (rest : Writes s out old targets xs u v) : Writes s out old targets (uri :: xs) u v
  | post (dirty : wanted old s targets uri) (one : Returned (announce s out uri) u () w)
      (rest : Writes s out old targets xs w v) : Writes s out old targets (uri :: xs) u v

theorem writes (run : Returned (forIn xs () (checkSend s out old targets)) u () v) : Writes s out old targets xs u v := by
  induction xs generalizing u with
  | nil => cases (given.mp run).2; exact .end_
  | cons uri xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨move,w,log,rest⟩ := then_.mp run
    simp only [checkSend,proceed] at log
    split at log
    · rename_i wanted_
      obtain ⟨⟨⟩,t,sent,log⟩ := then_.mp log
      obtain ⟨rfl,rfl⟩ := given.mp log
      exact .post wanted_ sent (ih rest)
    · rename_i silent
      obtain ⟨rfl,rfl⟩ := given.mp log
      exact .skip silent (ih rest)

theorem Writes.sent (run : Writes s out old targets xs u v) (need : wanted old s targets uri) (mem : uri ∈ xs) :
    ∃ a b, Returned (announce s out uri) a () b := by
  induction run with
  | end_ => simp at mem
  | skip silent _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · contradiction
    · exact ih tail
  | post _ sent _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_,_,sent⟩
    · exact ih tail

theorem queued (h : wanted old s targets uri) : uri ∈ (destinations old s targets).toList := by
  simp only [destinations,Std.HashSet.mem_toList,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList,
    List.contains_iff_mem,List.mem_append,Std.HashMap.mem_keys]
  simp only [wanted,Bool.or_eq_true] at h
  rcases h with marks | diff
  · exact .inr marks
  by_cases next : uri ∈ s.published
  · exact .inl (.inl next)
  by_cases init : uri ∈ old
  · exact .inl (.inr init)
  simp only [differs,entries,Std.HashMap.getD_eq_fallback next,Std.HashMap.getD_eq_fallback init] at diff
  contradiction


end Broadcast

end ViveProofs.Diagnostics.Editor
