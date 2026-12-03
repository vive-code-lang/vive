-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser
import Vive.C.Service.Body.Objects.Search
import ViveProofs.Renderer.Views.Packed.Host

/-!
# Release profiles of the parsed byte-search helper

A query checked on the portable packed reader has the same result
with the emitted memcpy profile on either detected byte order.
The forward loop also covers both choices of the memchr prelude.
-/
namespace ViveProofs.Renderer.Views.Search

open Vive
open C.Views.Search (Kernel Query)
variable (host : C.ByteIO.Host)

theorem loop (kernel : Kernel) (fast : Bool) (budget : Nat) (state : C.Views.Program.Next) :
    kernel.loop fast host budget state = kernel.loop fast C.Views.Packed.portable budget state := by
  induction budget generalizing state with
  | zero => cases state <;> rfl
  | succ budget ih =>
    cases state <;> simp only [Kernel.loop,Packed.inside host,Packed.advance host,ih]

theorem apply (k : Kernel) (q : Query) (fast : Bool) (budget : Nat) :
    k.apply q fast budget host = k.apply q fast budget := by
  simp only [Kernel.apply,loop host]

theorem profiles {k : Kernel} (found : k.invoke q = some answer) (fast : Bool) :
    k.apply q fast (k.allowance q) host = some answer :=
  (apply host k q fast _).trans (Kernel.profiles found fast)

open C.Service.Body (World)
open C.Storage (Value)
open C.Service.Body.Parser (catalogOfUnit)
open C.Service.Body.Objects (byteSearch byteSearch_issued publishSearch searchQuery)

/-- Both search profiles and every host-order profile implement this
    call through a helper found in the emitted unit's definitions. -/
theorem invoked (u : C.TranslationUnit) (ok : byteSearch (catalogOfUnit u) w alias args = some value) :
    ∃ text ∈ u.definitions, ∃ piece ∈ (("\n" ++ text).splitOn "\n#define ").drop 1,
      ∃ k : Kernel, ∃ q dst reply, C.Views.Search.Parser.bundle piece = some k ∧ k.alias = alias ∧
        searchQuery (catalogOfUnit u).types w args = some (q,dst) ∧
        (∀ fast host, k.apply q fast (k.allowance q) host = some reply) ∧
        publishSearch (catalogOfUnit u).types w dst reply = some value := by
  obtain ⟨k,mem,q,dst,reply,name,request,both,done⟩ := byteSearch_issued ok
  obtain ⟨text,in_,part,segment,parsed⟩ := C.Views.Search.Parser.issued mem
  exact ⟨text,in_,part,segment,k,q,dst,reply,parsed,name,request,
    fun fast host => (apply host k q fast _).trans (both fast),done⟩

end ViveProofs.Renderer.Views.Search
