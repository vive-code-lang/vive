-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Embedded.Owner
import ViveProofs.CoreSyntax.File.Complete

/-! Source provenance at the public Core reader boundary. Each
    embedded frame is located by two indexed rows of the same
    source, its parsed declaration and its braced Surface payload. -/
namespace ViveProofs.CoreSyntax.Embedded
open Vive.Source (Declaration embeddedBodies bodyContext)
open Vive.Source.Rows (Row all)

theorem origin (read : embeddedBodies text file env = .ok (module,saved)) (hit : saved.frames[k]? = some item) :
    ∃ p, Headers.Bound text (some file) false env.calls.nominals id p ∧
      Pair text (bodyContext (some file) env p true) k item := by
  obtain ⟨p,initial,walk⟩ := (File.embeddedBodies_iff ..).mp read
  exact ⟨p,initial,pair walk.2 rfl hit⟩

/-- The header precedes the `surface frame` directive. The frame
    tokens are scanned from the braced interval captured there. -/
structure AtRows (text file : String) (d : Declaration) (tokens : Array Vive.Surface.Token)
    (head block : Row) : Prop where
  header : (all text)[head.number-1]? = some head
  directive : (all text)[block.number-1]? = some block
  order : head.number < block.number
  location : d.header.number = head.number ∧ d.header.column = 1 ∧ d.header.file = some file
  declared : ∃ types ws, Unicode.Sentence head.slice.toString.toList ws ∧ Parsed types (File.located (some file) head ws) d
  input : Block text file block tokens

theorem atRows (read : embeddedBodies text file env = .ok (module,saved))
    (hit : (d,ts,shapes) ∈ saved.frames.toList) : ∃ head block, AtRows text file d ts head block := by
  obtain ⟨k,slot⟩ := List.getElem?_of_mem hit
  rw [Array.getElem?_toList] at slot
  obtain ⟨p,bound,i,j,h,r,_,order,head,row,owner,emitted⟩ := origin read slot
  have plain : p.expansion = none := by obtain ⟨_,_,rfl⟩ := bound; rfl
  obtain ⟨raw,block,eq⟩ := emitted.tokens
  have same : ts = raw := by simpa [bodyContext,plain,Vive.Surface.Frame.Logical.privateTokens] using eq
  have earlier := (File.lookup head).1
  have last := (File.lookup row).1
  refine ⟨h,r,by simpa [earlier] using head,by simpa [last] using row,by omega,owner.location,?_,same.symm ▸ block⟩
  obtain ⟨words,lex,decl⟩ := owner
  exact ⟨_,words,lex,decl⟩

end ViveProofs.CoreSyntax.Embedded
