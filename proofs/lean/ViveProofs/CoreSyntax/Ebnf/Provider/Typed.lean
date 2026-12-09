-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Provider.Properties
import ViveProofs.CoreSyntax.Ebnf.Provider.Declaration

/-! After signature and effect typing, the native target's
    name check suffices for the complete storage-foreign derivation. -/
namespace ViveProofs.CoreSyntax.Ebnf.Provider
open Physical.Provider (Typed)

theorem lexical_of_typed (typed : Typed v f d b p) (shape : Header.Foreign words b)
    (target : Target b.target) : Lexical b := by
  refine ⟨⟨_,typed.name⟩,target,?_,?_,?_⟩
  · intro s source
    have c := typed.callback
    rw [source] at c
    generalize p.callback = cb at c
    cases c with
    | some item =>
      obtain ⟨names,args,src,_⟩ := item
      refine ⟨⟨_,args,src⟩,?_⟩
      intro key member
      rw [names,List.map_take,typed.parameters] at member
      obtain ⟨f,mem,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take member)
      cases shape with
      | provider _ _ frame | region _ _ frame => exact frame.names mem
  · rintro ⟨instant,spec⟩ source
    obtain ⟨_,_,_,ok⟩ := typed.effectSyntax shape source
    exact ok
  · intro spec source
    have h := typed.abi
    rw [source] at h
    generalize p.cCall? = call at h
    cases h with
    | some read =>
      obtain ⟨⟨n,args⟩,app,_⟩ := Vive.Core.Result.bind_ok read
      exact ⟨n,args,Types.typeApplication_iff.mp app⟩

theorem Rules.typed (r : Rules g) (form : Header.Foreign words b)
    (emitted : Typed v f d b p) (target : Target b.target) :
    Declaration g (ProcedureLine.visibility hidden ++ words) b :=
  let lex := lexical_of_typed emitted form target
  ⟨hidden,words,rfl,form,lex,r.provider form lex⟩

end ViveProofs.CoreSyntax.Ebnf.Provider
