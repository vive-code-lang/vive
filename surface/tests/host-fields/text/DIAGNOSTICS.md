# Diagnostic adoption before text implementation

Root adopts all ten proposed Source refusal codes and three authority codes at
`1ba9643bd` before implementation. Preserve original Sources/manual values and
proposals. Text storage, ordered comparison, scalar-context text indexing and
additional host/text indices remain S_UNSUPPORTED. Mixed text/word and Bool
indices are S_TYPE; unanchored index types S_INFERENCE; a contextual position
above u64 S_CONSTANT. Source string literals retain the existing lexer S_SYNTAX.
Missing/malformed exact transitive schema authority remains S_TYPE.

Only direct ==/!= operands gain internal text handles. Existing scalar paths,
public transport and child-value fences stay intact. Unequal is returned Bool0;
trap is no result, not returned false. Err-to-Bool trap normalization evaluates
its Nonzero guard even though its local is unused. Same-path spelling supplies
no purity or identity-fold guarantee. No output-derived oracle adoption yet.
