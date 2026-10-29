# Lexical module admission review

The bounded read-only Claude Opus 5.5 review used maximum effort and no tools,
execution, board history or write access. Its advice is distinct from the
following locally reproduced checks. Default CLI admission remains closed at
this checkpoint; D60/C59 still requires its public receiver gate.

| Concern | Disposition and evidence |
| --- | --- |
| Experimental label accidentally admits grammar | The internal flag gates parsing and requires the module parser. Ordinary scalar, forwarding and nested parsing stays unchanged. |
| Import/routing code overlooks a lexical node | Explicit `has_lexical` checks run before linking and old body elaboration. Ten scope cases and three import cases are frozen in `cases.json`. |
| New wrapper falls into scalar/export paths | The wrapper supplies the existing private-unit interface. API, native entry and missing-unit controls return structured refusals. It does not make the unit public. |
| Missing spans and call locations | The parsed node carries its entire declaration span. Every context format includes incoming-role and call coordinates separately from semantic contracts. CRLF, tabs and a preceding multibyte comment preserve exact character positions. |
| Source-map fallback conceals a missing origin | Initial literal cleanup now has explicit origins for both edges. Every emitted row uses a required origin; deleting one fails instead of attributing it to an unrelated call. Prefix line offsets come from the actual prefix. |
| Empty header silently changes old return semantics | Rewriting each of the four scoped nested positive fixtures with `finish()` gives a lexical syntax refusal. Their old bare-list returns do not become explicit outer exits. This finite corpus is not a proof about every future grammar extension. |
| New elaborator compared only with itself | Module checks retain the independent frame boundary and native value observations. The e40c443c replay preserves all qualified command observations and all eight earlier C files per spelling. Parser factoring alone is not the behavioral oracle. |
| Scope diagnostics differ from the isolated probe | Module scope deliberately uses `S_BODY_SCOPE`; absent providers use `S_LIBRARY`, and unreadable imports use `S_IMPORT`. All seventeen frozen semantic/source refusals keep their codes. Malformed scalar headers may have a different diagnostic only with the internal gate on. |
| Return-field order or a rename swaps words | Explicit return lists denote membership, not a new positional order. Result fields are canonical by name. Qualified provider edits and source output swaps retain same-type, wrong-value controls; fresh renamed outputs require explicit repair. |
| Provider edits escape the source snapshot | Deliberate limit: the Surface revision binds source bytes, not provider behavior. The retained stale-provider reorder is Core-admitted but observably wrong. No dependency-freshness guarantee is claimed. |
| Oversized source override bypasses the file budget | Not reproduced. The lexer independently rejects the override at 64 KiB. A regression covers a short disk file plus oversized override, captured override text, and a disk edit during elaboration. No redundant implementation change was made. |
| Symlink or private issuer confusion | A logical in-root symlink read detects retargeting during elaboration. The public loader resolves its entry path before reading; this does not promise preservation of the caller's entry alias. Private issuers are unavailable both as header selectors and calls. |
| Literal parser drift | `0`, `00` and `4294967295` agree with the older raw-word grammar. Overflow is rejected with the lexical profile's `S_LEX_WORD` diagnostic; the old profile retains `S_BODY_WORD`. |

The review suggested reusing the older body wrapper. A separate small wrapper
keeps the two return semantics explicit while retaining the same checked-unit
interface; the routing, scope, context and host-refusal tests cover that choice.
No Core source or runtime policy changed. Syntax admission, imports, host grants,
provider freshness and physical I/O evidence remain separate decisions.
