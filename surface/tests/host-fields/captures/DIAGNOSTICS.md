# Diagnostic adoption before capture implementation

Root adopts all twelve proposed Source and two authority codes in CASES at
`66ea846ad` before implementation. Preserve original Sources and all manual values.
Late/block/get/bare-copy/capture-from-capture/scalar/text initializers are outside
this leading-field-only profile and reject S_UNSUPPORTED. Ordinary copy, actual,
return and rebind of captured handles reject S_VIEW; duplicates S_DUPLICATE.
Missing/malformed complete public schema authority remains S_TYPE.

The old accessor Source is a stable-value control only; its callbacks do not
implement capture initialization/lifetimes. Only the handwritten Core control
and direct candidate participate in the native capture trace/dynamic cohorts.
LIFO handle clearing is not a Host callback; check typed Core/source maps and
admission separately rather than inventing a native clear counter.
