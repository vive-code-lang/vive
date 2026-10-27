# Checked-source context experiment

The [selection corpus](formats.json) freezes seventeen existing tasks before
adding response formats: all twelve prior scalar/policy/resource selections,
three modular clients, and both roots of the lexical regression. It introduces
no new source syntax, admission rule, runtime operation or Core ABI.

Keep the existing structured JSON response as the default. Add explicit `source`
and optional `auto` formats. A source reply contains the exact complete loaded
Surface source graph, its revision, successful Surface-check status and the same
trust-boundary limitations. It must preserve unused imports/private bodies;
selected signatures are not a replacement for behavior. Core provider bytes and
compiler versions remain outside that graph revision. The response does not
certify Core admission, finalizer behavior or arbitrary native execution.

Validate the whole graph and every selected/expanded function before choosing a
reply; a fallback cannot hide an invalid selection or unrelated source error.
Compare complete serialized UTF-8 reply lengths for `auto`, retaining structured
on ties. This is a deterministic bounded heuristic without a tokenizer runtime
dependency, not a token guarantee. Report both tiktoken encodings afterwards.

Independent checks must recover exact files, preserve distinct nominal names,
refuse invalid selections in every format, bind dependency-body changes, retain
resource/provider limits and prove read-only operation. Reconstruct returned
files in a fresh directory and compare API/lowering with the original snapshot.
Unit checks also cover Unicode source and a large unrelated-body selection.

Count exact requests and replies for all seventeen tasks. Compare with the same
plain-source control and retain all losses; selected/body formats are not agent
success measurements. Count any shared provider source equally. Keep old reports
unchanged and pin new counting inputs separately. No token win, whole-agent
saving or minimum Surface/Core gate follows merely from adding a format.

Implementation `15dc1dd2` passes seven dedicated regression groups and all 193
Surface unit groups. The [seventeen-task measurements](../../authoring/context-cost.md#checked-source-format-follow-up)
retain exact exchanges, byte choices, both tokenizers and all small-file losses.
The source reconstruction check compares the resolved structured context from
freshly written returned files; it does not claim a new native execution result.
