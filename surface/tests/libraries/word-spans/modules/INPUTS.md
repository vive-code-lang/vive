This independent packet follows contract51e628bb7 / issue#373. It freezes
signatures, canonical APIs, behavior references and refusal policy before the
compiler change. Root authors all Source bodies after this freeze. No Source
parser/checker/emitter or Core/native target supplied these inputs or answers.
The declaration-only .vive inventories are not passing programs.

The main graph has exactly source.vive (module word_client) importing
word_library.vive (module word_library) as lib. Both modules must expose actual
public defined Words/view functions. Scalar contracts and outcome payloads use
the library's exact public Index/Value/Code/Read/Reuse identities. The private
Small domain, Measure outcome, read_private helper and read_at/count_words Core
prototypes remain inaccessible to the client. All function parameters named
words/input use one explicit incoming readonly builtin Words root, never a
nominal scalar of that spelling. Forwarding declarations are excluded.

Client policy, with ordinary explicit wrapper bodies:

- scalar_window returns lib.length(input[first..last]).
- read_window returns lib.read_helper(input[first..last],index).
- nested returns lib.nested_helper(input[first..last],inner_first,inner_last,index).
- reuse_parent matches lib.choose(input[first..last],mode), then calls
  lib.length(input) on the original root. Return named Reuse.Err(code,parent_count)
  or Reuse.Ok(value,parent_count), preserving the selected payload and parent size.
- guard_window returns lib.guarded(input[first..last],mode).
- ordered returns lib.indexed(input[first..last],lib.later(mode)?).
- provider_window returns lib.read_provider(input,first,last,index).
- whole_control returns lib.read_helper(input,index), with no child window.

Library policy is the delivered helper algorithm with explicit public wrappers:
length matches count_words(words), mapping Err to0 and Ok to its count;
read_private returns read_at(words,index), and public read_helper calls it.
nested_helper calls read_private(words[inner_first..inner_last],index), so nested
coordinates are relative to the incoming child. choose returns Result.Err0 for
mode0 and Ok7 otherwise. guarded converts mode through private Small0..1 and then
to Value. indexed returns Result.Ok(Value(index)). later first checks Small(mode),
then returns Result.Err0 for0 and Ok0 for1. Public read_provider calls private
read_at(words[first..last],index), preserving the exact provider-window path.
The two provider bodies are copied byte-for-byte from ../helpers/provider.vive;
this packet introduces no numerical provider algorithm.

CASES.json selects nine exact reused helper histories, with no copied or newly
calculated numerical answers. Resolve every reuse against the named original
row. Preserve its backing, host begin/end, scalar inputs, selected values/tags,
ordinary trap status, native publication and complete final backing. The module
entry changes only its nominal contract spelling, as frozen in APIS.json.
These nine imported-wrapper runs will be new module integration observations,
not nine new numerical holdouts or a rerun of the old Core baseline.
The separate provider_window route reuses H03 again and is not a tenth unique
history. Whole-root C03 and provider-free C02 are separate reused controls.

The provider-free graph uses source-only/source.vive importing
source-only/word_only_library.vive as lib. Its run returns
lib.always_false(input[first..last]); the public library helper returns false.
It declares no Core prototypes and selects no Core provider. The nominal controls
retain exact existing source-cases.json objects by reference. Whole-root C03 keeps
its old behavior under the selected canonical client signature. Neither grants
new window permission beyond the independently selected module slice.

REFUSALS.json is independent policy, not observed diagnostics or a passing
receiver. Root authors concrete negative Source actors after this freeze using
the named declaration changes. Preserve the original F07 import-extra refusal:
its library has no public defined Words API and still does not qualify. Original
parsed groups must be checked before linking/expansion; Linked rechecks must
reconstruct complete current partitions even without count loops. No boolean
approval or omitted source text can authenticate an arbitrary hand-built object.

All execution is unrun at this freeze. Existing helper/Core baselines are reused
explicitly, not newly qualified here. No count-loop, extra-import, resource/host,
Bytes mixture, mutable/stored/returned view, Core instruction, ABI, Fault cleanup,
native theorem, performance or whole-agent minimum2x claim follows.
