# Checked mutable byte-library reuse

A normal client can import one import-free byte library and call explicit public
wrappers with canonical library types:

```vive
import byte_reborrow as policy;
pub recover(edit input:Bytes,first:policy.Index,last:policy.Index,value:policy.Value)
    ->Result[policy.Byte,policy.Code] {
    return policy.recover(input,first,last,value);
}
```

Both modules need an actual public defined incoming builtin Bytes API. Private
helpers/prototypes remain private. View/edit modes stay explicit and readonly
loans retain real checked frames/adapters. Original graph admission and Linked
partition reconstruction inspect all declarations, even without count loops.
The private canonical binding map delegates mutable calls to the existing exact
retained mutbytes checker. Existing pure-readonly modules/forwarders are unchanged;
static forwarding in a mutable module graph remains excluded.

The [inputs](INPUTS.md) and [packet](CASES.json) freeze six APIs and twelve refusal
recipes before implementation. The library/provider are exact copied inputs;
the twelve manual effects and separate native empty case are explicit reuses,
not new independent holdouts. The earlier handwritten Core baseline is reused
with unchanged captured tool identities and is not re-executed or recounted.

| New client execution | Observations |
| --- | ---: |
| Both requested routes, Reference | 24 |
| Native O0/O3 behavior | 48 |
| Separate null-backed empty extent | 4 |

The original eight-method Source pass claim was incorrect; see the
[qualification erratum](ERRATUM.md). A corrected original-scope receiver now
passes eight methods normal/-O against exact prior compiler `24a31f2b7`, covering
visibility, nominal/capability/raw and actual byte original/Linked authority.
The independently run 72 adjacent methods and 81 units passed normally. A separate accepted
Source-only variant exposes a readonly Source helper and view/edit client calls;
it adds no runtime rows or readonly Result provider prototype.

The preimplementation RED run is retained. The first post-patch run passed all
contracts except a harness assertion expecting False from the no-count helper;
that unchanged helper has always returned None. The corrected expectation and
[diagnostic note](DIAGNOSTICS.md) retain that failure without changing code,
fixtures, APIs or behavior answers.

Runtime receipts are initially at `/tmp/vive-mutable-byte-modules-1113`. They
hold `9b70a6027` plus the retained three-file compiler patch, not clean-commit
provenance. No Core build, ABI, reviewed lock or native optimizer adoption changed.
All 28 owned native outputs were retired: 474,672 summed logical bytes. Shared
active Core caches remain; no Rust outputs were produced. Public dependency/edit
histories pass four events / 14 CLI calls at `24a31f2b7`, including actual imported
body editing and stale client revision refusal; no post-edit runtime is claimed.
See [retained evidence](EVIDENCE.md) for the separate durable receipt gate. General modules,
resources, escaping views, native refinement and minimum whole-agent 2× remain open.
