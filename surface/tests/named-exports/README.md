# Named callable composition

The development `emit-core-export` command accepts `--export-name NAME` to
choose the public Core entry. Existing calls still emit `surface_export` with
their original source maps and ABI. Naming an export does not rename the Surface
function or change its API fingerprint. Named shared emission makes generated
helpers private and avoids collisions with the chosen public name.

```sh
./surface/vive emit-core-export surface/tests/named-exports/left.vive \
  --entry left --export-name left_entry --calls shared --output /tmp/left.vive
```

The [contract](PROTOCOL.md), eight helper cases and 234 literal combinations of
the two actual application modules were frozen at `02b0ca13`. Five new unit
groups pass, and ordinary Core admits the initial two-module inline/shared
clients. Eight default source/map pairs are byte-identical to the frozen
preimplementation compiler. Full Reference/native execution remains pending;
this is not yet qualification or a token-efficiency claim.

The initial diagnostic controls confirmed two separate collisions: duplicate
`surface_export` names and, after changing only those headers, duplicate shared
`surface_fn_1` helpers. Private helpers resolve in their own generated source
module. A public name such as `surface_fn_1` is supported by selecting another
helper name. Invalid names, unsupported CLI commands and a public provider
name collision reject without writing output or map files.

Default bytes and interfaces remain controls. New paired documentation and
independent application replay must accompany qualification before the project
relies on this route.
