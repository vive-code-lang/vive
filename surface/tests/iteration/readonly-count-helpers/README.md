# Read-only count helper integration

Matched Source programs differ only in prefix's while/index versus counted-loop
body. Both import the exact same vendored production std.vector and call its
real get provider with the retained caller-owned Vector view. No production
library refactoring is required by this packet.

Ten literal histories cover empty and zero endpoints, first/last/duplicate hits,
a missing key, genuine get Err over a too-long prefix, early return before a
MAX endpoint reaches invalid work, immediate refusal over empty/MAX, and later
push/pop mutation after an early hit. The owner is finalized once after all
contents have been popped. Failed search is distinct from missing search.

The scalar report has four words. Hit contains index, actual popped-content
fingerprint and original length. Absent and ReadFailed contain the actual
content fingerprint and length. Before/after helper lengths must match, and
an actual hit is read again and compared to the key. Finite known popped words
use base257 with prefix1; the literal tuples are authored before execution.

INPUTS.json pins production/vendor equality, Source actors, provider, model,
runtime header and unchanged c759 allocation/free observer. prepare-only is the
default; Root owns all targets and supplies full source/tools/packet pins:

```sh
python3 check.py --root /absolute/vive --output /tmp/fresh-count-view-run \
  --revision FULL_SOURCE --tools-source FULL_TOOLS --packet-revision FULL_PACKET \
  --lake /absolute/lake --cc /usr/sbin/cc --execute
```

Forecast: 36 commands, 40 Reference observations, 80 native observations,
4 actual maps and 8 owned ELF hosts retired after full success. Ten independent
histories are reused across treatments, call modes and O0/O2. Original find
histories and their earlier receipts receive no new qualification credit.
No target/compiler/prepare was run by the helper. The always-successful len Err
edge remains unexecuted; no size, speed, token or proof claim is made.
