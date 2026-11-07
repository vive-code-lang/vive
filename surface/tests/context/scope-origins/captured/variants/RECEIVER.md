# Complete-reply receiver

[receiver.py](receiver.py) compares each healthy reply with the unchanged full
manual positive envelope. Fault replies use the complete frozen template with
only its single named installation slot filled from [identities.json](identities.json).
The packet's future null slots and proposed input paths remain unchanged.

Admission checks the complete byte frame before extracting facts: exact request,
exit zero, empty stderr, one final LF and the unchanged 16 KiB cap. Type-sensitive
comparison retains every runtime field, loaded member, dependency and fact.
Fault results must contain exactly the three selected refusal fields; a wrong
earlier failure or partial success cannot satisfy the expected refusal.

Root and the author each passed 180 refusal controls in both Python modes,
alongside healthy literals, six fault positives and six complete exact-cap
frames. All process, encoding, language/member execution, write and network
guards stayed zero. The initial author's constructor failure is retained:
an internal tuple path needed a list for the JSON-only comparator; no expected
reply changed.

Run `check_receiver.py --root /absolute/vive --output /fresh/report.json` with
normal Python and `-O`. These data-only checks establish no worker freshness,
intervention telemetry or independently counted query processes. Encoding,
controller review and twelve paired worker observations remain unrun.
