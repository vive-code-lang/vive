# Native export groups

Frozen independent Source/C packet for #405; production group mode is not yet
implemented. Read [the contract](CONTRACT.md) for exact command and output shape.
Twenty-two manually authored assertions cover scalar/Bool/Result/readonly bytes
and a two-module graph. Repeated modes and optimization levels reuse these
answers. Root reviewed the scratch packet by Codex-NativeGroupCases before
implementation; no target execution or compiler-derived expected values.

Next: implement Source-only groups with existing checked exports and generated
headers, then execute independent C consumers and frozen refusal controls.
Existing single-entry provider builds and all native trust boundaries remain.
