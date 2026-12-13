# Byte and word views across imports

The two arms in [the diamond](diamond/source.vive) select the same nominal
type and callable. They expose only the names they import publicly.
Private members remain private after bundling. Changing a dependency must
change the result of the next check. A file import cycle can be valid when
the resolved declarations are independent.

A caller can pass a window of a readonly byte or word view to another
reader. Offsets inside the call are relative to that window. A replacement
provider cannot gain edit access to a readonly view. A private
`import proc` still needs a public implementation if no selected entry
calls it.

The [19 independent outcomes](CASES.json) describe the complete final
buffer and the returned words. A failed checked conversion publishes no
outputs. Earlier completed edits remain visible on either exit. Reference
also observes allocation and owner counts. Native replay checks untouched
result slots on failure, every input byte and adjacent canaries.

The [earlier profile](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/libraries/byte-module-dag) used a restricted loader, inline and shared
emission and vendored sources. The [original refusal list](REFUSALS.json)
and [vendor record](VENDOR.json) document that profile. The current
[replay](README.md#replay) uses the SDK and the shared module loader.
