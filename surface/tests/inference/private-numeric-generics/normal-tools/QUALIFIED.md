# Editing one authored numeric template

The existing revision-checked editor can edit the one authored template body;
generated closed instances remain compiler products. No new editor authority or
implementation was needed.

At `628909f4622de3c4c56688144775fbc62ad3b76b`, tools `a6741efad` pass two Source-only
methods with exit 0 in 0.118 seconds. The [frozen forecast](CASES.json) checks:

- Invalid return 255 refuses without publication, preserving exact bytes and
  revision, although it would fit one of the three instantiated domains.
- A valid max-to-min edit publishes a new revision with unchanged public APIs
  and one authored context body; all demanded instances are revalidated.
- An edit using the old revision refuses, and a fresh restore recovers exact
  original bytes and revision.
- Generated clones refuse authored inspection/application with E_ENTRY.
  Original and generated callable API entries refuse S_ENTRY; direct rich
  context for the original template still refuses E_ENTRY.

[Retained evidence](../../../../../docs/research/results/private-template-packages-linux-20261117.json)
includes this separate editor gate. The eight min-result literals in the
forecast have not yet been executed through edited Source/Core/Reference/native.
This is Source/editor/API/context qualification, not edited-runtime, performance
or whole-agent cost evidence. Package body-change execution has its own
[qualification](../package/QUALIFIED.md).
