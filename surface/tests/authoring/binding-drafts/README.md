# Binding-draft behavior packet

Seven independent literal contexts exercise a real Core provider that changes
its retained inputs. The Surface client must preserve its original argument
snapshot, use the exact `[1,0]` formal mapping, accept Err0 as data and guard
an error64 against the explicit `Code=0..63` contract. Invalid entry inputs
must refuse and leave the native output sentinel untouched.

The prototype expectation and values precede the generated source. Compare the
ordinary explicit declaration with the internally drafted declaration, through
both existing call modes, Core admission, Reference and native O0/O2. A matching
generated text is only a control; actual execution remains required.

At `034e3dce7` the development replay passes:28 Reference and 56 native
observations; all 82 commands exit 0, runner/supervisor0. The seven contexts repeat
across explicit/draft × inline/shared and native O0/O2. Eight owned executables
were retired, recovering 131,072 allocated bytes. Prebuilt downstream tool
association remains separate from a clean-room build or full qualification.

No owners, lifecycle inference, effect grants, generic binding, public command,
whole-agent savings or native theorem is covered. The separate
[mapping cost control](../../../authoring/binding-drafts/README.md) loses to
explicit Source; a working generator is not evidence of compression.

[Retained evidence](../../../../docs/research/results/binding-drafts-linux-20261116.json)
includes exact source/cost inputs and saved receipts, with verified private
Release download, inventory, restore and offline inspection.

```sh
.venv/bin/python surface/tests/authoring/binding-drafts/check.py \
  --output /tmp/vive-binding-draft-replay --revision "$(git rev-parse HEAD)" \
  --lake /absolute/path/to/lake
```
