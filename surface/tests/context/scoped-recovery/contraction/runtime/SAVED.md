# Inspect the completed A run

[check_saved.py](check_saved.py) is an independent stdlib reader for the fixed
`039b41e5f` report. It imports no campaign, receiver, compiler or process helper.
It reconstructs all 176 command records from the manual histories and fixed
paths, compares all 84 complete raw observations, checks twelve exact provider
refusals and verifies the 484 retained files plus eight retirement records.

Root and the author passed normal and optimized saved inspection. The four
[data controls](check_saved_controls.py) reject a Boolean word, overwritten
sentinel, different physical file and CoreFault substituted for SourceTrap;
each follows its unchanged positive. No runtime target is repeated.

```sh
python3 -I -B check_saved.py --artifacts /absolute/selected/run \
  --origin-run /recorded/original/run --origin-root /recorded/repository \
  --output /fresh/inspection.json
```

The recorded prefixes must be explicit. Relocated file lookup never falls back
to live original paths or rewrites the receipt. The selected directory must
contain exactly the report and its 484 reported files. Size, bytes and modes
must match; historical inode identities are not reconstructed. This checks saved
consistency, not execution authentication, native correctness or token costs.
