"""Exercise checked result-field placement at its real native call boundary."""
import os
from pathlib import Path
import re


def check_results(native, cc, flags, tmp, run):
    fixture = Path(__file__).with_name("result-fields.vive")
    cases = (("produce", True), ("produce_recursive", True), ("stage_written", False),
             ("stage_after_call", False), ("stage_dropped", False))
    for name, direct in cases:
        source = tmp / "result-probe.vive"
        source.write_text(f"""import "{os.path.relpath(fixture, tmp)}" as fields (Packet, {name})
pub proc run in mode:word result?:word ok mode result err mode
  locals source:owner packet:Packet item:owner
  owner.from source mode else failed
  call {name} source mode packet else refused
  unpack packet item
  owner.load result item 0 else release_item
  drop item
  return ok
refused:
  owner.load result source 0 else release_source
  drop source
  add result result 10
  return ok
release_item:
  drop item
  return err
release_source:
  drop source
failed:
  return err
end
""")
        unit = run(native, "export", source, "run", "vive_results")
        (tmp / "result-unit.c").write_text(unit)
        # The root accepts only hosted words. Its one worker taking a nominal
        # output exposes the internal record bytes that hosted callers cannot see.
        targets = re.findall(r"bool (\w+)\(vv_owner \*restrict a0, uint64_t (\*restrict )?a1, "
                             r"(vv_type_\d+) \*restrict a2\) \{\n(.*?)\n\}", unit, re.S)
        assert len(targets) == 1, (name, len(targets))
        target, mode_ptr, record, body = targets[0]
        assert bool(re.search(r"&\(?\(\*a2\)\.f0\b", body)) == direct, (name, body)
        harness = tmp / "result-driver.c"
        harness.write_text(f'#include "result-unit.c"\n#define RECORD {record}\n#define WORKER {target}\n'
                           f'#define RECURSIVE {int(name == "produce_recursive")}\n'
                           f'#define MODE(m) {"&" if mode_ptr else ""}(m)\n'
                           + Path(__file__).with_name("result_fields.c").read_text())
        binary = tmp / "result-driver"
        run(cc, *flags, harness, "-o", binary)
        run(binary)
