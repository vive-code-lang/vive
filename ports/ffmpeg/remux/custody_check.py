"""Check custody and the host permission boundary in the Matroska packet-copy driver."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]

# Each bad client imports the production types and procedures. The sources include
# realistic refusal edges so a different error cannot accidentally satisfy a case.
REJECTED = {
    "map_before_header": ("""proc bad in p:RemuxPending c:RemuxConfig d:word m?:RemuxMapped ok d m err p c d
  call remux_map p c d m ?
  return ok
end""", "expected RemuxWriter, found RemuxConfig"),
    "write_without_map": ("""proc bad in p:RemuxPending i?:RemuxInput w?:RemuxWriter s?:RemuxShell ok i w s err i w s
  call remux_write p i w s ?
  return ok
end""", "expected RemuxMapped, found RemuxPending"),
    "retry_refused_write": ("""proc bad in p:RemuxMapped i?:RemuxInput w?:RemuxWriter s?:RemuxShell ok i w s err i w s
  call remux_write p i w s -> done retry
retry: call remux_write p i w s -> done done
done: return ok
end""", "'p' is not definitely live"),
    "free_populated_shell": ("""proc bad in p:RemuxPending ok - err -
  call remux_free p ?
  return ok
end""", "expected RemuxShell, found RemuxPending"),
    "close_origin_while_pending": ("""proc bad in i:RemuxInput s:RemuxShell p?:RemuxPending n?:word key?:word why?:word ok p n key err i s why
  call remux_read i s p n key why -> has none
has: call remux_close_input i -> done done
done: return ok
none: return err
end""", "'i' is not definitely live"),
    "close_writer_while_mapped": ("""proc bad in p:RemuxPending w:RemuxWriter d:word m?:RemuxMapped e?:RemuxEnded ok d m e err p w d
  call remux_map p w d m else refused
  call remux_trailer w e -> done done
done: return ok
refused: return err
end""", "'w' is not definitely live"),
    "trailer_twice": ("""proc bad in w:RemuxWriter e?:RemuxEnded ok e err e
  call remux_trailer w e -> again again
again: call remux_trailer w e -> done done
done: return ok
end""", "'w' is not definitely live"),
    "leave_pending_on_error": ("""proc bad in p:RemuxPending ok - err -
  return err
end""", "'p' must be vacant"),
    "drop_pending_without_host": ("""proc bad in p:RemuxPending ok - err -
  drop p
  return ok
end""", "'RemuxPending' has no implicit disposer"),
    "forge_mapped_handle": ("""proc bad in i:word o:word p:word m?:RemuxMapped ok m err i o p
  pack m i o p
  return ok
end""", "record 'RemuxMapped' is private to its module"),
}


def run(argv, reason=None):
    result = subprocess.run(argv, capture_output=True, text=True)
    if reason is None:
        result.check_returncode()
    elif result.returncode != 1 or reason not in result.stderr:
        raise AssertionError((argv, reason, result.returncode, result.stdout, result.stderr))
    return result


def check(bin_dir):
    driver, module = HERE / "driver.vive", HERE / "mux.vive"
    accepted = run([bin_dir / "vive", "check", driver]).stdout.strip()
    rejected = {}
    with TemporaryDirectory(prefix="vive-remux-types-") as tmp:
        directory = Path(tmp).resolve()
        for name, (body, reason) in REJECTED.items():
            source = directory / f"{name}.vive"
            source.write_text(f"import {os.path.relpath(module, directory)}\n\n{body}\n")
            result = run([bin_dir / "vive", "check", source], reason)
            rejected[name] = result.stderr.strip().replace(str(source), source.name)
    export = [bin_dir / "nativeC", "export", driver, "remux", "vive_remux"]
    trust = "requires host trust for declaring module"
    for auth in ([], ["--trust-foreign-module", driver]):
        run(export + auth, trust)
    generated = run(export + ["--trust-foreign-module", module]).stdout
    assert "bool vive_remux(" in generated
    return {"driver": accepted, "rejected": rejected,
            "native_export": {"authorized": "remux/mux.vive", "no_permission": "rejected",
                              "permission_for_driver_only": "rejected"}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=ROOT / "core/.lake/build/bin")
    args = parser.parse_args()
    print(json.dumps(check(args.bin_dir.resolve()), indent=2))
