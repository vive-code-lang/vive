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
    "write_without_map": ("""proc bad in p:RemuxPending i?:RemuxInput w?:RemuxWriter s?:RemuxShell prev:word ok i w s prev err i w s prev
  call remux_write p i w s prev ?
  return ok
end""", "expected RemuxMapped, found RemuxPending"),
    "retry_refused_write": ("""proc bad in p:RemuxMapped i?:RemuxInput w?:RemuxWriter s?:RemuxShell prev:word ok i w s prev err i w s prev
  call remux_write p i w s prev -> done retry
retry: call remux_write p i w s prev -> done done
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


# Signed comparisons here use ordinary Python integers, independent of Core's
# unsigned-word ordering. Each client also checks the updated per-stream clock.
TIMING_CLIENT = """proc input_clock in next:word pts:word dts:word lead:word duration:word audio:word field:word current:word following:word refuse:word out?:word ok = out err =
  locals observed:word
  call remux_dts_step next pts dts lead duration audio field observed else rejected
  eq refuse 0 ?
  eq observed current ?
  eq next following ?
  jump passed
rejected: eq refuse 1 ?
passed: set out 1
  return ok
end

proc output_clock in previous:word pts:word dts:word nonstrict:word wanted_pts:word wanted_dts:word refuse:word out?:word ok = out err =
  call remux_mux_times previous pts dts nonstrict else rejected
  eq refuse 0 ?
  eq pts wanted_pts ?
  eq dts wanted_dts ?
  eq previous wanted_dts ?
  jump passed
rejected: eq refuse 1 ?
passed: set out 1
  return ok
end
"""


def timing_cases(compiler, source):
    none, maximum = -(1 << 63), (1 << 63) - 1
    demux = {
        "first_reordered": ([none, 0, none, 83333, 41000, none, 41667], [-83333, -42333]),
        "ignore_reordered_pts": ([-42333, 125000, none, 83333, 41000, none, 41667], [-42333, -1333]),
        "resume_known_dts": ([-1333, 42000, 0, 83333, 41000, none, 41667], [0, 41000]),
        "no_pts_uses_lead_and_fields": ([none, none, none, 80000, none, none, 42000], [-80000, -38000]),
        "audio_frame_duration_zero": ([none, 0, 123, 0, 55, 0, 99], [123, 123]),
        "sub_microsecond_duration": ([none, 10, none, 0, 0, none, 40000], [10, 10]),
        "reserved_timestamp": ([none, none + 1, none, 1, 0, none, 0], None),
        "next_overflow": ([none, 0, maximum, 0, 1, none, 0], None),
    }
    mux = {
        "negative_b_frame": ([none, 125, -83, 1], [125, -83]),
        "missing_dts_resets_last": ([64, 77, none, 1], [77, none]),
        "absent_pts_stays_absent": ([64, none, 32, 1], [none, 64]),
        "backward_audio": ([64, 32, 32, 1], [64, 64]),
        "equal_allowed": ([64, 64, 64, 1], [64, 64]),
        "strict_equal": ([64, 64, 64, 0], [65, 65]),
        "inverted_first": ([none, 30, 50, 1], [30, 30]),
        "inverted_middle": ([40, 30, 50, 1], [41, 41]),
        "inverted_above": ([100, 30, 50, 1], [100, 100]),
        "presentation_ahead": ([64, 101, 32, 1], [101, 64]),
        "signed_floor": ([-4, -5, -7, 1], [-4, -4]),
        "strict_overflow": ([maximum, maximum, maximum, 0], None),
        "median_overflow": ([maximum, 30, 50, 1], None),
    }
    for entry, cases in (("input_clock", demux), ("output_clock", mux)):
        for name, (operands, expected) in cases.items():
            values = [*operands, *(expected or [0, 0]), int(expected is None)]
            args = [str(v % (1 << 64)) for v in values]
            result = json.loads(run([compiler, "run", source, entry, *args]).stdout)
            assert result == {"status": "ok", "result": 1}, (name, values, result)
    return {"input_clock": list(demux), "output_clock": list(mux)}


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
        header = f"import {os.path.relpath(module, directory)}\n\n"
        timing = directory / "timing.vive"
        timing.write_text(header + TIMING_CLIENT)
        clocks = timing_cases(bin_dir / "vive", timing)
        for name, (body, reason) in REJECTED.items():
            source = directory / f"{name}.vive"
            source.write_text(header + body + "\n")
            result = run([bin_dir / "vive", "check", source], reason)
            rejected[name] = result.stderr.strip().replace(str(source), source.name)
    export = [bin_dir / "nativeC", "export", driver, "remux", "vive_remux"]
    trust = "requires host trust for declaring module"
    for auth in ([], ["--trust-foreign-module", driver]):
        run(export + auth, trust)
    generated = run(export + ["--trust-foreign-module", module]).stdout
    assert "bool vive_remux(" in generated
    return {"bin_dir": os.path.relpath(bin_dir, ROOT),
            "replay": f"python3 ports/ffmpeg/remux/custody_check.py --bin-dir {os.path.relpath(bin_dir, ROOT)}",
            "driver": accepted, "clocks": clocks, "rejected": rejected,
            "native_export": {"authorized": "remux/mux.vive", "no_permission": "rejected",
                              "permission_for_driver_only": "rejected"}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=ROOT / "core/.lake/build/bin")
    args = parser.parse_args()
    print(json.dumps(check(args.bin_dir.resolve()), indent=2))
