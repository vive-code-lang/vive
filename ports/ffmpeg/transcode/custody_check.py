"""Check native video custody with the real media.vive resource transitions.

Pinned replay from the repository root:
  python3 ports/ffmpeg/transcode/custody_check.py \
    --compiler .research-cache/ffmpeg/releases/a1b0682235cc38ab818062cecc247e7ddc0b7e1c/core/.lake/build/bin/vive \
    --report ports/ffmpeg/results/transcode/custody.json
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MEDIA = HERE / "media.vive"

# Both send outcomes return an empty shell, which is released on both paths.
SEND = """proc send_and_release in decoder:Decoder pending:Packet ok decoder err decoder
  locals sent:SentPacket shell:EmptyPacket why:word{extra}
  call packet_send decoder pending sent why else retained
{after_send}  call release_sent sent shell else release_error
  call packet_free shell else failed
  return ok
retained: call discard_packet pending shell -> release_error release_error
release_error: call packet_free shell -> failed failed
failed: return err
end
"""

FRAME = """proc guarded in proceed:word ok = err =
  locals shell:EmptyFrame
  call frame_new shell else failed
  eq proceed 1 else early
  call frame_free shell else failed
  return ok
early: {on_error}
failed: return err
end
"""


def main(compiler):
    rejected = {
        "resubmit_accepted": ("""proc retry in decoder:Decoder sent:SentPacket next?:SentPacket why?:word ok decoder next err decoder sent why
  call packet_send decoder sent next why else failed
  return ok
failed: return err
end
""", "expected Packet, found SentPacket"),
        "reuse_moved_packet": (SEND.format(extra=" copy:EmptyPacket", after_send="""  call discard_packet pending copy -> dispose_copy dispose_copy
dispose_copy: call packet_free copy -> release_sent_owner release_sent_owner
release_sent_owner:
"""), "'pending' is not definitely live"),
        "free_populated_frame": ("""proc release in frame:Frame ok - err -
  call frame_free frame else failed
  return ok
failed: return err
end
""", "expected EmptyFrame, found Frame"),
        "strand_shell_on_error": (FRAME.format(on_error="return err"), "'shell' must be vacant"),
    }
    good = SEND.format(extra="", after_send="") + FRAME.format(on_error="call frame_free shell -> failed failed")
    results = {}
    with TemporaryDirectory(prefix="vive-transcode-custody-") as tmp:
        directory = Path(tmp).resolve()
        header = f"import {os.path.relpath(MEDIA, directory)}\n"
        for name, (body, cause) in {"discharged_control": (good, None), **rejected}.items():
            source = directory / f"{name}.vive"
            source.write_text(header + body)
            check = subprocess.run([compiler, "check", source], capture_output=True, text=True)
            if cause is None:
                check.check_returncode()
                results[name] = {"status": "accepted"}
            else:
                assert check.returncode == 1 and cause in check.stderr, (name, check.stdout, check.stderr)
                results[name] = {"status": "rejected", "diagnostic": check.stderr.strip().replace(str(source), source.name)}
    return {"compiler": os.path.relpath(compiler, ROOT), "command": "vive check CASE.vive",
            "imported_module": str(MEDIA.relative_to(ROOT)), "cases": results}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--compiler", type=Path, default=ROOT / "core/.lake/build/bin/vive")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    report = main(args.compiler.resolve())
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print("Discharged control passed; all four unsafe custody programs were rejected for the expected cause.")
