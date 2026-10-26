"""Check native buffered-encoder custody and the explicit libav permission boundary."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


# Import the production API rather than reproducing the resource declarations.
REJECTED = {
    "resend_accepted_frame": ("""proc bad in e:Mpeg4Encoder f:SentFrame sent?:SentFrame r?:RetryFrame why?:word ok e sent err r why
  call enc_send e f sent r why ?
  return ok
end""", "expected EncodeFrame, found SentFrame"),
    "retry_without_receiving": ("""proc bad in e:Mpeg4Encoder f:EncodeFrame sent?:SentFrame r?:RetryFrame why?:word ok e sent err r why
  call enc_send e f sent r why -> sent_ok retry
retry: call enc_send e f sent r why -> sent_ok refused
sent_ok: return ok
refused: return err
end""", "'e' is not definitely live"),
    "retry_with_empty_shell": ("""proc bad in e:Mpeg4Encoder f:FrameShell sent?:SentFrame r?:RetryFrame why?:word ok e sent err r why
  call enc_send e f sent r why ?
  return ok
end""", "expected EncodeFrame, found FrameShell"),
    "send_after_flush": ("""proc bad in e:DrainingMpeg4 f:EncodeFrame sent?:SentFrame r?:RetryFrame why?:word ok e sent err r why
  call enc_send e f sent r why ?
  return ok
end""", "expected Mpeg4Encoder, found DrainingMpeg4"),
    "resubmit_failed_write": ("""proc bad in o:EncodeWriter p:EncodedPacket empty?:PacketShell ok o empty err o empty
  call enc_write o p empty -> done retry
retry: call enc_write o p empty -> done done
done: return ok
end""", "'p' is not definitely live"),
    "drop_retry_instead_of_cancel": ("""proc bad in r:RetryFrame ok - err -
  drop r
  return err
end""", "'RetryFrame' has no implicit disposer"),
    "end_without_trailer": ("""proc bad in o:EncodeWriter ok - err -
  call enc_close_output o ?
  return ok
end""", "expected EncodeEnded, found EncodeWriter"),
}


def run(args, diagnostic=None):
    result = subprocess.run(args, capture_output=True, text=True)
    if diagnostic is None and result.returncode == 0:
        return result.stdout
    if diagnostic and result.returncode == 1 and diagnostic in result.stderr:
        return result.stderr.strip()
    raise AssertionError((args, diagnostic, result.returncode, result.stdout, result.stderr))


def check(bin_dir):
    driver, module = HERE / "driver.vive", HERE / "codec.vive"
    accepted = run([bin_dir / "vive", "check", driver]).strip()
    rejected = {}
    with TemporaryDirectory(prefix="vive-encode-custody-") as tmp:
        directory = Path(tmp).resolve()
        for name, (body, reason) in REJECTED.items():
            source = directory / f"{name}.vive"
            source.write_text(f"import {os.path.relpath(module, directory)}\n\n{body}\n")
            error = run([bin_dir / "vive", "check", source], reason)
            rejected[name] = error.replace(str(source), source.name)
    export = [bin_dir / "nativeC", "export", driver, "encode_mpeg4", "vive_encode_mpeg4"]
    for authorization in ([], ["--trust-foreign-module", driver]):
        run(export + authorization, "requires host trust for declaring module")
    native = run(export + ["--trust-foreign-module", module])
    assert "bool vive_encode_mpeg4(" in native
    return {"replay": f"python3 ports/ffmpeg/encode/custody_check.py --bin-dir {os.path.relpath(bin_dir, ROOT)}",
            "driver": accepted, "rejected": rejected,
            "native_export": {"permission_for_codec": "accepted", "no_permission": "rejected",
                              "permission_for_driver_only": "rejected"}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=ROOT / "core/.lake/build/bin")
    print(json.dumps(check(parser.parse_args().bin_dir.resolve()), indent=2))
