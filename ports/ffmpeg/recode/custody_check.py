"""Exercise opaque frame transfers, independent host grants and both codec retry states."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
FFMPEG = HERE.parent

# Even with both foreign grants, a word-only external client cannot fabricate
# the zero-field permission or obtain either host address from the typed API.
BAD = {
    "wrong_input_close": ("""proc bad in input:RecodeInput ok - err -
  call input_close input ?
  return ok
end""", "expected Input, found RecodeInput"),
    "wrong_recode_close": ("""proc bad in input:Input ok - err -
  call rec_close_input input ?
  return ok
end""", "expected RecodeInput, found Input"),
    "wrong_encoder_input": ("""proc bad in input:Input stream:word encoder?:Mpeg4Encoder ok = encoder err =
  call rec_encoder input stream encoder ?
  return ok
end""", "expected RecodeInput, found Input"),
    "forge_the_decoder_gate": ("""proc bad in permit?:RecodeAccess ok permit err -
  pack permit
  return ok
end""", "'RecodeAccess' is private to its module"),
    "enter_without_the_gate": ("""proc bad in address:word index:word e?:Mpeg4Encoder ok = e err =
  locals permit:RecodeAccess
  call rec_gate_open permit address index e ?
  return ok
end""", "'permit' is not definitely live"),
    "foreign_forge": ("""private foreign trusted nounwind proc bad c pretend_gate in p?:RecodeAccess ok p err -""",
                      "foreign leaves must be private, non-generic, word-only"),
    "extract_frame_address": ("""proc bad in picture:RecodePicture address?:word ok address err picture
  unpack picture address
  return ok
end""", "'RecodePicture' is private to its module"),
    "send_unprepared_frame": ("""proc bad in e:Mpeg4Encoder picture:RecodePicture sent?:SentFrame held?:RetryFrame why?:word ok e sent err held why
  call rec_send_frame e picture sent held why ?
  return ok
end""", "expected EncodeFrame, found RecodePicture"),
    "resend_decoder_without_receiving": ("""proc bad in blocked:RecodePending d?:Decoder sent?:SentPacket new?:RecodePending why?:word ok d sent err new why
  call rec_retry_packet blocked d sent new why ?
  return ok
end""", "expected RecodeRetry, found RecodePending"),
    "close_decoder_held_by_packet": ("""proc bad in d:Decoder p:Packet sent?:SentPacket held?:RecodePending why?:word ok d sent err held why
  call rec_submit_packet d p sent held why -> sent_ok wait
wait: call decoder_close d -> failed failed
sent_ok: return ok
failed: return err
end""", "'d' is not definitely live"),
    "send_after_decoder_null": ("""proc bad in d:RecodeDraining p:Packet sent?:SentPacket held?:RecodePending why?:word ok d sent err held why
  call rec_submit_packet d p sent held why ?
  return ok
end""", "expected Decoder, found RecodeDraining"),
    "reuse_moved_picture": ("""proc bad in e:Mpeg4Encoder picture:RecodePicture i:word ready?:EncodeFrame shell?:FrameShell ok e i ready err e i shell
  call rec_prepare_frame e picture i ready shell else no
  call rec_prepare_frame e picture i ready shell else no
  return ok
no: return err
end""", "'picture' is not definitely live"),
}


def run(argv, reason=None):
    result = subprocess.run(argv, capture_output=True, text=True)
    if reason is None and result.returncode == 0:
        return result.stdout.strip()
    if reason and result.returncode == 1 and reason in result.stderr:
        return result.stderr.strip()
    raise AssertionError((argv, reason, result.returncode, result.stdout, result.stderr))


def check(bin_dir):
    dec, enc = FFMPEG / "transcode/media.vive", FFMPEG / "encode/codec.vive"
    driver = HERE / "driver.vive"
    accepted = run([bin_dir / "vive", "check", driver])
    cases = {}
    with TemporaryDirectory(prefix="vive-recode-custody-") as tmp:
        tmp = Path(tmp).resolve()
        prefix = f"import {os.path.relpath(HERE / 'stages.vive', tmp)}\n\n"
        for key, (body, reason) in BAD.items():
            path = tmp / (key + ".vive")
            path.write_text(prefix + body + "\n")
            cases[key] = run([bin_dir / "vive", "check", path], reason).replace(str(path), path.name)
        path = tmp / "physical_gate.vive"
        path.write_text(prefix + "proc supplied in permit:RecodeAccess n?:word ok permit n err permit\n  set n 0\n  return ok\nend\n")
        run([bin_dir / "vive", "check", path])
        cases["external_gate_argument"] = run(
            [bin_dir / "nativeC", "export", path, "supplied", "vive_supplied"],
            "value entry needs a non-generic procedure with word or borrowed word/byte views",
        ).replace(str(path), path.name)

    def export(source, entry, grants, diagnostic=None):
        argv = [bin_dir / "nativeC", "export", source, entry, "vive_" + entry]
        for grant in grants:
            argv += ["--trust-foreign-module", grant]
        return run(argv, diagnostic)

    why = "requires host trust for declaring module"
    for grants in ([], [HERE / "stages.vive"], [dec], [enc]):
        export(driver, "recode_mpeg4", grants, why)
    assert "bool vive_recode_mpeg4(" in export(driver, "recode_mpeg4", [dec, enc])
    for entry, source, correct, wrong in [("transcode", FFMPEG / "transcode/driver.vive", dec, enc),
                                           ("encode_mpeg4", FFMPEG / "encode/driver.vive", enc, dec)]:
        export(source, entry, [wrong], why)
        assert "bool vive_" + entry + "(" in export(source, entry, [correct])
    return {"driver": accepted, "rejected": cases, "grant_checks": {
        "recode": "both declaring modules required", "transcode": "decoder module only",
        "encode_mpeg4": "encoder module only"}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, required=True)
    print(json.dumps(check(parser.parse_args().bin_dir.resolve()), indent=2))
