#!/usr/bin/env python3
"""Check the parallel worker entries, resource transfers and explicit native grants."""
import argparse
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from custody_check import run

SOURCE = HERE / "parallel.vive"
ORIGINS = (HERE.parent / "transcode/media.vive", HERE.parent / "encode/codec.vive", SOURCE)

CASES = {
    "reuse_writer_during_audio_write": ("""proc bad in audio:PendingAudio second:EncodeWriter slot?:PacketShell ok second slot err second slot
  call enc_write_audio audio second slot ?
  return ok
end""", "'second' must be vacant"),
    "write_audio_twice": ("""proc bad in audio:PendingAudio writer?:EncodeWriter slot?:PacketShell ok writer slot err writer slot
  call enc_write_audio audio writer slot else done
  call enc_write_audio audio writer slot else done
done:
  return ok
end""", "'audio' is not definitely live"),
    "extract_pending_audio": ("""proc bad in audio:PendingAudio writer?:EncodeWriter p?:word ok writer p err audio
  unpack audio writer p
  return ok
end""", "is private to its module"),
    "forge_transfer_gate": ("""proc bad in gate?:ParallelAccess ok gate err -
  pack gate
  return ok
end""", "is private to its module"),
    "unpack_sender": ("""proc bad in tx:ParallelTx job?:word ok job err tx
  unpack tx job
  return ok
end""", "is private to its module"),
    "offer_twice_after_success": ("""proc bad in access:ParallelAccess job:word picture:RecodePicture shell?:FrameShell ok access job shell err access job picture
  call par_gate_offer access job picture shell else refused
  call par_gate_offer access job picture shell else refused
  return ok
refused:
  return err
end""", "'picture' is not definitely live"),
    "take_twice_with_same_empty": ("""proc bad in access:ParallelAccess job:word shell:FrameShell picture?:RecodePicture why?:word ok access job picture err access job shell why
  call par_gate_take access job shell picture why else refused
  call par_gate_take access job shell picture why else refused
  return ok
refused:
  return err
end""", "'shell' is not definitely live"),
    "retry_with_unreceived_packet": ("""proc bad in held:RecodePending d?:Decoder sent?:SentPacket again?:RecodePending why?:word ok d sent err again why
  call rec_retry_packet held d sent again why ?
  return ok
end""", "expected RecodeRetry, found RecodePending"),
    "drop_parked_packet": ("""proc bad in held:RecodeRetry ok - err -
  drop held
  return ok
end""", "resource"),
    "open_stage_selector_then_steal": ("""proc bad in tx?:ParallelTx id:word ok tx err id
  pack tx id
  return ok
end""", "is private to its module"),
}


def check(bins):
    admitted = run([bins / "vive", "check", SOURCE])
    cases = {}
    with TemporaryDirectory(prefix="vive-parallel-custody-") as tmp:
        work = Path(tmp).resolve()
        for name, (body, reason) in CASES.items():
            path = work / (name + ".vive")
            path.write_text(f"import {os.path.relpath(SOURCE, work)}\n\n{body}\n")
            err = run([bins / "vive", "check", path], reason)
            cases[name] = err.replace(str(path), path.name)
    grants = {}
    for entry in ("parallel_decode", "parallel_encode"):
        argv = [bins / "nativeC", "export", SOURCE, entry, "vive_" + entry]
        def flags(origins):
            return [arg for path in origins for arg in ("--trust-foreign-module", path)]
        assert "bool vive_" + entry + "(" in run([*argv, *flags(ORIGINS)])
        for omitted in ORIGINS:
            diagnostic = run([*argv, *flags(path for path in ORIGINS if path != omitted)],
                             f"requires host trust for declaring module '{omitted}'")
            key = entry + "/" + str(omitted.relative_to(HERE.parent))
            grants[key] = diagnostic.replace(str(HERE.parent) + "/", "")
    return {"driver": admitted, "rejected": cases, "missing_grants": grants}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, required=True)
    print(json.dumps(check(parser.parse_args().bin_dir.resolve()), indent=2))
