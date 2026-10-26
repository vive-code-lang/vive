"""Replay the post-timing media comparison, separately from timing and its CPU mask."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

PORT=Path(__file__).resolve().parents[5]
sys.path.insert(0, str(PORT))
from results.recode.bench import CASES, command, examine


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for arm in ("stock","serial","parallel"):
        p.add_argument("--"+arm,type=Path,required=True)
    p.add_argument("--fixtures",type=Path,required=True)
    p.add_argument("--out",type=Path,required=True)
    args=p.parse_args()
    args.out.mkdir(parents=True,exist_ok=False)
    result={}
    for name,case in CASES.items():
        captures={}
        for arm in ("stock","serial","parallel"):
            media=args.out/f"{name}-{arm}.mkv"
            with media.open("wb") as out, media.with_suffix(".stderr").open("wb") as err:
                subprocess.run(command(getattr(args,arm),args.fixtures/f"{name}.mkv"),stdin=subprocess.DEVNULL,
                               stdout=out,stderr=err,check=True)
            captures[arm]=examine(args.stock,media,case)
        assert captures["stock"]==captures["serial"]==captures["parallel"],name
        result[name]=dict(all_three_exit_zero=True,stream_packet_clocks_extradata_packet_payload_decoded_yuv_equal=True,
                          frames=case[2])
    (args.out/"admission.json").write_text(json.dumps(result,indent=2)+"\n")


if __name__=="__main__":
    main()
