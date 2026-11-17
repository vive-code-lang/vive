"""Compare a shared FFmpeg execution diagram and an FFprobe report without a graph configuration."""
import argparse
import json
from pathlib import Path
import subprocess


def check(checked, stock, work, media):
    work.mkdir(parents=True, exist_ok=True)
    result = {}
    for kind in ("mermaid", "mermaidhtml"):
        outputs = []
        for label, directory in (("stock",stock),("surface",checked)):
            path=work/(kind+"-"+label)
            subprocess.run([directory/"ffmpeg","-v","error","-y","-print_graphs","-print_graphs_format",kind,
                            "-print_graphs_file",path,"-f","lavfi","-i","testsrc2=size=16x16:rate=1:duration=1",
                            "-filter_complex","[0:v]split[a][b];[a]hflip[c];[b]vflip[d];[c][d]hstack[out]",
                            "-map","[out]","-f","null","-"],check=True)
            outputs.append(path.read_bytes())
        if outputs[0] != outputs[1] or b"subgraph" not in outputs[0] or b"hstack" not in outputs[0]:
            raise AssertionError((kind,[len(o) for o in outputs]))
        command=["-v","error","-of",kind,"-show_streams",media]
        got,ref=(subprocess.run([directory/"ffprobe",*command],capture_output=True) for directory in (checked,stock))
        if got.returncode or b"flowchart" not in got.stdout:
            raise AssertionError((kind,got.returncode,got.stderr[:200]))
        if ref.returncode >= 0 and (ref.returncode,ref.stdout)!=(got.returncode,got.stdout):
            raise AssertionError((kind,ref.returncode,ref.stderr[:200]))
        result[kind]={"graph_bytes":len(outputs[0]),"media_report_bytes":len(got.stdout),
                      "stock_media_exit":ref.returncode,"checked_media_exit":got.returncode}
    return result


if __name__=="__main__":
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument("--checked",type=Path,required=True,help="directory containing both configured binaries")
    args.add_argument("--stock",type=Path,required=True)
    args.add_argument("--work",type=Path,required=True)
    args.add_argument("--media",type=Path,required=True)
    p=args.parse_args()
    print(json.dumps(check(p.checked.resolve(),p.stock.resolve(),p.work.resolve(),p.media.resolve()),indent=2))
