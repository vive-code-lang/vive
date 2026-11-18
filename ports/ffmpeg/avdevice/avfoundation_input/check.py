"""Run FFmpeg's registered AVFoundation header against simulated device discovery and session endpoints."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from upstream.avclient import client_link


def client(build,binary):
    unit=build / "src/libavdevice/avfoundation.m"
    text=unit.read_text()
    # Bind the native discovery and attachment services at the start of the
    # registered header. The implementation under test retains the entire
    # original selection loop or its checked equivalent.
    registrations="#if CONFIG_LIBVIVE_AVF_INPUT\n#include <avfi_header.h>"
    pos=text.index(registrations) if registrations in text else text.index("static int avf_read_header(")
    harness=(HERE / "sources.m").read_text()
    fakes,main=harness.split("static void selection(",1)
    bindings={"getDevicesWithMediaType":"fake_devices","CGGetActiveDisplayList":"fake_display_list",
              "AVCaptureSession":"AVFITestSession","AVCaptureScreenInput":"AVFITestScreen",
              "add_audio_device":"fake_audio","add_video_device":"fake_video",
              "get_audio_config":"fake_config","get_video_config":"fake_config"}
    defines="".join(f"#define {old} {new}\n" for old,new in bindings.items())
    undefines="".join(f"#undef {name}\n" for name in bindings)
    source=binary.with_suffix(".m")
    source.write_text(text[:pos]+fakes+defines+text[pos:]+undefines+"static void selection("+main)
    cmd=client_link(build)
    cmd[cmd.index("ffprobe_g")]=str(binary)
    cmd[1:1]=[str(source),"-I"+str(build),"-I"+str(build/"src"),"-I"+str(unit.parent),
              "-I"+str(HERE),"-I"+str(HERE.parent/"avfoundation")]
    subprocess.run(cmd,cwd=build,check=True)


def check(stock,vive):
    with tempfile.TemporaryDirectory() as temp:
        bins=[Path(temp)/m for m in ("stock","vive")]
        for build,b in zip((stock,vive),bins):
            client(build,b)
        left,right=[subprocess.check_output([b,"paired"],text=True) for b in bins]
        assert left==right,(left,right)
        print(right,end="")
        subprocess.run([bins[1],"extended"],check=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock",type=Path,required=True)
    p.add_argument("--vive",type=Path,required=True)
    a=p.parse_args()
    check(a.stock.resolve(),a.vive.resolve())
