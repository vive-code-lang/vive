"""Compare FFplay command exits, window modes and renderer startup against stock."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from play.upstream.observer import observed_player


def instrument(source):
    marker = '#if CONFIG_LIBVIVE_FFPLAY_APPLICATION\n#include "ffplay_application_vive.h"'
    if marker not in source: marker = "int main(int argc, char **argv)"
    assert source.count(marker) == 1
    return source.replace(marker, (HERE/"tests/startup.h").read_text()+"\n"+marker)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for key in ("stock","vive","sdl-prefix","out"):p.add_argument("--"+key,type=Path,required=True)
    a=p.parse_args();d=a.out.resolve();d.mkdir(parents=True,exist_ok=True)
    env=os.environ|dict(SDL_VIDEODRIVER="dummy",SDL_AUDIODRIVER="dummy",SDL_RENDER_DRIVER="software")
    for key in ("DYLD_LIBRARY_PATH","LD_LIBRARY_PATH"):env[key]=str(a.sdl_prefix.resolve()/"lib")+os.pathsep+env.get(key,"")
    env.pop("SDL_AUDIO_ALSA_SET_BUFFER_SIZE",None)
    rows={}
    help_rows = []
    for label,opts,marker in [
            ("help",["-h"],"usage:"),("version",["-version"],"ffplay version"),
            ("no-input",[],"An input file must be specified"),("invalid-option",["-zz-nonexistent"],"zz-nonexistent"),
            ("missing-file",["-nodisp","-autoexit",str(d/"absent.wav")],"No such file or directory")]:
        result=[]
        for exe in (a.stock,a.vive):
            r=subprocess.run([exe,"-hide_banner",*opts],env=env,capture_output=True,timeout=8)
            result.append([r.returncode,marker.lower().encode() in (r.stdout+r.stderr).lower()])
            if label == "help":
                lines = r.stdout.splitlines()
                # FFmpeg inserts its configured codec, format and filter
                # classes between the player's options and keyboard controls.
                classes = lines.index(b"AVCodecContext AVOptions:")
                controls = lines.index(b"While playing:")
                help_rows.append(lines[:classes] + lines[controls:])
        assert result[0]==result[1] and result[1][1],(label,result)
        rows[label]=dict(exit=result[1][0],message=marker)
    assert help_rows[0] == help_rows[1], "FFplay options or playback controls differ"
    rows["help"]["player_lines"] = len(help_rows[0])
    arms={arm:observed_player(exe,d/arm,instrument) for arm,exe in (("stock",a.stock),("vive",a.vive))}
    cases=[
        ("normal","",[]),("headless","",["-nodisp"]),("no-audio","",["-an"]),("headless-no-audio","",["-nodisp","-an"]),
        ("preset-alsa","",[]),("top-borderless","",["-alwaysontop","-noborder"]),("init-refused","init-failure",[]),
        ("window-refused","window-failure",[]),("sdl-hardware","accelerated-success",[]),
        ("sdl-refused","renderer-failure",[]),("info-refused","info-failure",[]),("no-textures","no-textures",[]),
        ("input-refused","input-failure",[]),("vulkan-off","unavailable",["-enable_vulkan"]),
        ("hwaccel-implies-vulkan","unavailable",["-hwaccel","vulkan"]),("vulkan","vulkan-success",["-enable_vulkan"]),
        ("vulkan-options","vulkan-success",["-enable_vulkan","-vulkan_params","debug=1:device=test"]),
        ("bad-vulkan-options","vulkan-success",["-enable_vulkan","-vulkan_params","debug=1:bad"]),
        ("vulkan-create-error","vulkan-failure",["-enable_vulkan"])]
    markers=("Could not initialize SDL","Failed to create window","Failed to initialize a hardware accelerated renderer",
             "Doesn't support vulkan renderer","Enable vulkan renderer","Failed to parse","Failed to create vulkan renderer",
             "Failed to initialize VideoState")
    for label,mode,opts in cases:
        result=[]
        for arm,exe in arms.items():
            trace=d/(label+"-"+arm+".trace");trace.unlink(missing_ok=True)
            e=env|dict(VIVE_APP_TRACE=str(trace),VIVE_APP_MODE=mode)
            if label=="preset-alsa":e["SDL_AUDIO_ALSA_SET_BUFFER_SIZE"]=""
            r=subprocess.run([exe,"-hide_banner","-nostats",*opts,"selection.mkv"],env=e,capture_output=True,timeout=8)
            result.append(dict(exit=r.returncode,calls=trace.read_text().splitlines(),messages=[m for m in markers if m.encode() in r.stderr]))
        assert result[0]==result[1],(label,result)
        rows[label]=result[1]
    assert "create Vulkan 2" in rows["vulkan-options"]["calls"]
    assert all(not x.startswith("create Vulkan") for x in rows["bad-vulkan-options"]["calls"])
    assert "ALSA buffer 1" not in rows["preset-alsa"]["calls"] and "ALSA buffer 1" in rows["normal"]["calls"]
    (d/"qualification.json").write_text(json.dumps(rows,indent=2)+"\n")
    print(f"{len(rows)} process startup, SDL, Vulkan selection and error cases passed")


if __name__=="__main__":main()
