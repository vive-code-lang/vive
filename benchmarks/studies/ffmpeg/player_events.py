"""Capture actual SDL presentation times and displayed pixels from one historical player."""
import base64
import importlib.util
import json
from pathlib import Path
import sys
import tempfile


def main():
    playback,executable,clip,tap=map(Path,sys.argv[1:])
    source=playback.parents[2]
    sys.path[:0]=[str(playback.parent),str(source)]
    spec=importlib.util.spec_from_file_location('original_ffplay_playback',playback)
    original=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(original)
    with tempfile.TemporaryDirectory(prefix='vive-ffplay-events-') as tmp:
        dest=Path(tmp)
        record=original.run(executable,clip,'file','video',dest,tap,['-sync','video'])
        frames=original.presented(dest)
        if len(frames)<3:
            raise RuntimeError(f'{executable} displayed only {len(frames)} frames')
        print(json.dumps({'displayed':base64.b64encode(b''.join(frames)).decode(),
                          'frames':len(frames),'screen_intervals_ms':record['screen_intervals_ms'],
                          'player_wall_ms':record['wall_ms']}))


if __name__=='__main__':
    main()
