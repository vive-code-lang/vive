"""Prepare the original FFmpeg Sobel frame and its stock gray output."""
import gzip
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from benchmarks.toolchain_sources import issuer_lock

HERE = Path(__file__).resolve().parent
WIDTH, HEIGHT = 1920, 1080


def hd_inputs(work: Path, stock: Path | None = None) -> tuple[Path, Path]:
    """Restore the four prepared input frames and the first complete stock output."""
    work.mkdir(parents=True, exist_ok=True)
    raw = work / '1920x1080-gray.raw'
    expected = work / '1920x1080-gray-auto-whole-stock.raw'
    with issuer_lock(work / 'frames'):
        if raw.exists() and expected.exists():
            return raw, expected
        with TemporaryDirectory(dir=work) as scratch:
            source = Path(scratch) / raw.name
            answer = Path(scratch) / expected.name
            tile = [bytes((x * 109 + y * 149 + x * y * 7) & 255 for x in range(256)) for y in range(256)]
            frame = b''.join((tile[y % 256] * 8)[:WIDTH] for y in range(HEIGHT))
            source.write_bytes(frame * 4)
            retained = gzip.decompress((HERE / 'stock-gray.raw.gz').read_bytes())
            if stock:
                subprocess.run([stock, '-nostdin', '-v', 'error', '-filter_threads', '1', '-threads', '1',
                                '-stream_loop', '-1', '-f', 'rawvideo', '-pixel_format', 'gray',
                                '-video_size', f'{WIDTH}x{HEIGHT}', '-framerate', '25', '-i', source,
                                '-vf', 'sobel=planes=1:scale=.875:delta=-.5', '-frames:v', '4',
                                '-threads:v', '1', '-c:v', 'rawvideo', '-f', 'rawvideo', '-y', answer], check=True)
                if answer.read_bytes() != retained * 4:
                    raise ValueError('The stock FFmpeg output differs from the original checked frame.')
            answer.write_bytes(retained)
            source.replace(raw)
            answer.replace(expected)
    return raw, expected
