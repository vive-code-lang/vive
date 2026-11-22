from dataclasses import dataclass
from pathlib import Path
from typing import Callable, Mapping, Sequence
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PORT = ROOT/'ports/ffmpeg'


def cache_path(value):
    if value is not None:
        return Path(value).resolve()
    common = subprocess.check_output(
        ["git", "-C", ROOT, "rev-parse", "--path-format=absolute", "--git-common-dir"], text=True)
    return Path(common.strip()).parent / ".research-cache/ffmpeg"


@dataclass
class Job:
    name: str
    commands: Mapping[str, Sequence[str | Path | int]]
    observe: Callable[[Path], object]
    units: int
    unit: str
    inner_timer: Callable[[Path], dict[str, object]] | None = None
    qualification: Mapping[str, Sequence[str | Path | int]] | None = None
    output_files: Mapping[str, Path] | None = None
    discard_timed_stdout: bool = False
    stdin_files: Mapping[str, Path] | None = None
    operation_units: int | None = None
    stderr_timer: Callable[[bytes], dict[str, int]] | None = None
