"""Replay a captured public consumer input against supplied builds."""
from pathlib import Path
import sys

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from core.tools.observations import Replay, load_case, replay_main
from ports.defradb.tests.integration import point_plan


def _runner(adapter: str) -> Replay:
    if adapter == point_plan.ADAPTER:
        return point_plan.replay
    ffmpeg = str(Path(__file__).resolve().parent / "ffmpeg")
    if ffmpeg not in sys.path:
        sys.path.insert(0, ffmpeg)
    from upstream.packages import find_package
    observer = find_package(adapter).observer
    if observer is None:
        raise ValueError(f"{adapter} has no registered replay")
    return observer.replay


def replay(case, stock, build, *, reduce=None):
    captured = load_case(case)
    return _runner(captured.adapter)(stock, build, captured, reduce=reduce)


def main(argv=None):
    return replay_main(replay, argv)


if __name__ == "__main__":
    raise SystemExit(main())
