"""Surface report selection and media traversal for the upstream FFprobe command."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

from . import Package

# Several upstream checkers import an unrelated top-level module called probe.
path = Path(__file__).resolve().parents[2] / "probe/registered/build.py"
spec = spec_from_file_location("ffmpeg_registered_ffprobe_build", path)
build = module_from_spec(spec)
spec.loader.exec_module(build)

package = Package("ffprobe", "probe/registered/ffmpeg.patch", "fftools/ffprobe", build.ROOTS, build.library, (),
                  additional_callers=tuple(("fftools/textformat/tf_" + w,
                                            ("probe_escape_bytes", "probe_quote") if w == "compact" else ("probe_escape_bytes",))
                                           for w in build.WRITERS))
