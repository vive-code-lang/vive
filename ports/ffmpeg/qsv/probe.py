"""Compare CPU callbacks with FFmpeg's original private functions and SDK types."""
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def compare(build, sdk, archive, driver, includes):
    build, sdk, archive = build.resolve(), sdk.resolve(), archive.resolve()
    outputs = []
    with tempfile.TemporaryDirectory() as temp:
        for checked in (False, True):
            target = Path(temp) / str(checked)
            target.mkdir()
            for name, body in includes.items():
                (target / name).write_text(body)
            subprocess.run(["make", "-f", "Makefile", "-f", HERE / "probe.mk", "qsv-callback-probe",
                            f"QSV_SOURCE={driver}", f"QSV_TMP={target}", f"QSV_SDK={sdk}",
                            f"QSV_LINK={archive.parent}", f"QSV_ARCHIVE={archive if checked else ''}",
                            f"QSV_CHECKED={int(checked)}"], cwd=build, check=True)
            outputs.append(subprocess.check_output([target / "probe"], text=True).splitlines())
    original, checked = outputs
    if len(original) != len(checked):
        raise AssertionError(f"callback count differs {len(original)} vs {len(checked)}")
    for left, right in zip(original, checked):
        if left != right:
            raise AssertionError(f"stock {left}\nVive  {right}")
    return original
